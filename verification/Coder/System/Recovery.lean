import Coder.System.GoalBatch
import Coder.System.GoalMeter
import Coder.Billing

/-! A single writer, a durable reservation for one goal update, and no
transport retries. Metadata replacement is atomic. The usage journal can
lag metadata, and the transcript can lag both. A saved tool result is not
a durable change of goal status. The session projection retains logical
turns and tickets as proof history, not a new authority to execute. -/
namespace Coder.System.Recovery

@[coder_level 1] structure Job where
  config : Session.Config
  source : Session.State
  receipt : Session.Receipt
  stamp : Nat
  base : Journal.Ledger

@[coder_level 1] structure Disk where
  session : Session.State
  billing : Billing.Pending := {}
  transcript : Journal.Ledger
  saved : Bool := false
  pending : Bool := true
  repairs : Nat := 0

@[coder_level 0] inductive Cut | reserved | recorded | debited | logged | cleared | merged
  deriving DecidableEq

variable (j : Job)

-- Only the live process knows the requested update. On restart the
-- original usage is still owed, but the volatile request is gone.
@[coder_level 1] def reply (live : Bool) : Session.Receipt :=
  let batch := GoalBatch.run j.source.goal j.receipt.amount false {} [.update j.receipt.update]
  {j.receipt with update := if live then batch.request else .progress}

def commit (s : Disk) (live : Bool) : Disk :=
  let r := reply j live
  if s.billing.last = some j.stamp then s else
    {s with
      session := Session.posted j.config s.session r
      billing := Billing.debitCall s.billing j.stamp r.charge (r.counts.map (·.input))}

@[coder_level 1] def repair (s : Disk) : Disk := {s with billing := Billing.clear s.billing}

@[coder_level 1] def tail (saved : Bool) := Journal.checkpoint j.base (if saved then [false] else [])

def merge (s : Disk) : Disk :=
  {s with
    transcript := Journal.recover s.transcript (tail j s.saved)
    billing := {s.billing with merged := s.billing.merged + 1}}

def interrupt (cut : Cut) : Disk :=
  let start : Disk := {session := j.source, transcript := j.base}
  let result := {start with saved := true}
  let charged := commit j result true
  let logged := {charged with billing := Billing.append charged.billing}
  match cut with
  | .reserved => start
  | .recorded => result
  | .debited => charged
  | .logged => logged
  | .cleared => repair charged
  | .merged => merge j (repair logged)

@[coder_level 1] def park (s : Session.State) : Session.State :=
  {s with goal := Goal.reopen s.goal}

def reopen (s : Disk) : Disk :=
  let fixed := repair s
  let next := if fixed.pending && fixed.transcript.generation == j.base.generation then
      let merged := merge j (repair (commit j fixed false))
      {merged with repairs := merged.repairs + 1}
    else fixed
  {next with pending := false, session := park next.session}

@[coder_level 0] def committed : Cut → Bool
  | .reserved | .recorded => false
  | _ => true

-- Independent target: exactly one logical post, one stamped usage entry,
-- one transcript generation, no pending work and no foreground permission.
def settled (cut : Cut) : Disk :=
  let r := reply j (committed cut)
  let saved := cut != .reserved
  { session := park (Session.posted j.config j.source r)
    billing := {
      last := some j.stamp, entries := 1, merged := 1
      meter := Compaction.account ⟨0,0,none,0,true⟩ r.charge (.main (r.counts.map (·.input)))}
    transcript := Journal.recover j.base (tail j saved)
    saved, pending := false, repairs := (cut != .merged).toNat }

@[coder_level 2] theorem normalize (cut : Cut) : reopen j (interrupt j cut) = settled j cut := by
  cases cut <;> simp [reopen,interrupt,settled,commit,repair,merge,committed,
    Billing.debitCall,Billing.clear,Billing.append,tail,Journal.recovered_prefix] <;> decide

@[coder_level 2] theorem idempotent (cut : Cut) : reopen j (settled j cut) = settled j cut := by
  have stable (g : Goal.State) : Goal.reopen (Goal.reopen g) = Goal.reopen g := by
    exact ite_eq_right (Goal.no_unattended_restart g)
  simp [reopen,settled,repair,Billing.clear,Billing.append,park,stable]

@[coder_level 2] theorem repeated (cut : Cut) (n : Nat) :
    (List.replicate (n+1) j).foldl (fun s job => reopen job s) (interrupt j cut) = settled j cut := by
  rw [List.replicate_succ,List.foldl_cons,normalize]
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,List.foldl_cons,idempotent,ih]

-- Interrupting recovery after receipt repair cannot change the outcome.
@[coder_level 2] theorem repair_cut :
    reopen j (repair (interrupt j .debited)) = reopen j (interrupt j .debited) := by
  change reopen j (interrupt j .cleared) = _
  rw [normalize,normalize]
  rfl

-- The session machine authorizes the original post. Parking is a local
-- restart action, not a claim that the process can issue another ticket.
theorem post_authorized (cut : Cut) (reach : Reachable (Session.machine j.config) j.source)
    (owed : j.source.pending = true) :
    let r := reply j (committed cut)
    Session.Permit j.config j.source (.post (Session.fresh j.config j.source) r) ∧
      Reachable (Session.machine j.config) (Session.posted j.config j.source r) := by
  let r := reply j (committed cut)
  have hit : (Session.machine j.config).step j.source (.post (Session.fresh j.config j.source) r)
      (Session.posted j.config j.source r) := by
    simp [Session.machine,Session.step,owed]
  exact ⟨(Session.safe _).dispatch reach hit,.next reach hit⟩

theorem park_valid (c : Session.Config) (s : Session.State)
    (valid : (Session.machine c).valid s) :
    (Session.machine c).valid (park s) ∧ Session.ticket c (park s) = none ∧
      Session.nativeTicket c (park s) = none := by
  have stopped := Goal.no_unattended_restart s.goal
  refine ⟨?_,Session.blocked c _ (.inr (.inr (.inr (.inl stopped)))),?_⟩
  · by_cases active : s.goal.status = .active
    · obtain ⟨⟨obj,budget,_⟩,ticket,joined⟩ := valid
      exact ⟨by simp [park,Goal.reopen,active,Session.GoalValid,obj,budget],ticket,
        by simpa [park,Goal.reopen,active,Session.Joined,Session.fresh] using joined⟩
    · simpa [park,Goal.reopen,active] using valid
  · simp [Session.nativeTicket,SigilGoal.allowed,park,stopped]

@[coder_invariant] def Durable (s : Disk) : Prop :=
  (Session.machine j.config).valid s.session ∧
  s.billing.last = some j.stamp ∧ s.billing.receipt = false ∧
  s.billing.entries = 1 ∧ s.billing.meter.calls = s.billing.entries ∧
  s.session.bill.calls = j.source.bill.calls + s.billing.entries ∧
  s.billing.merged = 1 ∧ s.transcript.replies = j.base.replies + s.billing.merged ∧
  s.transcript.generation = j.base.generation + 1 ∧ s.pending = false ∧
  s.session.goal.status ≠ .active ∧ Session.ticket j.config s.session = none ∧
  Session.nativeTicket j.config s.session = none

theorem durable (cut : Cut) (reach : Reachable (Session.machine j.config) j.source)
    (owed : j.source.pending = true) : Durable j (reopen j (interrupt j cut)) := by
  rw [normalize]
  have posted := (post_authorized j cut reach owed).2
  obtain ⟨valid,graph,native⟩ := park_valid _ _ ((Session.safe _).reachable posted)
  refine ⟨valid,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_,rfl,Goal.no_unattended_restart _,graph,native⟩ <;>
    simp [settled,tail,Journal.recovered_prefix]

-- Recovery authorizes one post; parking cannot alter either token ledger.
theorem balanced (cut : Cut) (reach : Reachable (Session.machine j.config) j.source)
    (owed : j.source.pending = true) : Session.Balanced (reopen j (interrupt j cut)).session := by
  rw [normalize]
  have ok := Session.balanced _ (post_authorized j cut reach owed).2
  have kept (g : Goal.State) : (Goal.reopen g).used = g.used := by
    unfold Goal.reopen; split <;> rfl
  refine ⟨by simp [settled,park,Session.posted],ok.2.1,?_,ok.2.2.2⟩
  simpa only [settled,park,kept] using ok.2.2.1

-- A completion in pending.json is not authority to reconstruct a lost
-- update. A durable completion survives; token limits still take priority.
theorem completion_boundary (cut : Cut) (complete : j.receipt.update = .complete)
    (room : (Goal.settle j.source.goal j.receipt.amount .progress).status = .active) :
    (reopen j (interrupt j cut)).session.goal.status =
      if committed cut then .complete else .paused := by
  rw [normalize]
  have active : j.source.goal.status = .active := by
    by_cases h : j.source.goal.status = .active
    · exact h
    · simp [Goal.settle,h] at room
  cases h : committed cut <;>
    simp [settled,park,Session.posted,reply,GoalBatch.run,GoalBatch.perform,GoalBatch.accepts,
      complete,h,Goal.reopen,Session.Receipt.amount,Session.Receipt.sample,Goal.settle,active] at room ⊢ <;> grind

theorem usage_once (cut : Cut) (active : j.source.goal.status = .active) :
    let done := reopen j (interrupt j cut)
    done.session.goal.used = j.source.goal.used + j.receipt.amount.getD 0 ∧
      done.session.bill = Accounting.record j.source.bill j.receipt.call ∧
      done.billing.meter.known = j.receipt.charge.isSome := by
  have kept (g : Goal.State) : (Goal.reopen g).used = g.used := by
    unfold Goal.reopen; split <;> rfl
  rw [normalize]
  refine ⟨?_,rfl,?_⟩
  · change (Goal.reopen (Goal.settle j.source.goal j.receipt.amount _)).used = _
    rw [kept]
    simp [Goal.settle,active]
  · simp [settled,Compaction.account,reply]

-- This call is admitted by the session controller, not an arbitrary
-- fabricated set of fields. Its billing stamp is not its visit key.
open Session in
@[coder_level 1] def fixture : Job :=
  let c := Session.fixture 100
  let s := initial c
  ⟨c,dispatched s ⟨63,[fresh c s]⟩,measured .complete,71,⟨9,{},0⟩⟩

@[coder_level 4] theorem witnesses :
    Reachable (Session.machine fixture.config) fixture.source ∧ fixture.source.pending = true ∧
    (reopen fixture (interrupt fixture .recorded)).session.goal.status = .paused ∧
    (reopen fixture (interrupt fixture .debited)).session.goal.status = .complete := by
  let c := fixture.config
  let s := Session.initial c
  have start : Reachable (Session.machine c) s :=
    .start ⟨rfl,by simp [Session.Admissible,c,fixture,Session.fixture,Option.mem_def]⟩
  have send : (Session.machine c).step s (.send (Session.fresh c s)) fixture.source := by
    simp [Session.machine,Session.step]
    exact ⟨⟨63,[Session.fresh c s]⟩,rfl,rfl⟩
  exact ⟨.next start send,rfl,rfl,rfl⟩

@[coder_level 0] def snapshot (s : Disk) : List Nat :=
  let status := match s.session.goal.status with
    | .active => 0 | .paused => 1 | .complete => 2 | _ => 3
  [s.session.bill.calls,s.session.goal.used,status,(s.billing.last == some j.stamp).toNat,
    s.billing.receipt.toNat,s.billing.entries,(s.transcript.generation != j.base.generation).toNat,
    s.pending.toNat,s.repairs]

-- The child test hook assigns these identifiers, not the execution order.
@[coder_level 3] def row (graph : Bool) (code : Nat) (cut : Cut) : List Nat :=
  let stopped := interrupt fixture cut
  let again := if cut = .debited then repair stopped else stopped
  let first := reopen fixture again
  let second := reopen fixture first
  let observed := fun s => snapshot fixture s ++ [(!s.saved).toNat]
  [graph.toNat,code] ++ snapshot fixture stopped ++
    (if cut = .debited then snapshot fixture again else []) ++ observed first ++ observed second

end Coder.System.Recovery

open Coder.System.Recovery in
@[coder_level 3] def Coder.goalRecovery := [false,true].flatMap fun graph =>
  [row graph 1 .reserved,row graph 4 .recorded,row graph 8 .debited,
   row graph 6 .logged,row graph 7 .merged]
