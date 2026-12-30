import Coder.System.Replay
import Coder.System.Refinement

/-! A single Full, tool-free answer, after FinishTurn. One activation ledger
per submitted run. The outer limit is stable except in the exhausted-begin
probe. Host inputs are latched until the next send. No repair or retry. -/
namespace Coder.System.Delivery
open Session Sigil

variable (c : Config)

-- Nodup alone does not rule out pre-consuming a future visit.
@[coder_invariant] def Past (s : State) : Prop :=
  ∀ v ∈ s.tickets.used, v.serial ≤ s.bill.calls + s.pending.toNat

theorem past {s} (reach : Reachable (machine c) s) : Past s := by
  induction reach with
  | start h => rw [h.1]; simp [Past,initial]
  | @next x e y _ stepOK ih =>
    change step c x e = some y at stepOK
    cases e with
    | send id =>
      obtain ⟨rfl,l,hit,rfl⟩ := sent c stepOK
      obtain ⟨permit,_,_,used⟩ := ticket_spec c x l hit
      have idle := permit.2.2.1
      simp only [Past,idle,Bool.toNat_false,Nat.add_zero] at ih
      simp only [Past,dispatched,used,List.mem_cons,Bool.toNat_true]
      rintro v (rfl | hv)
      · exact Nat.le_refl _
      · exact Nat.le_succ_of_le (ih v hv)
    | post id r =>
      simp [step] at stepOK
      obtain ⟨⟨pending,_⟩,rfl⟩ := stepOK
      simpa [Past,posted,Accounting.record,pending] using ih
    | _ => simp [step] at stepOK; subst y; exact ih

/-- A real producer for the continuation gate: after a successful settlement,
there is an unused logical activation and sufficient ledger room exactly when
the route permits another turn. A positive allowance alone is insufficient. -/
theorem available {s} (reach : Reachable (machine c) s) (idle : s.pending = false)
    (prior : 0 < s.bill.calls) :
    (ticket c s).isSome = true ↔ SigilGoal.signal s.goal (gate c s) = true := by
  obtain ⟨_,⟨_,bound⟩,_,count,_⟩ := (safe c).reachable reach
  have unused : fresh c s ∉ s.tickets.used := by
    intro mem
    have h := past c reach _ mem
    simp [fresh,key,idle] at h
    omega
  constructor
  · intro h
    obtain ⟨l,hit⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨permit,_⟩ := ticket_spec c s l hit
    obtain ⟨_,_,_,who,active,room,queue,cancel,price⟩ := permit
    have owner := who.resolve_left (Nat.ne_of_gt prior)
    simp [SigilGoal.signal,SigilQueue.delivery,gate,owner,SigilGoal.allowed,active,room,queue,cancel,price]
  · intro signal
    have room : s.bill.calls < c.limit := by
      simp [SigilGoal.signal,SigilGoal.allowed,gate] at signal
      exact of_decide_eq_true signal.2.1.1.1.2
    have left : 0 < s.tickets.left := by simp [idle] at count; omega
    obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt left)
    simp [ticket,idle,Nat.ne_of_gt prior,SigilGoal.ask,signal,claim,hn,ready,unused]

-- Only the reviewed route can begin a live continuation. A separate
-- lower-limit probe represents an exhausted BeginTurn that revokes delivery.
@[coder_level 0] inductive Phase | pending | ready | delivered | begun | stopped
  deriving DecidableEq

@[coder_level 1] inductive Action where
  | finish (turn view : Nat)
  | deliver (owner : Nat)
  | exhaust | beginTurn | ask
  deriving DecidableEq

@[coder_level 0] inductive Result | sealed | reminder | revoked | began | sent | stale | limit | skipped
  deriving DecidableEq

@[coder_level 1] structure Window where
  session : State
  view : Nat

variable (w : Window)

@[coder_invariant, coder_level 2] def Settled : Prop :=
  Reachable (machine c) w.session ∧ w.session.pending = false ∧ 0 < w.session.bill.calls

@[coder_level 2] theorem from_post {s t id r} (reach : Reachable (machine c) s)
    (hit : step c s (.post id r) = some t) (view : Nat) : Settled c ⟨t,view⟩ := by
  refine ⟨.next reach (show (machine c).step s (.post id r) t from hit),?_⟩
  simp [step] at hit
  rw [← hit.2]
  exact ⟨rfl,Nat.succ_pos _⟩

-- Runtime handles are distinct: turn number, view generation and session.
-- End the window at the next send or at any denial. An exhausted begin can
-- only be followed by a stale delivery attempt, never another callback.
@[coder_level 2] def applyAction (p : Phase) (a : Action) : Result × Phase :=
  match p,a with
  | .pending,.finish turn view =>
    if turn = w.session.bill.calls ∧ view = w.view then (.sealed,.ready) else (.stale,.stopped)
  | .ready,.deliver owner =>
    if owner ≠ c.owner then (.stale,.stopped)
    else if c.limit ≤ w.session.bill.calls then (.limit,.stopped)
    else if SigilGoal.allowed w.session.goal (gate c w.session) then (.reminder,.delivered)
    else (.skipped,.stopped)
  | .ready,.exhaust => (.revoked,.stopped)
  | .delivered,.beginTurn => (.began,.begun)
  | .begun,.ask => (.sent,.stopped)
  | _,_ => (.stale,.stopped)

-- Abstract protocol counts milestones still required before a request.
-- Preserve action arguments and outcomes in the observable alphabet.
@[coder_level 0] abbrev Event := Action × Result

@[coder_level 0] def remaining : Phase → Nat
  | .pending => 4 | .ready => 3 | .delivered => 2 | .begun => 1 | .stopped => 0

def authorized := Permit c w.session (.send (fresh c w.session)) ∧
  ∃ l, ticket c w.session = some l

def permission (n : Nat) : Event → Prop
  | (.deliver owner,.reminder) => n = 3 ∧ owner = c.owner ∧ authorized c w
  | (.beginTurn,.began) => n = 2 ∧ authorized c w
  | (.ask,.sent) => n = 1 ∧ authorized c w
  | _ => True

@[coder_invariant] def Ready (n : Nat) : Prop := n ≤ 4 ∧ (n = 2 ∨ n = 1 → authorized c w)

def protocol : Machine Nat Event where
  init := (· = 4)
  valid := Ready c w
  permitted := permission c w
  step := fun n e m => match e with
    | (.finish turn view,.sealed) => n = 4 ∧ turn = w.session.bill.calls ∧ view = w.view ∧ m = 3
    | (.deliver owner,.reminder) => n = 3 ∧ owner = c.owner ∧
        SigilGoal.signal w.session.goal (gate c w.session) = true ∧ m = 2
    | (.beginTurn,.began) => n = 2 ∧ m = 1
    | (.ask,.sent) => n = 1 ∧ m = 0
    | (_, .stale) => n ≠ 0 ∧ m = 0
    | (.exhaust,.revoked) | (.deliver _,.limit) | (.deliver _,.skipped) => n = 3 ∧ m = 0
    | _ => False

theorem authorized_of_signal (settled : Settled c w)
    (ok : SigilGoal.signal w.session.goal (gate c w.session) = true) : authorized c w := by
  obtain ⟨reach,idle,prior⟩ := settled
  obtain ⟨l,h⟩ := Option.isSome_iff_exists.mp ((available c reach idle prior).mpr ok)
  exact ⟨(ticket_spec c _ _ h).1,l,h⟩

theorem protocol_safe (h : Settled c w) : Safe (protocol c w) := by
  constructor
  · rintro n rfl; simp [protocol,Ready]
  · rintro n ⟨op,result⟩ m valid stepOK
    have grant := authorized_of_signal c w h
    cases op <;> cases result <;>
      simp [protocol,Ready,permission] at valid stepOK ⊢ <;> grind

def host : Machine Phase Event where
  init := (· = .pending)
  valid := fun p => Ready c w (remaining p)
  permitted := fun p => permission c w (remaining p)
  step := fun p e q => p ≠ .stopped ∧ applyAction c w p e.1 = (e.2,q)

def refines (h : Settled c w) : Refinement (host c w) (protocol c w) (fun e => [e]) (fun e => [e]) where
  state := remaining
  event := some
  start := by rintro p rfl; rfl
  simulate := by
    rintro p ⟨op,result⟩ q _ ⟨live,run⟩
    refine ⟨?_,rfl,fun h => h⟩
    have view := ((safe c).reachable h.1).2.2.2.2.1
    have owner : w.session.view = some c.owner := by
      simpa [h.2.1,Nat.ne_of_gt h.2.2] using view
    have signal : SigilGoal.signal w.session.goal (gate c w.session) =
        SigilGoal.allowed w.session.goal (gate c w.session) := by
      simp [SigilGoal.signal,gate,owner,SigilQueue.delivery]
    cases p <;> cases op <;> simp [applyAction] at run live <;>
      (repeat' split at run) <;> (try simp only [Prod.mk.injEq] at run) <;>
      obtain ⟨rfl,rfl⟩ := run <;> simp_all [protocol,remaining]

-- All attempts and results remain visible, even a failed step. No trace
-- may append work after a stop, reuse one delivery, or jump directly to ask.
@[coder_level 0] def records (e : Event) := [e]

@[coder_level 2] theorem bounds {n m xs} (run : Execution (protocol c w) records n xs m) :
    xs.length + m ≤ n ∧
    (xs.map Prod.snd).count .reminder ≤ (decide (3 ≤ n)).toNat ∧
    ((.ask,.sent) ∈ xs → n ≤ 1 ∨ (.beginTurn,.began) ∈ xs) := by
  induction run with
  | nil => simp
  | @cons n e t xs m hit _ ih =>
    obtain ⟨op,result⟩ := e
    cases op <;> cases result <;> simp [protocol] at hit <;>
      simp [records,Bool.toNat] at ih ⊢ <;> grind

@[coder_level 2] theorem ordered {xs q} (h : Settled c w) (run : Execution (host c w) records .pending xs q) :
    xs.length + remaining q ≤ 4 ∧ (xs.map Prod.snd).count .reminder ≤ 1 ∧
      ((.ask,.sent) ∈ xs → (.beginTurn,.began) ∈ xs) := by
  have projected : Execution (protocol c w) records 4 xs (remaining q) :=
    (refines c w h).trace (.start rfl) run
  simpa using bounds c w projected

theorem send_authorized {p q} (h : Settled c w) (reach : Reachable (host c w) p)
    (send : (host c w).step p (.ask,.sent) q) :
    Permit c w.session (.send (fresh c w.session)) ∧
    ∃ next, step c w.session (.send (fresh c w.session)) = some next ∧
      Reachable (machine c) next := by
  have grant := (refines c w h).dispatch (protocol_safe c w h) reach send
  change remaining p = 1 ∧ authorized c w at grant
  obtain ⟨_,permit,l,hit⟩ := grant
  have ok : step c w.session (.send (fresh c w.session)) = some (dispatched w.session l) := by
    simp [step,hit]
  exact ⟨permit,_,ok,.next h.1 (show (machine c).step _ (.send (fresh c w.session)) _ from ok)⟩

-- Membership alone would not prove ordering. Index the unique successful
-- suffix by the protocol's remaining rank and rule out work after a send.
@[coder_level 0] def success : List Event :=
  [(.finish w.session.bill.calls w.view,.sealed),(.deliver c.owner,.reminder),
   (.beginTurn,.began),(.ask,.sent)]

@[coder_level 2] theorem exact_suffix {n m xs} (run : Execution (protocol c w) records n xs m)
    (send : (.ask,.sent) ∈ xs) : xs = (success c w).drop (4 - n) := by
  induction run with
  | nil => contradiction
  | @cons n e t xs m hit tail ih =>
    have empty : t = 0 → xs = [] := by
      have h := (bounds c w tail).1
      intro zero; apply List.length_eq_zero_iff.mp; omega
    obtain ⟨op,result⟩ := e
    cases op <;> cases result <;> simp [protocol] at hit <;>
      simp [records] at send ⊢ <;> simp_all [success]

@[coder_level 2] theorem ordered_send {xs q} (h : Settled c w) (run : Execution (host c w) records .pending xs q)
    (send : (.ask,.sent) ∈ xs) : xs = success c w := by
  have projected : Execution (protocol c w) records 4 xs (remaining q) :=
    (refines c w h).trace (.start rfl) run
  exact exact_suffix c w projected send

-- Executable witnesses start at an actual session admission and settlement.
@[coder_level 0] def config (limit : Nat) : Config := {fixture 100 with owner := 0, limit}

@[coder_level 2] def answer (limit : Nat) (queued : Bool) : Window :=
  let cfg := config limit
  let s := (advance cfg true {state := initial cfg} (measured .progress)).state
  ⟨{s with queued},1⟩

@[coder_level 1] private theorem prepend {cfg : Config} {a : Window} {p t q : Phase} {e : Event} {xs : List Event}
    (hit : (host cfg a).step p e t) (tail : Execution (host cfg a) records t xs q) :
    Execution (host cfg a) records p (e :: xs) q := .cons hit tail

@[coder_level 4] theorem witnesses :
    let cfg := config 2
    let a := answer 2 false
    Settled cfg a ∧ Execution (host cfg a) records .pending (success cfg a) .stopped ∧
    Execution (host cfg a) records .pending [(.finish 1 1,.sealed),(.deliver 1,.stale)] .stopped := by
  intro cfg a
  have init : Reachable (machine cfg) (initial cfg) := .start ⟨rfl,by simp [cfg,config,fixture,Admissible,Option.mem_def]⟩
  have reach := advance_reachable cfg true {state := initial cfg} (measured .progress) init
  refine ⟨⟨reach,rfl,by decide⟩,?_,?_⟩
  · change Execution (host cfg a) records .pending [(.finish 1 1,.sealed),(.deliver 0,.reminder),
      (.beginTurn,.began),(.ask,.sent)] .stopped
    refine prepend (t := .ready) ⟨by decide,rfl⟩ ?_
    refine prepend (t := .delivered) ⟨by decide,rfl⟩ ?_
    refine prepend (t := .begun) ⟨by decide,rfl⟩ ?_
    exact prepend (t := .stopped) ⟨by decide,rfl⟩ .nil
  · refine prepend (t := .ready) ⟨by decide,rfl⟩ ?_
    exact prepend (t := .stopped) ⟨by decide,rfl⟩ .nil

end Coder.System.Delivery
