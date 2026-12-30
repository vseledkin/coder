import Coder.System.Posting
import Coder.System.MultiWindow

/-! Cut a serialized history at completed logical turns, not at tool
responses. Full physical attempts, including refusals, determine the
ordered receipt list. Commands can occur only between settled turns.
Unfinished turns remain obligations of Physical, not zero-cost cuts. -/
namespace Coder.System.SettledTurns
open MultiWindow Physical Exchanges
open AccountedGoal (Joint)

@[coder_level 1] structure Segment where
  cap : Option Nat
  permit : Bool
  log : List (Event × Effect)
  waiting : State
  last : Packet

@[coder_level 1] def Segment.events (b : Segment) := b.log ++
  [(Event.callback (stamp b.waiting) b.last,Effect.post (stamp b.waiting) b.last)]

@[coder_level 1] def Segment.job (b : Segment) : Job :=
  ⟨b.waiting.turn,(b.log.map Prod.snd).filterMap packet,b.last,b.cap,b.permit⟩

@[coder_level 3] def Delivered (s : Joint) (b : Segment) (g : Goal.State) :=
  let h := hold s b.job
  AccountedGoal.result s b.job.ask = .sent ∧ h.localState.goal = some g ∧
    (∃ seen, Posting.Attempts b.cap (Posting.beginTurn h g seen) b.log b.waiting) ∧
    b.waiting.phase = .owed ∧ (record b.waiting b.last).phase = .closed

variable {s : Joint} {i : Nat} {b : Segment} {g : Goal.State}

@[coder_level 3] theorem project_turn (ok : Ready i s) (path : Delivered s b g) :
    let j := b.job
    let h := hold s j
    let u := record b.waiting b.last
    let t := step s (.turn j)
    MultiWindow.admit s j = some g ∧ t.localState.goal = some u.data.goal ∧
    t.meter = u.data.meter ∧ (∃ seen, Posting.Attempts b.cap (Posting.beginTurn h g seen) b.events u) ∧
    receipts s (.turn j) = ((b.events.map Prod.snd).filterMap packet).map Packet.receipt ∧
    keys s (.turn j) = [b.waiting.turn] ∧
    (b.events.map Prod.snd).filterMap launched = (b.events.map Prod.snd).filterMap Physical.paid ∧
    ((b.events.map Prod.snd).filterMap Physical.paid).Nodup := by
  intro j h u t
  obtain ⟨sent,goal,⟨seen,exec⟩,owed,close⟩ := path
  have valid : AccountedGoal.Valid i h := AccountedGoal.preserve ok.1 j.ask
  have pend : h.localState.pending :=
    (Lifecycle.issued_key s.localState (j.permit && AccountedGoal.allowed s.meter j.cap) sent).2.2.2.1
  have run := Posting.effects exec
  have init : Valid b.cap (Posting.beginTurn h g seen) := Posting.initial valid goal
  obtain ⟨hit,legal,_⟩ := Posting.settle valid goal pend run owed close
  have tag : j.token = Lifecycle.key h.localState := (Physical.history init run).2.2.2.1
  have accept : MultiWindow.admit s j = some g := (admitted s j g).mpr ⟨sent,tag,goal,legal⟩
  have full : Posting.Attempts b.cap (Posting.beginTurn h g seen) b.events u := by
    suffices ∀ {a xs}, Posting.Attempts b.cap a xs b.waiting →
        Posting.Attempts b.cap a (xs ++ [(Event.callback (stamp b.waiting) b.last,
          Effect.post (stamp b.waiting) b.last)]) u from this exec
    intro a xs pre
    generalize eq : b.waiting = w at pre
    induction pre with
    | nil => subst_vars; exact .cons (e := (Event.callback (stamp b.waiting) b.last,
        Effect.post (stamp b.waiting) b.last)) hit .nil
    | @cons a e v xs z st _ ih => exact .cons (e := e) st (ih eq)
  have path' := Posting.effects full
  obtain ⟨unique,count,_⟩ := conserved init rfl path'
  have agree : u.data = j.packets.foldl pay ⟨g,h.meter⟩ := by
    have eq := (Physical.history init path').2.2.1
    simpa [Segment.events,packet,Job.packets,j,Segment.job,Posting.beginTurn,h] using eq
  obtain ⟨_,_,_,goal',meter',_⟩ := MultiWindow.paid ok accept
  refine ⟨accept,?_,?_,⟨seen,full⟩,?_,?_,?_,unique⟩
  · rw [agree]; exact goal'
  · rw [agree]; exact meter'
  · simp only [receipts,accept,Option.isSome_some,ite_true]
    simp [Segment.events,packet,Job.packets,j,Segment.job]
  · simp [keys,accept]; rfl
  · simpa [debt,u,close] using count

-- A rejected proposal is distinct from a physical attempt. It is allowed
-- to contribute no packets only if it was refused before any dispatch.
@[coder_level 1] inductive Cut where
  | command (ctl : Control) (cap : Option Nat)
  | denied (cap : Option Nat) (permit : Bool)
  | delivered (b : Segment)
  | ordinary (cap : Option Nat) (r : Session.Receipt)

@[coder_level 1] def Cut.actions : Cut → List Action
  | .command ctl cap => [.boundary ctl cap]
  | .denied .. => []
  | .delivered b => [.turn b.job]
  | .ordinary cap r => [.ordinary cap r]

@[coder_level 1] def Cut.billed : Cut → List Session.Receipt
  | .delivered b => ((b.events.map Prod.snd).filterMap packet).map Packet.receipt
  | .ordinary _ r => [r]
  | _ => []

@[coder_level 0] def Cut.turns : Cut → List Lifecycle.Key
  | .delivered b => [b.waiting.turn]
  | _ => []

@[coder_level 3] def Cut.allowed (s : Joint) : Cut → Prop
  | .command .. => True
  | .denied cap pass => AccountedGoal.result s ⟨cap,.dispatch pass⟩ ≠ .sent
  | .delivered b => ∃ g, Delivered s b g
  | .ordinary cap _ => outside s cap = true

@[coder_invariant, coder_level 3] def Schedule (s : Joint) : List Cut → Prop
  | [] => True
  | a :: xs => a.allowed s ∧ Schedule (execute s a.actions) xs

@[coder_level 3] theorem denied (ok : Ready i s) (cap : Option Nat) (b : Bool)
    (h : AccountedGoal.result s ⟨cap,.dispatch b⟩ ≠ .sent) :
    AccountedGoal.advance s ⟨cap,.dispatch b⟩ = s := by
  have notBusy := ok.2
  simp only [AccountedGoal.result,AccountedGoal.authorize,Lifecycle.apply,Lifecycle.send,notBusy] at h
  simp only [AccountedGoal.advance,AccountedGoal.authorize,AccountedGoal.impact,Lifecycle.next,
    Lifecycle.apply,Lifecycle.send,notBusy,Lifetime.step]
  cases he : s.localState.goal <;> simp [he] at h ⊢
  split <;> simp_all

@[coder_level 3] theorem single (ok : Ready i s) (a : Cut) (h : a.allowed s) :
    project receipts s a.actions = a.billed ∧ project keys s a.actions = a.turns := by
  cases a with
  | command | denied => exact ⟨rfl,rfl⟩
  | ordinary cap r =>
    change outside s cap = true at h
    simp [Cut.actions,Cut.billed,Cut.turns,project,receipts,h,keys]
  | delivered b =>
    obtain ⟨g,path⟩ := h
    obtain ⟨_,_,_,_,charges,labels,_⟩ := project_turn ok path
    simp [Cut.actions,Cut.billed,Cut.turns,project,charges,labels]

@[coder_level 3] theorem project_all (ok : Ready i s) {xs : List Cut} (run : Schedule s xs) :
    project receipts s (xs.flatMap Cut.actions) = xs.flatMap Cut.billed ∧
    project keys s (xs.flatMap Cut.actions) = xs.flatMap Cut.turns := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons a xs ih =>
    obtain ⟨here,later⟩ := run
    obtain ⟨ra,ka⟩ := single ok a here
    obtain ⟨rs,ks⟩ := ih (MultiWindow.history ok a.actions).1 later
    simp only [List.flatMap_cons,split_project,ra,ka,rs,ks,and_self]

@[coder_level 3] theorem history (ok : Ready i s) {xs : List Cut} (run : Schedule s xs) :
    let t := execute s (xs.flatMap Cut.actions)
    let rs := xs.flatMap Cut.billed
    Ready i t ∧ (xs.flatMap Cut.turns).Nodup ∧
    (∀ k ∈ xs.flatMap Cut.turns, k.owner = i ∧ Lifecycle.Retired t.localState k) ∧
    t.meter.bill = (rs.map Session.Receipt.call).foldl Accounting.record s.meter.bill ∧
    t.meter.bill.calls = s.meter.bill.calls + rs.length ∧
    (t.meter.bill.complete = true ↔ s.meter.bill.complete = true ∧ ∀ r ∈ rs, r.amount.isSome = true) ∧
    (t.meter.bill.priced = true ↔ s.meter.bill.priced = true ∧ ∀ r ∈ rs, r.charge.isSome = true) := by
  intro t rs
  obtain ⟨charges,labels⟩ := project_all ok run
  have h := MultiWindow.history ok (xs.flatMap Cut.actions)
  have a := ledger ok (xs.flatMap Cut.actions)
  dsimp only at a
  rw [charges,labels] at a h
  obtain ⟨_,_,bill,count,known,price,_⟩ := a
  obtain ⟨ready,_,_,_,_,nd,all⟩ := h
  exact ⟨ready,nd,fun k mem => ⟨(all k mem).1,(all k mem).2.2⟩,bill,count,known,price⟩

-- The atomic window alone accepts a singleton read and the same read
-- followed by another reply. The closed-post cut excludes the short one.
@[coder_level 2] theorem no_short (h : Delivered s b g) (tools : b.last.tools ≠ []) :
    (pay b.waiting.data b.last).goal.status ≠ .active := by
  intro live
  have closed := h.2.2.2.2
  simp [record,live,tools] at closed

namespace Witness
open UnknownWindow.Demo

@[coder_level 1] def launch : Cut := .command (.command (.replace ⟨9,8⟩ (some 100) .plain) {}) none
@[coder_level 1] def segment : Segment :=
  ⟨none,true,Posting.Demo.trace.take 7,Posting.Demo.wait,missing⟩
@[coder_level 1] def start := AccountedGoal.start 17
@[coder_level 3] def beginState := execute start launch.actions
@[coder_level 3] def doneState := step beginState (.turn segment.job)
@[coder_level 1] def xs : List Cut := [launch,.delivered segment,.denied none true]

@[coder_level 3] theorem delivered : Delivered beginState segment here.goal := by
  refine ⟨rfl,rfl,⟨false,?_⟩,rfl,rfl⟩
  open Posting.Demo in
    change Posting.Attempts none Posting.Demo.start (trace.take 7) wait
    refine .cons (e := (Event.ask false,Effect.refuse)) (t := Posting.Demo.start) rfl ?_
    refine .cons (e := (Event.ask true,Effect.send one)) (t := sent) rfl ?_
    refine .cons (e := (Event.stop,Effect.refuse)) (t := sent) rfl ?_
    refine .cons (e := (Event.callback one first,Effect.post one first)) (t := mid) rfl ?_
    refine .cons (e := (Event.ask true,Effect.send two)) (t := wait) rfl ?_
    refine .cons (e := (Event.callback one first,Effect.refuse)) (t := wait) rfl ?_
    exact .cons (e := (Event.ask true,Effect.refuse)) rfl .nil

@[coder_level 3] theorem schedule : Schedule start xs ∧ Ready 17 doneState ∧
    doneState.localState.goal = some ⟨9,.usageLimited,some 100,27,1⟩ ∧
    doneState.meter.bill.calls = 2 ∧ xs.flatMap Cut.turns = [segment.job.token] ∧
    xs.flatMap Cut.billed = [first.receipt,missing.receipt] ∧
    ∀ j : Job, MultiWindow.admit doneState j = none := by
  have off : Lifecycle.active doneState.localState = false := rfl
  have run : Schedule start xs := ⟨trivial,⟨_,delivered⟩,(stopped off segment.job).1,trivial⟩
  exact ⟨run,(history (initial 17) run).1,rfl,rfl,rfl,rfl,fun j => (stopped off j).2⟩

end Witness

end Coder.System.SettledTurns
