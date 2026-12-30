import Coder.System.GoalChallenge

/-! A busy screen can lag behind the writer. The command in the envelope
is the one normalized at Enter, not text reconstructed at dequeue. The
writer can execute any intervening history, including other deliveries.
Only the screen-to-driver channel is assumed intact. -/
namespace Coder.System.Goal
open Lifecycle AccountedGoal

@[coder_level 1] structure Packet where
  key : Token
  intent : BusyGoal.Intent

@[coder_level 2] def panel (s : Driver) : BusyGoal.Panel :=
  {busy := true,sample := sample s}

@[coder_level 2] def capture (s : Driver) (v : BusyGoal.Verb) : Option Packet := do
  let k ← s.slot
  let some d := (BusyGoal.screen (panel s) (.interrupt v)).2.delayed | none
  return ⟨k,d⟩

-- None denotes anything other than a canonical local form, including a
-- resolved message, picker choice, or delivery to another interpreter.
@[coder_level 2] def dispatch (t : Driver) (p : Packet) (operand : Option BusyGoal.Verb)
    (lock : Bool) (x : Checks) : Option Input :=
  if operand == some p.intent.verb && admits t p.key lock then
    some (.delayed p.key p.intent.verb lock x)
  else none

@[coder_level 3] def receivePacket (t : Driver) (p : Packet) (operand : Option BusyGoal.Verb)
    (lock : Bool) (x : Checks) : Driver :=
  match dispatch t p operand lock x with | none => t | some a => step t a

variable {i : Nat} {s : Driver} {p : Packet} {v : BusyGoal.Verb}

@[coder_level 2] theorem enter (held : capture s v = some p) :
    active s.book.localState ∧ s.slot = some p.key ∧ p.intent = ⟨v,sample s⟩ ∧
    BusyGoal.screen (panel s) (.interrupt v) = (.queued p.intent,
      {panel s with cancel := true,delayed := some p.intent}) := by
  have eq := BusyGoal.defer (panel s) v rfl rfl
  unfold capture at held
  rw [eq] at held
  cases slot : s.slot with
  | none => simp [slot] at held
  | some k =>
    cases a : active s.book.localState <;>
      simp [panel,sample,show s.book.localState.goal.any (·.status == .active) =
        active s.book.localState from rfl,slot,a] at held
    subst p
    exact ⟨rfl,rfl,rfl,by rw [eq]; exact ite_eq_left a⟩

@[coder_level 2] theorem mismatch (s : Driver) (p : Packet) (operand : Option BusyGoal.Verb)
    (lock : Bool) (x : Checks) (bad : operand ≠ some p.intent.verb ∨ lock = false) :
    dispatch s p operand lock x = none ∧ receivePacket s p operand lock x = s := by
  rcases bad with bad | bad <;> simp [dispatch,receivePacket,admits,bad]

@[coder_level 3] theorem crossing (pre gap : List Input) (v : BusyGoal.Verb) (p : Packet)
    (operand : Option BusyGoal.Verb) (lock : Bool) (x : Checks) (a : Input)
    (held : capture (execute (initial i) pre) v = some p)
    (sent : dispatch (execute (execute (initial i) pre) gap) p operand lock x = some a) :
    let s := execute (initial i) pre
    let t := execute s gap
    let u := receivePacket t p operand lock x
    (∃ left b right, pre = left ++ .work b :: right ∧
      let book := (execute (initial i) left).book
      result book b = .started ∧ Explicit (authorize book.meter b) ∧
      allowed book.meter b.cap ∧ p.key = identity (advance book b).localState) ∧
    operand = some v ∧ lock ∧ a = .delayed p.key v true x ∧
    GuardedBusy.agrees p.intent t.book.localState ∧ t.book.localState.pending = false ∧
    p.key.owner = i ∧ u.book = advance t.book (commandFor v x) ∧
    u.book.meter.bill = t.book.meter.bill ∧ Bound i u ∧
    ∀ later other locked y, dispatch (execute u later) p other locked y = none := by
  intro s t u
  have ok : Bound i (initial i) := ⟨AccountedGoal.initial i,by simp [initial]⟩
  have first := (history ok pre).1
  have last := (history first gap).1
  obtain ⟨live,slot,verb,_⟩ := enter held
  have birth := source (initial i) pre slot
  simp only [initial,reduceCtorEq,false_or] at birth
  have original := sent
  unfold dispatch at sent
  split at sent
  · rename_i yes
    simp only [Bool.and_eq_true,beq_iff_eq,verb] at yes
    obtain ⟨same,hit⟩ := yes
    obtain ⟨lease,free,_,owner,_,book,_,_,bill⟩ := accepted last lock hit v x
    subst lock
    have agrees := (delivery first live slot gap v x hit).1
    have event : a = .delayed p.key v true x := by
      rw [verb] at sent; exact (Option.some.inj sent).symm
    have next : u = step t (.delayed p.key v true x) := by
      unfold u receivePacket
      rw [original,event]
    rw [next]
    refine ⟨birth,same,rfl,event,verb.symm ▸ agrees,free,owner,book,bill,preserve last _,?_⟩
    intro later other locked y
    have gone := (once last true hit v x later v y).1
    simp [dispatch,admits,t,s,gone]
  · contradiction

end Coder.System.Goal

namespace Coder.System.Goal.Controls

@[coder_level 3] theorem packets :
    let s := step (initial 7) launch
    let p : Packet := ⟨seen,⟨.pause,sample s⟩⟩
    let t := execute s (gap true false)
    let peer := execute s (gap true true)
    let event := Input.delayed seen .pause true {}
    capture s .pause = some p ∧
    dispatch t p (some .pause) true {} = some event ∧
    dispatch t p (some .clear) true {} = none ∧
    dispatch t p none true {} = none ∧
    dispatch t p (some .pause) false {} = none ∧
    dispatch peer p (some .pause) true {} = none ∧
    dispatch (step t event) p (some .pause) true {} = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Coder.System.Goal.Controls
