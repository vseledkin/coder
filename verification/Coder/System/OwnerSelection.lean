import Coder.System.Settlement

/-! Goal commands and branch installation in the same writer projection as
physical sends. Selection changes follow successful publication only. A
pending fork is not this operation: first a historical projection has to
be recovered without changing its source. -/
namespace Coder.System.Ownership
open AccountedGoal

@[coder_level 1] structure Intent where
  cap : Option Nat
  cmd : Lifecycle.Command
  checks : Lifecycle.Checks

@[coder_level 1] def intent (i : Intent) : Proposal := ⟨i.cap,.command i.cmd i.checks⟩

@[coder_level 3] def command (s : State) (i : Intent) : State :=
  {s with goal := advance s.goal (intent i)}

@[coder_level 1] theorem pending_command (g : Lifecycle.State) (i : Lifecycle.Command)
    (x : Lifecycle.Checks) : (Lifecycle.command g i x).2.pending = g.pending := by
  cases i <;> simp only [Lifecycle.command,Lifecycle.inFlight,Lifecycle.launch,Lifecycle.store]
  all_goals repeat first | rfl | split

variable {s t : State}

@[coder_level 3] theorem edited (ok : Coherent s) (i : Intent) :
    let t := command s i
    Coherent t ∧ t.journal = s.journal ∧ t.outstanding = s.outstanding ∧
    t.goal.meter.bill = s.goal.meter.bill ∧
    (s.outstanding ≠ none → t.goal.localState = s.goal.localState) ∧
    t.goal.localState.revision = s.goal.localState.revision +
      (if result s.goal (intent i) = .started ∨ result s.goal (intent i) = .saved
       then (Lifecycle.revises i.cmd).toNat else 0) := by
  intro t
  have bill : t.goal.meter.bill = s.goal.meter.bill :=
    (history ok.1 [intent i]).2.2.2.2.1
  let x := {i.checks with admission := i.checks.admission && allowed s.goal.meter i.cap}
  have still (p : Open) (h : s.outstanding = some p) :
      t.goal.localState = s.goal.localState := (Lifecycle.frozen (linked ok h).2.1 i.cmd x).1
  refine ⟨⟨preserve ok.1 _,bill.trans ok.2.1,ok.2.2.1,?_⟩,rfl,rfl,bill,?_,
    (Lifecycle.versions s.goal.localState i.cmd x).2.1⟩
  · change match s.outstanding with
      | none => t.goal.localState.pending = false
      | some p => Linked t p
    cases e : s.outstanding with
    | none =>
      have idle : s.goal.localState.pending = false := by simpa only [e] using ok.2.2.2
      exact (pending_command s.goal.localState i.cmd x).trans idle
    | some p =>
      obtain ⟨⟨binding,epoch,turn,visit⟩,busy,len,seq,prior,channel⟩ := linked ok e
      exact ⟨⟨binding,epoch,by rw [still p e,turn],visit⟩,by rw [still p e,busy],len,seq,prior,channel⟩
  · intro h; obtain ⟨p,hp⟩ := Option.ne_none_iff_exists'.mp h; exact still p hp

-- Allocation and lock acquisition are environmental preconditions. In
-- particular a reused filename is not evidence of a fresh directory.
@[coder_level 2] abbrev Separate (a b : Binding) : Prop :=
  a.workspace = b.workspace ∧ a.root.store = b.root.store ∧
  a.root.record ≠ b.root.record ∧ a.root.directory ≠ b.root.directory ∧
  a.descriptor ≠ b.descriptor ∧ a.conversation ≠ b.conversation

@[coder_level 3] def inheritBook (s : State) (b : Binding) (g : Nat) : State :=
  ⟨⟨b,g,0,none⟩,Fork.branch b.root.record s.goal,s.journal,none⟩

@[coder_level 3] def install (s : State) (b : Binding) (g : Nat) : Option State :=
  if s.outstanding.isNone ∧ Separate s.selection.binding b then some (inheritBook s b g) else none

@[coder_level 3] theorem child (ok : Coherent s) {b : Binding} {g : Nat}
    (h : install s b g = some t) : Coherent t ∧ Separate s.selection.binding t.selection.binding ∧
    s.outstanding = none ∧ t.outstanding = none ∧ t.goal.localState.goal = none ∧
    authority t.selection = none ∧ t.journal = s.journal ∧ t.goal.meter.bill = s.goal.meter.bill ∧
    (∀ cap, allowed t.goal.meter cap = allowed s.goal.meter cap) ∧
    (∀ q cap, issue t cap q = none) ∧
    (∀ r : Lifecycle.Reply Session.Receipt, r.key.owner = s.selection.binding.root.record →
      result t.goal ⟨none,.reply r⟩ = .stale) := by
  simp [install] at h
  obtain ⟨⟨idle,apart⟩,rfl⟩ := h
  obtain ⟨valid,goal,_,bill,_,caps⟩ := Fork.inherits ok.1 b.root.record
  refine ⟨⟨valid,ok.2.1,ok.2.2.1,rfl⟩,apart,idle,rfl,goal,rfl,rfl,bill,caps,?_,?_⟩
  · intros; simp [issue,inheritBook,authority]
  · intros; rfl

end Coder.System.Ownership
