import Coder.Sigil.TerminalGuard

/-! One accepted, durably reserved Bash batch. Only ordinary logged model
calls, successful I/O and fixed successful commands. Escape, if supplied,
is observed during the pre-hook. A decision to launch is not evidence of
an OS effect outside that profile. No active goal or mid-turn UI switch. -/
namespace Coder.System.LaunchWindow
open SigilHosts (Mode)
open SigilTerminalGuard (Identity live)

@[coder_level 1] structure Sample where
  command : Nat
  before : Identity
  final : Identity
  escape : Bool := false

-- Native has no graph binding: a saved config edit is NOT a new value
-- of its live allow_bash. The graph rereads the bound selection.
@[coder_level 2] def check (m : Mode) (on : Bool) (held seen : Identity) : Bool :=
  match m with
  | .native => on
  | .graph => live on held seen == .workspace

@[coder_level 0] inductive Outcome where
  | early | killed | late | ran
  deriving DecidableEq

@[coder_level 2] def call (m : Mode) (on : Bool) (held : Identity) (a : Sample) : Outcome :=
  if !check m on held a.before then .early
  else if a.escape then .killed
  else if !check m on held a.final then .late
  else .ran

@[coder_level 2] theorem exact_gate (m : Mode) (on : Bool) (held : Identity) (a : Sample) :
    call m on held a = .ran ↔ on ∧ ¬a.escape ∧
      (m = .graph → held = a.before ∧ held = a.final) := by
  cases m <;> simp [call,check,live] <;> grind

@[coder_level 0] structure Entry where
  command : Nat
  outcome : Outcome
  deriving DecidableEq

-- A refusal consumes a slot but does not stop the batch. The first poll
-- after Escape stops the suffix, leaving its placeholders in place.
@[coder_level 2] def batch (m : Mode) (on : Bool) (held : Identity) : List Sample → List Entry
  | [] => []
  | a :: xs =>
    let y := call m on held a
    ⟨a.command,y⟩ :: if y = .killed then [] else batch m on held xs

@[coder_level 2] def run (m : Mode) (on : Bool) (held perform : Identity) (xs : List Sample) :=
  if check m on held perform then batch m on held xs else []

-- Reconstruct an input position, including the exact processed prefix.
-- Repeated command labels do not entitle a later entry to use an earlier
-- command's successful observations.
@[coder_level 2] theorem position (m : Mode) (on : Bool) (held : Identity) (xs : List Sample)
    (ys zs : List Entry) (e : Entry) (hit : batch m on held xs = ys ++ e :: zs) :
    ∃ front a back, xs = front ++ a :: back ∧ front.length = ys.length ∧
      ys = front.map (fun x => ⟨x.command,call m on held x⟩) ∧
      (∀ y ∈ ys, y.outcome ≠ .killed) ∧ e = ⟨a.command,call m on held a⟩ := by
  induction xs generalizing ys with
  | nil => simp [batch] at hit
  | cons x xs ih =>
    cases ys with
    | nil => exact ⟨[],x,xs,rfl,rfl,rfl,by simp,(List.cons.inj hit).1.symm⟩
    | cons y ys =>
      obtain ⟨rfl,tail⟩ := List.cons.inj hit
      split at tail
      · simp at tail
      rename_i clear
      obtain ⟨front,a,back,split,sz,done,ok,same⟩ := ih ys tail
      refine ⟨x :: front,a,back,by rw [split];rfl,by simp [sz],by simp [done],?_,same⟩
      simpa using And.intro clear ok

@[coder_level 3] theorem authorized (m : Mode) (on : Bool) (held perform : Identity)
    (xs : List Sample) (ys zs : List Entry) (id : Nat)
    (hit : run m on held perform xs = ys ++ ⟨id,.ran⟩ :: zs) :
    on ∧ (∀ y ∈ ys, y.outcome ≠ .killed) ∧
    ∃ a, xs[ys.length]? = some a ∧ a.command = id ∧ ¬a.escape ∧
      (m = .graph → held = perform ∧ held = a.before ∧ held = a.final) := by
  unfold run at hit
  split at hit
  · rename_i good
    obtain ⟨front,a,back,rfl,len,_,prior,same⟩ := position m on held xs ys zs _ hit
    obtain ⟨rfl,gate⟩ := Entry.mk.inj same
    obtain ⟨active,ok,now⟩ := (exact_gate m on held a).mp gate.symm
    refine ⟨active,prior,a,by simp [← len],rfl,ok,fun graph => ⟨?_,now graph⟩⟩
    simp [graph,check,live] at good; grind
  · simp at hit

@[coder_level 0] inductive Mark where
  | pre | returned | effect (command : Nat) | post | turn
  deriving DecidableEq

@[coder_level 1] def audit (e : Entry) : List Mark :=
  match e.outcome with
  | .early => []
  | .killed => [.pre]
  | .late => [.pre,.returned]
  | .ran => [.pre,.returned,.effect e.command,.post]

@[coder_level 2] theorem effects (xs : List Entry) (id : Nat) :
    Mark.effect id ∈ xs.flatMap audit ++ [.turn] ↔ Entry.mk id .ran ∈ xs := by
  induction xs with
  | nil => simp
  | cons e xs ih =>
    simp [audit] at ih
    cases e with
    | mk n o => cases o <;> simp [audit,ih]

end Coder.System.LaunchWindow
