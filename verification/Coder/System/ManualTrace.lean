import Coder.System.ManualGate
import Coder.System.ManualReplay

/-! Refinement of the parked-command suffix of ManualReplay. A command has
already selected a nonempty, safe one-part plan. It can be refused at the
spending check, lose the reply after submission, or return a paid result.
This suffix excludes foreground starts and other writers. -/
namespace Coder.System.ManualTrace
open ManualReplay (Snapshot act restart)
open ManualGate (Frame Plan Valid gate run)
open Session (Receipt)

@[coder_level 1] structure Command where
  plan : Plan
  cap : Option Nat
  response : Option Receipt
  install : Bool

@[coder_level 2] def outcome (a : Command) : SummaryCut.Result :=
  match a.response with | none => .uncertain | some r => .response r a.install

@[coder_level 3] def apply (a : Command) (x : Frame) :=
  run .idle .manual a.plan x ⟨a.cap,true⟩ (outcome a)

@[coder_level 2] def update (s : Snapshot) (a : Command) :=
  act s (.purchase true a.cap a.response a.install)

@[coder_level 2] def posted (x : Frame) (a : Command) :=
  ((apply a x).1.bind SummaryCut.debit).toList

@[coder_invariant, coder_level 3] def Aligned (i : Nat) (x : Frame) (s : Snapshot) : Prop :=
  Valid i x ∧ Lifecycle.active x.state.localState = false ∧ s.owner = x.state ∧ s.estimated = x.estimated

variable {i : Nat} {x : Frame} {s : Snapshot}

@[coder_level 2] theorem reopen_idle (s : Snapshot) (off : Lifecycle.active s.owner.localState = false) :
    restart s = s := by
  have park : (Lifecycle.park s.owner.localState false).2 = s.owner.localState := by
    generalize s.owner.localState = t at off ⊢
    rcases t with ⟨owner,goal,rev,run,issued,pending⟩
    cases goal <;> cases pending <;> simp [Lifecycle.park,Lifecycle.active,Goal.reopen] at off ⊢ <;> grind
  unfold restart
  change {s with owner := ⟨(Lifecycle.park s.owner.localState false).2,s.owner.meter⟩} = s
  rw [park]

@[coder_level 3] theorem simulate (h : Aligned i x s) (a : Command) :
    let t := update s a
    let y := (apply a x).2
    Aligned i y t ∧ t.owner.localState = s.owner.localState ∧ t.estimated = s.estimated ∧
    t.parts = s.parts ++ posted x a ∧ t.attempts = s.attempts + 1 ∧
    t.wire = s.wire + (posted x a).length ∧
    t.owner.meter.bill = (posted x a).foldl (fun b r => Accounting.record b r.call) s.owner.meter.bill := by
  obtain ⟨ok,off,eq,est⟩ := h
  have valid : Valid i (apply a x).2 := ManualGate.preserve ok _ _ _ _ _
  have check : gate .idle .manual a.plan x ⟨a.cap,true⟩ = AccountedGoal.allowed x.state.meter a.cap := by
    apply Bool.eq_iff_iff.mpr; simp [ManualGate.caller,off]
  cases pay : AccountedGoal.allowed x.state.meter a.cap with
  | false => simp [Aligned,posted,update,act,eq,est,off,pay,apply,run,check,ok]
  | true =>
    refine ⟨⟨valid,?_,?_,?_⟩,?_⟩
    all_goals
      cases answer : a.response <;>
        simp [posted,update,act,eq,est,off,pay,apply,run,check,outcome,answer,SummaryCut.debit,
          SummaryCut.settle,SummaryCut.estimated,SummaryCut.post,
          reopen_idle] <;> rfl

@[coder_level 3] def debits (x : Frame) : List Command → List Receipt
  | [] => []
  | a :: rest => posted x a ++ debits (apply a x).2 rest

@[coder_level 3] theorem parked (h : Aligned i x s) (events : List Command) :
    let t := events.foldl update s
    let y := events.foldl (fun f a => (apply a f).2) x
    let rs := debits x events
    Aligned i y t ∧ t.owner.localState = s.owner.localState ∧ t.estimated = s.estimated ∧
    t.parts = s.parts ++ rs ∧ t.attempts = s.attempts + events.length ∧
    t.wire = s.wire + rs.length ∧
    t.owner.meter.bill = rs.foldl (fun b r => Accounting.record b r.call) s.owner.meter.bill := by
  induction events generalizing x s with
  | nil => simp [debits,h]
  | cons a rest ih =>
    obtain ⟨ok,same,est,parts,count,wire,book⟩ := simulate h a
    obtain ⟨link,still,exactEst,journal,total,sends,bill⟩ := ih ok
    simp only [List.foldl_cons, debits,List.length_cons,List.length_append,List.foldl_append]
    exact ⟨link,still.trans same,exactEst.trans est,by rw [journal,parts,List.append_assoc],
      by rw [total,count]; omega,by rw [sends,wire,Nat.add_assoc],by rw [bill,book]⟩
end Coder.System.ManualTrace
