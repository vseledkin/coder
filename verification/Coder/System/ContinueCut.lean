import Coder.System.RunVeto

/-! The driver's logical continuation decision after a previous issue.
This is not cancellation of an initial dispatch, or a network retry guard.
The terminal need not have forwarded the queued stop to the writer yet. -/
namespace Coder.System.ContinueCut
open RunVeto

@[coder_level 2] def forward (s : State) : PaintGuard.Event → Bool
  | .input (.issue b _) => s.ui.driver.box.writer.book.localState.issued == 0 || permits s b
  | _ => true

@[coder_level 3] def step (s : State) (e : PaintGuard.Event) : State :=
  if forward s e then RunVeto.step s e else s

@[coder_level 3] def run (s : State) (xs : List PaintGuard.Event) := xs.foldl step s

@[coder_level 3] def passed (s : State) : List PaintGuard.Event → List PaintGuard.Event
  | [] => []
  | e :: xs => (if forward s e then [e] else []) ++ passed (step s e) xs

@[coder_level 3] theorem project (s : State) (xs : List PaintGuard.Event) :
    run s xs = RunVeto.run s (passed s xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons e es ih =>
    change run (step s e) es = _
    rw [ih,passed]
    cases eq : forward s e <;> simp [eq,step,RunVeto.run]

@[coder_level 3] theorem necessary (s : State) (b : Bool) (cap : Option Nat)
    (sent : (step s (.input (.issue b cap))).ui.driver.box.writer.book.localState.issued ≠
      s.ui.driver.box.writer.book.localState.issued)
    (prior : s.ui.driver.box.writer.book.localState.issued ≠ 0) :
    b ∧ fresh s.ui ∧ Lifecycle.active s.ui.driver.box.writer.book.localState ∧ ¬s.veto := by
  unfold step at sent
  split at sent
  · rename_i ok
    simpa [forward,prior,permits,and_assoc] using ok
  · contradiction

@[coder_level 3] theorem denied (s : State) (b : Bool) (cap : Option Nat)
    (v : s.veto) (prior : s.ui.driver.box.writer.book.localState.issued ≠ 0) :
    step s (.input (.issue b cap)) = s := by
  simp [step,forward,prior,permits,v]

@[coder_level 3] theorem pays (s : State) (r : Lifecycle.Reply Session.Receipt) :
    step s (.input (.reply r)) = RunVeto.step s (.input (.reply r)) := rfl

namespace Demo
@[coder_level 2] def live := run (RunVeto.start 7)
  [.input (.acquire .current),.input (.direct (.replace ⟨9,13⟩ (some 100) .plain) {} none),
   .input .publish,.draw]

@[coder_level 2] def answer (s : State) := run s [.input (.indicator true),
  .input (.issue true none),.input (.reply ⟨⟨7,1,1,1⟩,DelayedReplay.receipt false⟩)]

@[coder_level 2] def stopped := answer (step live (.input (.key (some .pause))))

@[coder_level 3] theorem contrast :
    let clear := answer live
    let go := PaintGuard.Event.input (.issue true none)
    live.ui.driver.box.busy = false ∧ stopped.veto = true ∧
    stopped.ui.driver.box.mail.length = 1 ∧ stopped.ui.driver.box.writer.book.meter.bill.calls = 1 ∧
    stopped.ui.driver.box.writer.book.localState.issued = 1 ∧
    stopped.ui.driver.box.writer.book = clear.ui.driver.box.writer.book ∧
    (RunVeto.step stopped go).ui.driver.box.writer.book.localState.issued = 2 ∧
    step stopped go = stopped ∧ (step clear go).ui.driver.box.writer.book.localState.issued = 2 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
end Demo
end Coder.System.ContinueCut
