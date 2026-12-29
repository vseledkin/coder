import Coder.System.HandoffOptions
import Coder.System.LeaveReload

/-! Bidirectional history frames on the split selection/prepare semantics.
In particular, offer loss can change the first verdict. A disconnected
result need not be a run of HandoffPrompt on the installation evidence. -/
namespace Coder.System.OfferReturn
open HandoffOptions
open HandoffPrompt (Input Draft Result resolve repark)
open HandoffReturn (idle replay)

variable {c : Case} {n m : List Nat} {x : Input} {d other : Draft}
  {es : List PermissionLoop.Event} {z : Result}

-- No stability of offers or success of the permission schedule required.
@[coder_level 3] theorem outward (c : Case) (x : Input) (es : List PermissionLoop.Event)
    (eq : resolve n d = resolve m other) :
    run c m x other es = (run c n x d es).map (repark m) := by
  by_cases ok : ∃ i, (HandoffOpen.run (evidence c)).outcome = .installed i
  · obtain ⟨i,hit⟩ := ok
    simp only [run,(HandoffOpen.bridge hit m).2.2,(HandoffOpen.bridge hit n).2.2,Option.bind_some,eq]
    have same : HandoffPrompt.judge (cache c) (HandoffOpen.route (evidence c) m i) x (resolve m other) =
        HandoffPrompt.judge (cache c) (HandoffOpen.route (evidence c) n i) x (resolve m other) := by
      cases resolve m other <;> rfl
    rw [same]
    exact HandoffPrompt.liftFinish (r := HandoffOpen.route (evidence c) n i) m _ es
  · have no := not_exists.mp ok
    simp [run,(HandoffOpen.denied no m).2,(HandoffOpen.denied no n).2]

@[coder_level 4] theorem inward {b : Case} {y : Input} {fs : List PermissionLoop.Event} {w : Result}
    (one : run c n x d es = some z) (two : run b n y other fs = some w)
    (cut : idle z.state = idle w.state) (i : LeaveGuard.Idle) (req : LeaveGuard.Request) :
    replay z i req = replay w i req := by
  obtain ⟨left,selected,_⟩ := (framed one).2.1
  obtain ⟨right,active,_⟩ := (framed two).2.1
  simp [replay,cut,left,right,selected,active]

end Coder.System.OfferReturn
