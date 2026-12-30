import Coder.System.BorrowTrace
import Coder.System.SyncedWriter

/-! Compose the setup, authenticated dialog, and all writer cuts into one
execution. Inspect/reserve/send are in the work suffix. Receipt reservation
and launch have distinct host guards; they do not change the writer. -/
namespace Coder.System.Authority.BorrowTrace
open EnrolledWriter (Profile joint)
variable (b : Profile)

@[coder_level 2] abbrev Run := Execution (machine b) (fun e => [e])

@[coder_level 3] theorem inputs (xs ys : List Enroll.Input) {t tail}
    (run : Run b (.idle (xs ++ ys),joint b (xs ++ ys)) tail t) :
    Run b (.idle xs,joint b xs) (ys.map Label.input ++ tail) t := by
  induction ys generalizing xs with
  | nil => simpa using run
  | cons i ys ih =>
    have step : Edge b (.idle xs,joint b xs) (.input i) (.idle (xs ++ [i]),joint b (xs ++ [i])) := by
      rw [EnrolledWriter.update]
      exact .input
    exact .cons step (ih (xs ++ [i]) (by simpa using run))

@[coder_level 3] def path (xs : List Enroll.Input) (es : List Event) : List Label :=
  .setup (setup b) :: .admit :: .release :: .renew (EnrolledWriter.renewals b) ::
    (xs.map Label.input ++ .borrow :: es.map Label.act)

@[coder_level 3] theorem enter (xs : List Enroll.Input)
    (quiet : (Enroll.screen b.host xs).menu = false) {t es}
    (run : Run b (.busy xs,joint b xs) (es.map Label.act) t) :
    Run b (.fresh,boot b) (path b xs es) t := by
  have setupPath := (EnrolledWriter.opening b).2.1
  have start : Edge b (.free,EnrolledWriter.waiting b) (.renew (EnrolledWriter.renewals b))
      (.idle [],joint b []) := by
    obtain ⟨_,path,_,current,_⟩ := EnrolledWriter.handoff b
    rw [← EnrolledWriter.rejoined]
    exact .renew path current
  exact .cons (.setupPath setupPath) (.cons Edge.admit
    (.cons (.release (EnrolledWriter.drop b)) (.cons start
      (inputs b [] xs (tail := .borrow :: es.map Label.act) (.cons (.borrow quiet) run)))))

-- No accepted or rejected local action may silently change the consent
-- generation. In particular all successful checks refer to the same grant.
@[coder_level 3] theorem current {xs s} (live : Reachable (machine b) (.busy xs,s)) :
    Current (EnrolledWriter.ctx b) s (EnrolledWriter.grant b xs) ∧
    s.env = (joint b xs).env ∧ s.writer.selection = (joint b xs).writer.selection := by
  have ok := (safe b).reachable live
  have same : s.writer.selection = (joint b xs).writer.selection := ok.2.2
  refine ⟨(current_iff ok.1).mp ?_,ok.2⟩
  change Ownership.authority s.writer.selection = _
  rw [same]; rfl

end Coder.System.Authority.BorrowTrace
namespace Coder.System.Authority.BoundRequest
open BorrowTrace (Run Edge path boot)
variable (j : Job)

@[coder_level 3] def history := path j.profile j.inputs
  (WorkChain.events (right j) (edit j) (request j) (wire j) (paid j))

@[coder_level 3] theorem execute :
    Run j.profile (.fresh,boot j.profile) (history j) (.busy j.inputs,closed j) ∧
    Reachable (BorrowTrace.machine j.profile) (.busy j.inputs,debt j) ∧
    Reachable (BorrowTrace.machine j.profile) (.busy j.inputs,closed j) := by
  have h := (chain j).1
  have init : Reachable (BorrowTrace.machine j.profile) (.fresh,boot j.profile) := .start rfl
  have first : Run j.profile (.fresh,boot j.profile)
      (path j.profile j.inputs [.inspect (right j) true,.work (.edit (edit j)) true,
        .work (.reserve none (request j)) true,.work (.send (wire j)) true,
        .work (.response (wire j) (.paid (paid j))) true]) (.busy j.inputs,debt j) := by
    apply BorrowTrace.enter _ _ j.quiet
    exact .cons (Edge.act trivial h.inspect) (.cons (Edge.act trivial h.edit)
      (.cons (Edge.act trivial h.reserve) (.cons (Edge.act trivial h.send)
        (.cons (Edge.act trivial h.response) .nil))))
  have run : Run j.profile (.fresh,boot j.profile) (history j) (.busy j.inputs,closed j) := by
    apply BorrowTrace.enter _ _ j.quiet
    exact .cons (Edge.act trivial h.inspect) (.cons (Edge.act trivial h.edit)
      (.cons (Edge.act trivial h.reserve) (.cons (Edge.act trivial h.send)
        (.cons (Edge.act trivial h.response) (.cons (Edge.act trivial h.settle) .nil)))))
  exact ⟨run,first.reachable init,run.reachable init⟩

end Coder.System.Authority.BoundRequest
