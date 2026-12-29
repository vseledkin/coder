import Coder.System.TurnEdge
import Coder.System.TurnFrame

/-! Anchor both replays at the very launch used by a private send. A stop
restricts the suffix of validator proposals, not the receipt we already owe. -/
namespace Coder.System.TurnEdge
open SecondWriter Continuation Session PendingInputs RouteCursor
open Attempts (run session)

variable (p : Bridge.Profile) (q : Plan) (a : PairAuthority.Scope) (screen : Bool)
variable {z u : Cursor} {v : Handles.Value} {id : Sigil.Visit}

@[coder_level 3] theorem initial_history (here : Reachable (RouteCursor.machine p q a screen) z) :
    Prefix p.cfg q.text [] (middle p q) := by
  have pre := ((RouteCursor.safe p q a screen).reachable here).1
  have ok := (ForegroundSpine.safe p q a screen).reachable pre
  have start := ((PairAuthority.safe p q a).reachable ok.1).2.1.1
  obtain ⟨_,_,_,_,_,room,_,_,allow⟩ := (enter p q start).2.2.2.2.2
  have cap : ∀ n ∈ p.cfg.cap, 0 < n := by
    intro n mem
    obtain ⟨total,_,lt⟩ := (Spending.allowed_iff ..).mp allow n mem
    exact Nat.lt_of_le_of_lt (Nat.zero_le _) lt
  have replay := first_replay p q start true
  unfold seedTrace at replay
  rw [(enter p q start).2.2.2.2.1] at replay
  have same : (first p.cfg q.text).state = middle p q := congrArg Session.Trace.state replay
  rw [← same]
  exact prefix_ok p.cfg q.text [] q.turn.view p.admissible room cap .nil

-- There need not be room for another request when a completion arrives.
-- Nor need the published status literally be complete: budget and usage
-- checks can take priority. All branches inhibit the next dispatch.
@[coder_level 3] theorem terminal {s w t : Session.State} {r : Turns.Round}
    {xs : List (Option Nat)} (h : Issued p.cfg s r xs w t)
    (done : r.receipt.update = .complete) : Progress.Denial p.cfg t := by
  apply Progress.Denial.goal
  have eq := Option.some.inj (((h.exclusive _ r.receipt).2.1.mpr rfl).symm.trans h.post)
  have active : w.goal.status = .active := by rw [h.goal]; exact h.authority.2.2.2.2.1
  rw [← eq]
  simp [posted,Goal.settle,active,done]
  split <;> first | decide | (split <;> decide)

@[coder_level 4] theorem close (here : Reachable (RouteCursor.machine p q a screen) z)
    (go : Move p q a screen z (.send v id) u) (xs : List (Option Nat)) (es : List Session.Event)
    (done : q.turn.receipt.update = .complete)
    (hit : es.findSome? (TurnFrame.matching id) = some q.turn.receipt) (graph : Bool) :
    let w := latched u.writer.live (xs.map latch)
    let t := (run (session p.cfg) w es).state
    let replay := play p.cfg graph q.text [q.turn]
    PairAuthority.Access p q a z.writer.auth.writer.1 z.writer.auth.observed ∧
    t = latched replay.state (xs.map latch ++ es.filterMap input) ∧
    replay.journal = [10,20,30,20] ∧ replay.offers = [2,2] ∧
    t.goal.objective = p.cfg.objective ∧ t.goal.budget = p.cfg.budget ∧
    t.tickets.left + 2 = p.cfg.limit ∧ t.tickets.used = id :: z.writer.live.tickets.used ∧
    tools w = [.read,.update] ∧ spent w = spent z.writer.live ∧
    t.bill = Accounting.record z.writer.live.bill q.turn.receipt.call ∧
    (∀ k, Session.step p.cfg t (.send k) = none) ∧
    (∀ k r, Session.step p.cfg t (.post k r) = none) ∧
    ∀ more, es.filterMap input = more.map latch →
      let draft := routeDraft t (text (xs ++ more))
      draft.editor ++ draft.ordinary = text (xs ++ more) := by
  intro w t replay
  obtain ⟨access,live,key,_,_,h⟩ := issued p q a screen here go xs
  rw [key] at hit
  obtain ⟨frozen,endpoint,log,_,offers,scope,bill,goal,budget,left,draft⟩ :=
    TurnFrame.confirmed (initial_history p q a screen here) h hit (terminal p h done) graph
  rw [live,key]
  exact ⟨access,endpoint,log,offers,goal,budget,left,
    (congrArg (·.used) (frozen.tickets.trans h.unchanged.2.2.1)).trans h.freshKey.2,scope,h.before.1,bill,
    (frozen.stopped 0).send,frozen.noPost,fun more eq => (draft more eq).1⟩

end Coder.System.TurnEdge
