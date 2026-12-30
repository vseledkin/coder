import Coder.System.Bridge
import Coder.System.PendingInputs

/-! Cancellation of one explicit resume. A Bash reply is already reserved at
cancel, or no reply was received. No retry, crash or external cost inference.
Unlike Bridge's singleton goal update, Bash does not request goal completion. -/
namespace Coder.System.WriterStop
open Session PendingInputs
open Bridge (Profile seed)
variable (p : Profile)

@[coder_level 1] def busy (i : Nat) : Refresh.Event := .reclaim i .missing (.lease .busy)

-- The sample is a don't-care; lock contention precedes the path check.
@[coder_level 3] theorem contend {s : Refresh.State} {k : Lease.Key} (owns : Bridge.Owns p s k)
    (xs : List Nat) (u : Refresh.State) :
    Refresh.Trace p.fd p.cfg (seed p) s (xs.map busy) u ↔ u = s := by
  have held : s.lock.core.held.isSome := by
    have h := owns.2.2.1
    cases g : s.lock.core.held <;> simp [g] at h ⊢
  induction xs with
  | nil =>
    constructor
    · intro h; cases h; rfl
    · intro h; cases h; exact .nil
  | cons i xs ih =>
    constructor
    · intro h
      cases h with
      | cons hit rest =>
        change Refresh.Step p.fd p.cfg s (.reclaim i .missing (.lease .busy)) _ at hit
        cases hit
        exact ih.mp rest
    · intro h
      exact .cons (Refresh.Step.miss (by simp [LockIdentity.apply,held])) (ih.mpr h)

@[coder_level 3] theorem checked {s t xs k id} (run : Bridge.Trace p (Bridge.initial p) xs s)
    (hit : Bridge.Step p s (.send k id) t) :
    Bridge.Owns p t.desk k ∧ t.desk.lock.core.disk = seed p ∧
    (∃ x o, Refresh.Event.refresh k x o ∈ xs.filterMap (Bridge.deskEvent p) ∧
      (o = .current ∨ o = .reloaded) ∧ x.sameId ∧ x.sameCwd) ∧
    ∃ l, ticket p.cfg (initial p.cfg) = some l ∧
      id = fresh p.cfg (initial p.cfg) ∧
      Footprint.state t.front.1 = dispatched (initial p.cfg) l := by
  have reach := run.reachable (.start rfl)
  have valid := (Bridge.safe p).reachable reach
  have auth := ((Bridge.safe p).dispatch reach hit).2.1
  have right : Refresh.Trace p.fd p.cfg (seed p) (Refresh.initial (seed p))
      (xs.filterMap (Bridge.deskEvent p)) s.desk := Bridge.projectTrace p (Bridge.desk p) run
  have start := (Refresh.safe p.fd p.cfg (seed p)).initial _ ⟨rfl, Bridge.seeded p⟩
  obtain ⟨pre,post,x,o,seq,allowed,sid,cwd,_⟩ :=
    (Refresh.origin start right auth.1).resolve_left (by simp [Refresh.initial])
  cases hit with
  | @send d k f t id book ready send =>
    have eq : f = initial p.cfg := congrArg (fun n : Lineage.Node => Footprint.state n.1) valid.2.2.2
    subst f
    obtain ⟨rfl,l,grant,rfl⟩ := sent p.cfg send
    exact ⟨auth,valid.2.2.1,⟨x,o,by rw [seq]; simp,allowed,sid,cwd⟩,l,grant,rfl,rfl⟩

-- A normalized pause describes the *durable* outcome, not a goal tool.
-- It cannot undo a budget or unknown-usage stop.
@[coder_level 1] theorem park (g : Goal.State) (a : Option Nat) :
    Goal.reopen (Goal.settle g a .progress) = Goal.settle g a .pause := by
  by_cases active : g.status = .active
  · simp only [Goal.settle, active, ne_eq, not_true_eq_false, ite_false]
    split
    · rfl
    · split <;> rfl
  · simp [Goal.settle,active,Goal.reopen]

@[coder_level 1] def summary (r : Receipt) : GoalResume.Restart :=
  ⟨p.graph,p.model,p.cfg.run,p.cfg.cap,{r with update := .pause}⟩

@[coder_level 3] theorem posted_eq {l} (grant : ticket p.cfg (initial p.cfg) = some l)
    (r : Receipt) (bash : r.update = .progress) :
    let u := posted p.cfg (Bridge.flight p l true) r
    GoalResume.restart p.cfg (seed p) (summary p r) =
      Bridge.durable p {u with goal := Goal.reopen u.goal} := by
  let b : Reservation.Binding := ⟨fresh p.cfg (initial p.cfg),{r with update := .pause},0,⟨0,{},0⟩⟩
  have h := Bridge.collapse p grant true b
  change GoalResume.restart p.cfg (seed p) (summary p r) = _ at h
  rw [h]
  simp only [posted,b,bash,park]
  rfl

-- Select the summary from the already received reply, never the reverse.
@[coder_level 1] def finish (k : Lease.Key) : Option Receipt → Refresh.Event
  | none => .release k
  | some r => .commit k (summary p r)

@[coder_level 3] def Retired (s : Refresh.State) (k : Lease.Key) : Prop :=
  s.gate = .free ∧ s.lock.core.held = none ∧
  ∀ xs : List Lease.Action, ∀ e,
    let t := xs.foldl (Lease.next p.cfg) s.lock.core
    Lease.apply p.cfg t (.commit k e) = (.stale,t)

@[coder_level 3] theorem retire {s : Refresh.State} {k}
    (ready : Bridge.Owns p s k) (ok : Refresh.Valid p.fd p.cfg s) (r : Option Receipt) :
    (∃ t, Refresh.Step p.fd p.cfg s (finish p k r) t) ∧
    ∀ t, Refresh.Step p.fd p.cfg s (finish p k r) t →
      Retired p t k ∧ Refresh.Valid p.fd p.cfg t ∧
      t.lock.core.disk = (match r with
      | none => s.lock.core.disk
      | some x => GoalResume.restart p.cfg s.lock.core.disk (summary p x)) := by
  have key := ready.2.2.1
  cases h : s.lock.core.held with
  | none => simp [h] at key
  | some w =>
    simp [h] at key
    constructor
    · subst k
      cases r with
      | none => exact ⟨_,.release w h⟩
      | some x => exact ⟨_,.commit w _ h ready.1⟩
    intro t hit
    have v : Refresh.Valid p.fd p.cfg t :=
      ((Refresh.safe p.fd p.cfg (seed p)).transition _ _ _ ok hit).2
    have closed : t.gate = .free ∧ t.lock.core.held = none ∧ t.lock.core.epoch = s.lock.core.epoch := by
      cases r <;> simp only [finish] at hit <;> cases hit <;> exact ⟨rfl,rfl,rfl⟩
    have past : k.epoch ≤ t.lock.core.epoch := by rw [closed.2.2,ready.2.2.2.1]; exact Nat.le_refl _
    refine ⟨⟨closed.1,closed.2.1,Lease.no_late p.cfg v.1.1 closed.2.1 k past⟩,v,?_⟩
    cases r with
    | none => simp only [finish] at hit; cases hit; rfl
    | some x =>
      obtain ⟨_,_,cache,paid,_⟩ := Refresh.latest p.fd p.cfg ok (e := summary p x) (k := k) hit
      rw [cache] at paid
      exact paid

@[coder_level 1] def recorded : Option Receipt → Accounting.Ledger
  | none => {}
  | some r => Accounting.record {} r.call

@[coder_level 3] theorem stop {s t xs k id} (run : Bridge.Trace p (Bridge.initial p) xs s)
    (hit : Bridge.Step p s (.send k id) t) (peers : List Nat)
    (r : Option Receipt) (shell : ∀ x ∈ r, x.update = .progress) :
    let wait := latched (Footprint.state t.front.1) [.cancel]
    let aux := match r with
      | none => (exitRun wait []).state
      | some x => posted p.cfg wait x
    (∃ u z, Refresh.Trace p.fd p.cfg (seed p) t.desk (peers.map busy) u ∧
      Refresh.Step p.fd p.cfg u (finish p k r) z) ∧
    ∀ u z, Refresh.Trace p.fd p.cfg (seed p) t.desk (peers.map busy) u →
      Refresh.Step p.fd p.cfg u (finish p k r) z →
      let disk := z.lock.core.disk
      u = t.desk ∧ Retired p z k ∧ GoalResume.Consistent p.cfg disk ∧
      disk.state.goal = {Goal.reopen aux.goal with turn := r.isSome.toNat} ∧ disk.state.bill = aux.bill ∧
      disk.state.bill = recorded r ∧ disk.state.goal.used = (r.bind Receipt.amount).getD 0 ∧
      disk.state.goal.status ≠ .active ∧
      (∀ i x, step p.cfg aux (.post i x) = none) ∧ (∀ i, step p.cfg aux (.send i) = none) ∧
      Runs p.cfg (initial p.cfg) ([.send id,.cancel] ++ r.toList.map (.post id))
        (if r.isSome then aux else wait) := by
  intro wait aux
  obtain ⟨owns,disk,_,l,grant,rfl,live⟩ := checked p run hit
  have v := ((Bridge.safe p).reachable (.next (run.reachable (.start rfl)) hit)).2.1
  obtain ⟨⟨endState,ok⟩,all⟩ := retire p owns v r
  refine ⟨⟨_,endState,(contend p owns peers _).mpr rfl,ok⟩,?_⟩
  intro u z race last
  have same := (contend p owns peers _).mp race
  subst u
  obtain ⟨old,valid,eq⟩ := all z last
  rw [disk] at eq
  have reach : Reachable (machine p.cfg) (initial p.cfg) := .start ⟨rfl,p.admissible⟩
  have send : step p.cfg (initial p.cfg) (.send (fresh p.cfg (initial p.cfg))) =
      some (dispatched (initial p.cfg) l) := by simp [step,grant]
  have w : wait = Bridge.flight p l true := by unfold wait; rw [live]; rfl
  refine ⟨rfl,old,valid.1.1.1,?_⟩
  dsimp only [aux]
  rw [w,eq]
  cases r with
  | none =>
    obtain ⟨trace,_,_,_,_,_,_,_,_,post,deny⟩ := interrupted p.cfg reach send [.cancel] (by simp) [] rfl
    exact ⟨rfl,rfl,rfl,rfl,by change Goal.Status.paused ≠ .active; decide,post,deny,trace⟩
  | some x =>
    have out := (settlement p.cfg reach send [.cancel] x).2
    dsimp only
    rw [posted_eq p grant x (shell x rfl)]
    have units := out.units
    change (posted p.cfg (Bridge.flight p l true) x).goal.used = 0 + x.amount.getD 0 at units
    rw [Nat.zero_add] at units
    have keep (g : Goal.State) : (Goal.reopen g).used = g.used := by unfold Goal.reopen; split <;> rfl
    have turn (g : Goal.State) : (Goal.reopen g).turn = g.turn := by unfold Goal.reopen; split <;> rfl
    have sameTurn : (Goal.reopen (posted p.cfg (Bridge.flight p l true) x).goal).turn = 1 := by
      rw [turn]; simp [posted,Goal.settle,Bridge.flight,dispatched,initial]
    exact ⟨by simp only [Option.isSome_some,Bool.toNat_true,← sameTurn]; rfl,rfl,rfl,
      (keep _).trans units,
      Goal.no_unattended_restart _,out.duplicate,(out.denied (by simp)).2.2.1,out.run⟩

end Coder.System.WriterStop
