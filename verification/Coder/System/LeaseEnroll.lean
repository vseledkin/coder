import Coder.System.ConsentTrail

/-! A fresh writer before terminal admission. The saved lock image is not
    the writer ledger. Only an authenticated choice can make project data
    visible; a plain payload needs no such choice. No shell transition. -/
namespace Coder.System.Authority.LeaseEnroll
open Ownership

@[coder_level 1] def blank (cfg : Session.Config) : GoalResume.Saved :=
  {state := Session.initial cfg}

@[coder_level 2] theorem blank_iff (cfg : Session.Config) :
    GoalResume.Consistent cfg (blank cfg) ↔ Session.Admissible cfg := by
  constructor
  · intro h
    exact h.2.1.2.2 rfl
  · intro h
    exact ⟨rfl,⟨rfl,rfl,fun _ => h⟩,Session.balanced cfg (.start ⟨rfl,h⟩),rfl⟩

-- All owner fields are parameters. The first successful acquisition from
-- this initializer issues epoch one, not an arbitrary historical lease.
variable (c : Context) (seed : GoalResume.Saved) (r : Connection.Route)

@[coder_level 1] def fresh : Connection.State := ⟨r,[],0,0,none⟩

@[coder_level 2] def boot : Joint :=
  ⟨⟨⟨{disk := seed},none⟩,fun _ => none,fresh r,⟨fun _ => none,false⟩⟩,
    initial (selection c)⟩

@[coder_level 3] theorem init_iff :
    (system c seed).init (boot c seed r) ↔ GoalResume.Consistent c.config seed :=
  ⟨fun h => h.2.1.2,fun h => ⟨rfl,⟨rfl,h⟩,rfl⟩⟩

@[coder_level 2] theorem cold :
    let s := boot c seed r
    s.env.lock.core.held = none ∧ s.env.lock.evidence = none ∧ held c s.env = false ∧
    s.env.trust c.projectKey = none ∧ s.env.route.items = [] ∧ s.env.shell.active = false ∧
    authority s.writer.selection = none ∧ s.writer.outstanding = none :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

@[coder_level 2] theorem first_iff (i : Nat) (obs : LockIdentity.Sample) :
    (LockIdentity.apply c.owner.descriptor c.config (boot c seed r).env.lock
      (.reclaim i obs)).1 = .lease (.acquired c.owner.lease) ↔
    obs = .path c.owner.descriptor ∧ c.owner.lease = ⟨i,1⟩ := by
  rw [LockIdentity.acquired_iff]
  exact ⟨fun h => h.2,fun h => ⟨rfl,h⟩⟩

-- Target normal forms. Their validity as successors is proved below, not
-- assumed from the appearance of a lease in a record.
@[coder_level 2] def owned : LockIdentity.State :=
  ⟨⟨seed,1,some ⟨c.owner.lease,seed⟩⟩,some (c.owner.lease,c.owner.descriptor)⟩

@[coder_level 2] theorem acquire (key : c.owner.lease.epoch = 1) :
    LockIdentity.apply c.owner.descriptor c.config (boot c seed r).env.lock
      (.reclaim c.owner.lease.process (.path c.owner.descriptor)) =
      (.lease (.acquired c.owner.lease), owned c seed) := by
  have eq : Lease.Key.mk c.owner.lease.process 1 = c.owner.lease := by
    rw [← key]
  rw [LockIdentity.stable _ _ _ rfl]
  change (LockIdentity.Result.lease (.acquired ⟨c.owner.lease.process,1⟩),
    LockIdentity.State.mk ⟨seed,1,some ⟨⟨c.owner.lease.process,1⟩,seed⟩⟩
      (some (⟨c.owner.lease.process,1⟩,c.owner.descriptor))) = _
  rw [eq]; rfl

@[coder_level 1] def basePolicy : Policy :=
  if c.projectPayload then none else some (r.identity,false)

@[coder_level 2] def locked : Joint :=
  ⟨{(boot c seed r).env with lock := owned c seed},
    initial ⟨c.owner,0,1,basePolicy c r⟩⟩

@[coder_level 2] def take : Event :=
  .lock (.reclaim c.owner.lease.process (.path c.owner.descriptor))
    (.lease (.acquired c.owner.lease)) (some (basePolicy c r))

@[coder_level 2] theorem held_locked : held c (locked c seed r).env = true := by
  simp only [held,locked,owned,beq_self_eq_true]

@[coder_level 3] theorem lock_step (key : c.owner.lease.epoch = 1) :
    Step c (boot c seed r) (take c r) (locked c seed r) := by
  have pol : policy c (locked c seed r).env = basePolicy c r := by
    rw [policy,held_locked]
    cases b : c.projectPayload <;> simp [visible,b,basePolicy,locked,boot,fresh,Trust.visible,
      Trust.decode,Trust.encode]
  simp only [take,Step,lockAction,acquire c seed r key]
  refine ⟨trivial,?_⟩
  change (some (policy c (locked c seed r).env),
    refresh c (boot c seed r) (locked c seed r).env) = _
  unfold refresh
  rw [pol]; rfl

@[coder_level 1] def epoch : Nat := if c.projectPayload then 2 else 1

@[coder_level 1] def selected : Selection := ⟨c.owner,0,epoch c,some (r.identity,false)⟩

@[coder_level 1] def grant : Grant := ⟨c.owner,epoch c,r.identity,false⟩

@[coder_level 2] def ready : Joint :=
  ⟨{(locked c seed r).env with
      trust := if c.projectPayload then Trust.record (fun _ => none) c.projectKey true
               else fun _ => none},
    initial (selected c r)⟩

@[coder_level 2] def trust : Event :=
  .choose .terminal (.trust true) (some (some (r.identity,false)))

@[coder_level 3] theorem trust_step (need : c.projectPayload = true) :
    Step c (locked c seed r) (trust r) (ready c seed r) := by
  have pol : policy c (decideAt c (locked c seed r).env (.trust true)) =
      some (r.identity,false) := by
    unfold policy
    rw [show held c (decideAt c (locked c seed r).env (.trust true)) = true from
      held_locked c seed r]
    simp [visible,decideAt,Trust.visible,Trust.remembered,locked,boot,fresh]
  simp only [trust,Step,held_locked,beq_self_eq_true,Bool.and_self,sample,ite_true,refresh,pol]
  simp only [ready,need,selected,epoch,ite_true]
  rfl

@[coder_level 2] theorem plain (plainOnly : c.projectPayload = false) :
    locked c seed r = ready c seed r := by
  simp only [ready,selected,epoch,locked,basePolicy,plainOnly,Bool.false_eq_true,ite_false]
  rfl

@[coder_level 2] def events : List Event :=
  take c r :: (if c.projectPayload then [trust r] else [])

@[coder_level 3] theorem prepend (key : c.owner.lease.epoch = 1) {xs : List Event} {t : Joint}
    (tail : Trace c seed (ready c seed r) xs t) :
    Trace c seed (boot c seed r) (events c r ++ xs) t := by
  unfold events
  cases h : c.projectPayload with
  | false =>
    rw [← plain c seed r h] at tail
    exact .cons (lock_step c seed r key) tail
  | true => exact .cons (lock_step c seed r key) (.cons (trust_step c seed r h) tail)

@[coder_level 3] theorem history (key : c.owner.lease.epoch = 1) :
    Trace c seed (boot c seed r) (events c r) (ready c seed r) := by
  simpa using prepend c seed r key (t := ready c seed r) (xs := []) .nil

@[coder_level 3] theorem reachable (ok : GoalResume.Consistent c.config seed)
    (key : c.owner.lease.epoch = 1) : Reachable (system c seed) (ready c seed r) :=
  (history c seed r key).reachable (.start ((init_iff c seed r).mpr ok))

-- Exact normal forms for composing the suffix. These equations describe
-- the target; enroll below establishes it is a reachable, valid target.
@[coder_level 2] theorem lock_eq :
    let s := ready c seed r
    s.env.lock = owned c seed ∧ s.env.lock.core.disk = seed ∧
    s.env.lock.core.held = some ⟨c.owner.lease,seed⟩ ∧
    s.env.lock.core.held.map Lease.Writer.key = some c.owner.lease ∧
    s.env.lock.evidence = some (c.owner.lease,c.owner.descriptor) ∧ held c s.env = true :=
  ⟨rfl,rfl,rfl,rfl,rfl,held_locked c seed r⟩

@[coder_level 2] theorem writer_eq :
    let w := (ready c seed r).writer
    w = initial (selected c r) ∧
    w.selection = ⟨c.owner,0,epoch c,some (r.identity,false)⟩ ∧
    w.goal = AccountedGoal.start c.owner.root.record ∧
    Lifecycle.key w.goal.localState = ⟨c.owner.root.record,0,0,0⟩ ∧
    w.goal.localState.pending = false ∧ w.journal = [] ∧ w.outstanding = none ∧
    authority w.selection = some (grant c r) ∧ ∀ x, launch w x = none :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩

@[coder_level 2] theorem environment_eq :
    let e := (ready c seed r).env
    e.route = ⟨r,[],0,0,none⟩ ∧ e.shell = ⟨fun _ => none,false⟩ ∧
    e.trust c.projectKey = (if c.projectPayload then some "trusted" else none) ∧
    (∀ k, k ≠ c.projectKey → e.trust k = none) ∧ visible c e = true ∧
    policy c e = some (r.identity,false) := by
  intro e
  have live : held c e = true := held_locked c seed r
  have entry : e.trust c.projectKey = (if c.projectPayload then some "trusted" else none) := by
    cases h : c.projectPayload <;> simp [e,ready,h,Trust.record,Trust.encode]
  have vis : visible c e = true := by
    cases h : c.projectPayload <;> simp [visible,h,Trust.visible,entry,Trust.decode,Trust.encode]
  refine ⟨rfl,rfl,entry,?_,vis,?_⟩
  · intro k diff
    cases h : c.projectPayload <;> simp [e,ready,h,Trust.record,diff]
  · rw [policy,live,vis]; rfl

@[coder_level 3] theorem enroll (ok : GoalResume.Consistent c.config seed)
    (key : c.owner.lease.epoch = 1) :
    let t := ready c seed r
    (system c seed).init (boot c seed r) ∧ Trace c seed (boot c seed r) (events c r) t ∧
    Reachable (system c seed) t ∧ Valid c t ∧ held c t.env = true ∧
    t.env.route.route = r ∧ t.env.shell.active = false ∧
    t.writer = initial (selected c r) ∧ t.writer.outstanding = none ∧
    authority t.writer.selection = some (grant c r) ∧ Authority.Current c t (grant c r) := by
  intro t
  have reach := reachable c seed r ok key
  have valid : Valid c t := (Authority.safe c seed).reachable reach
  exact ⟨(init_iff c seed r).mpr ok,history c seed r key,reach,valid,held_locked c seed r,
    rfl,rfl,rfl,rfl,rfl,(current_iff valid).mp rfl⟩

-- Inspection, including the exact grant, can be the first action of the
-- next trace. No enabled-shell grant passes that same inspection.
@[coder_level 3] theorem inspect_iff (g : Grant) :
    Step c (ready c seed r) (.inspect g true) (ready c seed r) ↔ g = grant c r := by
  change (true = (some (grant c r) == some g) ∧ ready c seed r = ready c seed r) ↔ _
  constructor
  · exact fun h => (Option.some.inj (beq_iff_eq.mp h.1.symm)).symm
  · rintro rfl; exact ⟨(beq_iff_eq.mpr rfl).symm,rfl⟩

@[coder_level 3] theorem no_shell (g : Grant) (on : g.tools = true) :
    Step c (ready c seed r) (.inspect g false) (ready c seed r) ∧
    ¬ Authority.Current c (ready c seed r) g := by
  have different : grant c r ≠ g := fun h => by rw [← h] at on; contradiction
  exact ⟨⟨by change false = (some (grant c r) == some g); simp [different],rfl⟩,
    fun h => Bool.false_ne_true (h.2.2.2.2.2.symm.trans on)⟩

-- A trust decision before acquisition, even from the terminal, is ignored.
@[coder_level 3] theorem early (o : Origin) (b : Bool) :
    Step c (boot c seed r) (.choose o (.trust b) none) (boot c seed r) := by
  have h : held c (boot c seed r).env = false := rfl
  simp [Step,h,sample]

@[coder_level 3] theorem ignored (o : Origin) (notTerminal : o ≠ .terminal) (b : Bool) :
    Step c (locked c seed r) (.choose o (.trust b) none) (locked c seed r) := by
  simp [Step,sample,notTerminal]

@[coder_level 2] def declined : Joint :=
  ⟨decideAt c (locked c seed r).env (.trust false),initial ⟨c.owner,0,2,none⟩⟩

@[coder_level 3] theorem decline_step (need : c.projectPayload = true) :
    Step c (locked c seed r) (.choose .terminal (.trust false) (some none))
      (declined c seed r) := by
  have pol : policy c (decideAt c (locked c seed r).env (.trust false)) = none := by
    simp [policy,visible,need,decideAt,Trust.visible,Trust.remembered]
  simp only [Step,held_locked,beq_self_eq_true,Bool.and_self,sample,ite_true,refresh,pol]
  rfl

@[coder_level 3] theorem untrusted (need : c.projectPayload = true) :
    let s := locked c seed r
    held c s.env = true ∧ visible c s.env = false ∧ s.env.trust c.projectKey = none ∧
    authority s.writer.selection = none ∧ ∀ g, ¬ Authority.Current c s g := by
  intro s
  refine ⟨held_locked c seed r,?_,rfl,?_,?_⟩
  · simp [visible,need,s,locked,boot,Trust.visible,Trust.decode,Trust.encode]
  · simp [s,locked,basePolicy,need,initial,authority]
  · exact fun g h => by cases h.2.2.2.1 need

@[coder_level 3] theorem refused (ok : GoalResume.Consistent c.config seed)
    (key : c.owner.lease.epoch = 1) (need : c.projectPayload = true)
    (o : Origin) (notTerminal : o ≠ .terminal) :
    let s := declined c seed r
    Trace c seed (boot c seed r) [take c r,.choose o (.trust true) none,
      .choose .terminal (.trust false) (some none)] s ∧ Reachable (system c seed) s ∧
    s.env.lock = (ready c seed r).env.lock ∧ held c s.env = true ∧
    s.env.trust c.projectKey = some "untrusted" ∧ visible c s.env = false ∧
    s.writer.selection.epoch = (ready c seed r).writer.selection.epoch ∧
    authority s.writer.selection = none ∧ ∀ g, ¬ Authority.Current c s g := by
  intro s
  have path : Trace c seed (boot c seed r) [take c r,.choose o (.trust true) none,
      .choose .terminal (.trust false) (some none)] s :=
    .cons (lock_step c seed r key) (.cons (ignored c seed r o notTerminal true)
      (.cons (decline_step c seed r need) .nil))
  have reach := path.reachable (.start ((init_iff c seed r).mpr ok))
  have valid : Valid c s := (Authority.safe c seed).reachable reach
  refine ⟨path,reach,rfl,held_locked c seed r,?_,?_,?_,rfl,?_⟩
  · simp [s,declined,decideAt,Trust.record,Trust.encode]
  · simp [visible,need,s,declined,decideAt,Trust.visible,Trust.remembered]
  · simp [s,declined,ready,initial,selected,epoch,need]
  · exact fun g h => by cases (current_iff valid).mpr h

-- Exhaust the one-choice cut, not arbitrary longer histories. A refusal
-- rotates to no policy; an unauthenticated approval does not even rotate.
@[coder_level 3] theorem trust_iff (need : c.projectPayload = true)
    {o : Origin} {b : Bool} {rot : Option Policy} {t : Joint}
    (hit : Step c (locked c seed r) (.choose o (.trust b) rot) t) :
    authority t.writer.selection = some (grant c r) ↔ o = .terminal ∧ b = true := by
  by_cases src : o = .terminal
  · subst o
    cases b with
    | false =>
      have other := decline_step c seed r need
      simp only [Step] at hit other
      have eq := (Prod.mk.inj (hit.symm.trans other)).2
      subst t
      exact iff_of_false (by intro h; cases h) (fun h => Bool.false_ne_true h.2)
    | true =>
      have other := trust_step c seed r need
      simp only [Step,trust] at hit other
      have eq := (Prod.mk.inj (hit.symm.trans other)).2
      subst t
      exact iff_of_true rfl ⟨rfl,rfl⟩
  · have other := ignored c seed r o src b
    simp only [Step] at hit other
    have eq := (Prod.mk.inj (hit.symm.trans other)).2
    rw [eq,(untrusted c seed r need).2.2.2.1]
    exact iff_of_false (by simp) (fun h => src h.1)

@[coder_level 3] theorem replaced (path : LockIdentity.Identity)
    (diff : path.dev ≠ c.owner.descriptor.dev ∨ path.ino ≠ c.owner.descriptor.ino) :
    Trace c seed (boot c seed r)
      [.lock (.reclaim c.owner.lease.process (.path path)) .replaced none,
       .choose .terminal (.trust true) none,.inspect (grant c r) false] (boot c seed r) := by
  have refusedLock : Step c (boot c seed r)
      (.lock (.reclaim c.owner.lease.process (.path path)) .replaced none) (boot c seed r) := by
    simp [Step,lockAction,LockIdentity.replaced c.owner.descriptor c.config
      (boot c seed r).env.lock rfl c.owner.lease.process path diff,rotates,sample]
  exact .cons refusedLock (.cons (early c seed r .terminal true) (.cons ⟨rfl,rfl⟩ .nil))

-- A non-vacuous family: the lock seed has no earlier bill or pending
-- answer. The writer also starts empty, by its own initializer.
@[coder_level 3] theorem fresh_enroll (budget : Session.Admissible c.config)
    (key : c.owner.lease.epoch = 1) :
    let disk := blank c.config
    let t := ready c disk r
    Reachable (system c disk) t ∧ Authority.Current c t (grant c r) ∧
    t.env.lock.core.disk.state.pending = false ∧ t.env.lock.core.disk.state.bill.calls = 0 ∧
    t.writer.goal.meter.bill.calls = 0 ∧ t.writer.outstanding = none := by
  have reach := reachable c (blank c.config) r ((blank_iff c.config).mpr budget) key
  have valid := (Authority.safe c _).reachable reach
  exact ⟨reach,(current_iff valid).mp rfl,rfl,rfl,rfl,rfl⟩

end Coder.System.Authority.LeaseEnroll
