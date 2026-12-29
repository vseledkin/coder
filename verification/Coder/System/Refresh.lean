import Coder.System.LockIdentity

/-! Idle terminal refresh on one settled ledger. A successful identity
sample reserves the writer; it does not yet authorize a restart. -/
namespace Coder.System.Refresh
open GoalResume

-- Branch summaries in Rust evaluation order. None denotes a failed read.
@[coder_level 1] structure Checks where
  sessionAndDirs : Bool := true
  config : Bool := true
  before : Bool := true
  revision : Option Bool := some true
  prompt : Option Bool := some true
  temporaryModel : Bool := false
  window : Bool := true
  settings : Bool := true
  titleRead : Bool := true
  record : Bool := true
  sameId : Bool := true
  sameCwd : Bool := true
  routePermits : Bool := true
  meter : Bool := true
  openAndBash : Bool := true
  sameProvider : Bool := true
  options : Bool := true

@[coder_level 0] inductive Outcome where
  | current | reloaded | invalidConfig | incompatible | failed
  deriving DecidableEq

@[coder_level 1] def reload (x : Checks) : Outcome :=
  if !x.record then .failed
  else if !(x.sameId && x.sameCwd && x.routePermits) then .incompatible
  else if !x.meter then .invalidConfig
  else if !x.openAndBash then .failed
  else if x.temporaryModel && !x.sameProvider then .incompatible
  else if !x.options then .failed
  else .reloaded

@[coder_level 1] def check (force : Bool) (x : Checks) : Outcome :=
  if !x.sessionAndDirs then .failed
  else if !x.config then .invalidConfig
  else if force || !x.before then reload x
  else match x.revision with
    | none => .failed
    | some false => reload x
    | some true => match x.prompt with
      | none => .failed
      | some false => reload x
      | some true =>
        if (x.temporaryModel || x.window) && x.settings then
          if !x.titleRead then .failed
          else if x.sameId && x.sameCwd then .current else .incompatible
        else reload x

@[coder_level 1] theorem compatible (x : Checks) : reload x = .reloaded ↔
    x.record ∧ x.sameId ∧ x.sameCwd ∧ x.routePermits ∧ x.meter ∧ x.openAndBash ∧
    (x.temporaryModel = false ∨ x.sameProvider) ∧ x.options := by
  simp [reload]; grind

@[coder_level 1] theorem forced (x : Checks) : check true x ≠ .current := by
  simp [check,reload]; grind

@[coder_level 1] theorem current_iff (force : Bool) (x : Checks) : check force x = .current ↔
    x.sessionAndDirs ∧ x.config ∧ force = false ∧ x.before ∧ x.revision = some true ∧
    x.prompt = some true ∧ (x.temporaryModel ∨ x.window) ∧ x.settings ∧ x.titleRead ∧
    x.sameId ∧ x.sameCwd := by
  have never : reload x ≠ .current := by simp [reload]; grind
  simp [check]
  repeat' split
  all_goals grind

@[coder_level 1] theorem changed (force : Bool) (x : Checks) (ok : x.sessionAndDirs ∧ x.config)
    (different : x.revision = some false) : check force x = reload x := by
  simp [check,ok.1,ok.2,different]

@[coder_level 1] structure Cache where
  saved : Saved
  force : Bool := false

@[coder_level 1] inductive Gate where
  | free | checking (key : Lease.Key) | ready (key : Lease.Key) | blocked (key : Lease.Key)
  deriving DecidableEq

@[coder_level 0] def Gate.owner : Gate → Option Lease.Key
  | .free => none
  | .checking k | .ready k | .blocked k => some k

@[coder_level 1] structure State where
  lock : LockIdentity.State
  localView : Nat → Cache
  gate : Gate := .free

@[coder_level 1] inductive Event where
  | reclaim (i : Nat) (obs : LockIdentity.Sample) (v : LockIdentity.Result)
  | refresh (key : Lease.Key) (x : Checks) (out : Outcome)
  | release (key : Lease.Key)
  | denied (key : Lease.Key) (e : Restart)
  | commit (key : Lease.Key) (e : Restart)

@[coder_level 0] def Event.project : Event → Option LockIdentity.Event
  | .reclaim i obs v => some (.reclaim i obs,v)
  | .release k => some (.idle k,.lease .abandoned)
  | .commit k e => some (.commit k e,.lease .committed)
  | .refresh .. | .denied .. => none

@[coder_level 1] def State.put (s : State) (k : Lease.Key) (cache : Cache) (g : Gate) : State :=
  {s with gate := g, localView := fun i => if i = k.process then cache else s.localView i}

@[coder_level 1] def updated (s : State) (k : Lease.Key) : Outcome → State
  | .current => {s with gate := .ready k}
  | .reloaded => s.put k ⟨s.lock.core.disk,false⟩ (.ready k)
  | _ => s.put k {s.localView k.process with force := true} (.blocked k)

-- Current trusts metadata and the last loaded prompt/settings; Rust does
-- not recompute ledger equality here. This is a rely, not a runtime guard.
def Coherent (s : State) (k : Lease.Key) (o : Outcome) : Prop :=
  o = .current → (s.localView k.process).saved = s.lock.core.disk

@[coder_level 1] def claimed (fd : LockIdentity.Identity) (s : State) (k : Lease.Key) : State :=
  {s with gate := .checking k, lock :=
    ⟨{s.lock.core with epoch := k.epoch,held := some ⟨k,s.lock.core.disk⟩},some (k,fd)⟩}

variable (fd : LockIdentity.Identity) (c : Session.Config) (seed : Saved)

@[coder_level 1] def close (s : State) (d : Saved) : State :=
  {s with gate := .free,lock := ⟨{s.lock.core with disk := d,held := none},none⟩}

def savedAfter (s : State) (w : Lease.Writer) (e : Restart) : State :=
  let d := restart c w.snapshot e
  (close s d).put w.key ⟨d,false⟩ .free

inductive Step : State → Event → State → Prop where
  | take {s : State} (i : Nat) (idle : s.lock.core.held = none) :
      Step s (.reclaim i (.path fd) (.lease (.acquired ⟨i,s.lock.core.epoch + 1⟩)))
        (claimed fd s ⟨i,s.lock.core.epoch + 1⟩)
  | miss {s : State} {i obs v} (hit : LockIdentity.apply fd c s.lock (.reclaim i obs) = (v,s.lock)) :
      Step s (.reclaim i obs v) s
  | refresh {s : State} {k} (x : Checks) (waiting : s.gate = .checking k)
      (coherent : Coherent s k (check (s.localView k.process).force x)) :
      Step s (.refresh k x (check (s.localView k.process).force x))
        (updated s k (check (s.localView k.process).force x))
  | release {s : State} (w : Lease.Writer) (held : s.lock.core.held = some w) :
      Step s (.release w.key) (close s s.lock.core.disk)
  | denied {s : State} {k} (e : Restart) (off : s.gate ≠ .ready k) : Step s (.denied k e) s
  | commit {s : State} (w : Lease.Writer) (e : Restart) (held : s.lock.core.held = some w)
      (ok : s.gate = .ready w.key) : Step s (.commit w.key e) (savedAfter c s w e)

@[coder_invariant] def Valid (s : State) : Prop :=
  LockIdentity.Valid fd c s.lock ∧ s.gate.owner = s.lock.core.held.map Lease.Writer.key ∧
  ∀ k, s.gate = .ready k → s.localView k.process = ⟨s.lock.core.disk,false⟩

def Allowed (s : State) (a : Event) : Prop :=
  (∀ e, a.project = some e → LockIdentity.Allowed fd c s.lock e.1) ∧ match a with
  | .refresh k x o => s.gate = .checking k ∧ o = check (s.localView k.process).force x
  | .commit k _ => s.gate = .ready k ∧ s.lock.evidence = some (k,fd) ∧
      s.localView k.process = ⟨s.lock.core.disk,false⟩
  | .denied k _ => s.gate ≠ .ready k
  | _ => True

@[coder_level 1] def initial : State := ⟨⟨{disk := seed},none⟩,fun _ => ⟨seed,false⟩,.free⟩

def system : Machine State Event where
  init s := s = initial seed ∧ Consistent c seed
  step := Step fd c
  valid := Valid fd c
  permitted := Allowed fd c

def projection : Projection (system fd c seed) (LockIdentity.system fd c seed) where
  state := State.lock
  event := Event.project
  start := by rintro _ ⟨rfl,ok⟩; exact ⟨rfl,ok⟩
  simulate := by
    intro s a t h
    change Step fd c s a t at h
    cases h with
    | take i idle => exact LockIdentity.stable fd c s.lock idle i
    | miss hit => exact hit
    | refresh => simp [Event.project,updated,State.put]; split <;> rfl
    | denied => rfl
    | release w held =>
      simp [Event.project,LockIdentity.system,LockIdentity.apply,LockIdentity.finish,Lease.apply,held,close]
    | commit w e held _ =>
      simp [Event.project,LockIdentity.system,LockIdentity.apply,LockIdentity.finish,Lease.apply,
        held,savedAfter,close,State.put]

theorem safe : Safe (system fd c seed) := by
  constructor
  · rintro _ ⟨rfl,ok⟩; exact ⟨⟨⟨ok,by simp [initial]⟩,rfl⟩,rfl,by simp [initial]⟩
  · intro s a t vs hit
    change Valid fd c s at vs
    have sim := (projection fd c seed).simulate s a t hit
    change Step fd c s a t at hit
    change Allowed fd c s a ∧ Valid fd c t
    have child : (∀ e, a.project = some e → LockIdentity.Allowed fd c s.lock e.1) ∧
        LockIdentity.Valid fd c t.lock := by
      simp only [projection] at sim
      cases he : a.project with
      | none => simp only [he] at sim; exact ⟨by simp,by rw [sim]; exact vs.1⟩
      | some e =>
        simp only [he] at sim
        have h := (LockIdentity.safe fd c seed).transition _ _ _ vs.1 sim
        exact ⟨by rintro _ eq; cases eq; exact h.1,h.2⟩
    refine ⟨⟨child.1,?_⟩,child.2,?_⟩
    · cases hit with
      | refresh x waiting => exact ⟨waiting,rfl⟩
      | denied e off => exact off
      | commit w e held ok => exact ⟨ok,by simp [vs.1.2,held],vs.2.2 _ ok⟩
      | _ => trivial
    · cases hit with
      | take => exact ⟨rfl,by simp [claimed]⟩
      | miss | denied => exact vs.2
      | release => exact ⟨rfl,by simp [close]⟩
      | commit => exact ⟨rfl,by simp [savedAfter,State.put]⟩
      | @refresh k x waiting coh =>
        have owner : some k = s.lock.core.held.map Lease.Writer.key := by
          rw [← vs.2.1,waiting]; rfl
        cases h : check (s.localView k.process).force x with
        | current =>
          have same := coh h
          have clear : (s.localView k.process).force = false := by
            cases g : (s.localView k.process).force with
            | false => rfl
            | true => rw [g] at h; exact False.elim (forced x h)
          refine ⟨owner,?_⟩
          simp [updated,← same,← clear]
        | reloaded => exact ⟨owner,by simp [updated,State.put]⟩
        | _ => exact ⟨owner,by simp [updated,State.put]⟩

@[coder_level 1] abbrev Trace := Execution (system fd c seed) (fun e => [e])

theorem forward {s t xs} (run : Trace fd c seed s xs t) :
    LockIdentity.Trace fd c seed s.lock (xs.filterMap Event.project) t.lock := by
  induction run with
  | nil => exact .nil
  | @cons s a u xs t hit _ ih =>
    have sim := (projection fd c seed).simulate s a u hit
    simp only [projection] at sim
    cases h : a.project with
    | none => simp only [List.singleton_append,List.filterMap_cons,h] at sim ⊢; rwa [← sim]
    | some e =>
      simp only [List.singleton_append,List.filterMap_cons,h] at sim ⊢
      exact .cons sim ih

theorem prefixes {s t xs ys} (reach : Reachable (system fd c seed) s)
    (run : Trace fd c seed s (xs ++ ys) t) :
    ∃ u, Trace fd c seed s xs u ∧ Trace fd c seed u ys t ∧ Valid fd c u ∧
      Reachable (LockIdentity.system fd c seed) u.lock ∧
      ∀ a tail, ys = a :: tail → Allowed fd c u a := by
  induction xs generalizing s with
  | nil =>
    refine ⟨s,.nil,run,(safe fd c seed).reachable reach,(projection fd c seed).reachable reach,?_⟩
    intro a tail eq
    subst ys
    cases run with
    | cons hit _ => exact (safe fd c seed).dispatch reach hit
  | cons a xs ih =>
    cases run with
    | cons hit tail =>
      obtain ⟨u,head,rest⟩ := ih (.next reach hit) tail
      exact ⟨u,.cons hit head,rest⟩

theorem latest {s t k e} (v : Valid fd c s) (hit : Step fd c s (.commit k e) t) :
    s.gate = .ready k ∧ s.lock.evidence = some (k,fd) ∧
    (s.localView k.process).saved = s.lock.core.disk ∧
    t.lock.core.disk = restart c (s.localView k.process).saved e ∧ t.gate = .free := by
  cases hit with
  | commit w e held ok =>
    have cache := v.2.2 _ ok
    have last := (v.1.1.2 w held).1
    exact ⟨ok,by simp [v.1.2,held],by rw [cache],by simp [savedAfter,State.put,close,last,cache],rfl⟩

@[coder_level 2] theorem refused {s t k x o} (hit : Step fd c s (.refresh k x o) t)
    (bad : o ≠ .current ∧ o ≠ .reloaded) :
    t.lock = s.lock ∧ t.gate = .blocked k ∧
    (t.localView k.process).saved = (s.localView k.process).saved ∧
    (t.localView k.process).force = true ∧
    ∀ key e, Step fd c t (.denied key e) t ∧ ∀ u, ¬ Step fd c t (.commit key e) u := by
  have eq : t = s.put k {s.localView k.process with force := true} (.blocked k) := by
    cases hit
    unfold updated
    split <;> simp_all
  subst t
  refine ⟨rfl,rfl,by simp [State.put],by simp [State.put],?_⟩
  intro key e
  refine ⟨.denied e (by simp [State.put]),?_⟩
  intro u no
  cases no with
  | commit _ _ _ ready => cases ready

theorem admit {s : State} {k : Lease.Key} (valid : Valid fd c s) (waiting : s.gate = .checking k)
    (x : Checks) (o : Outcome) (result : check (s.localView k.process).force x = o)
    (ok : o = .current ∨ o = .reloaded) (coh : Coherent s k o) :
    let t := updated s k o
    Step fd c s (.refresh k x o) t ∧ t.lock = s.lock ∧ t.gate = .ready k ∧
    t.localView k.process = ⟨s.lock.core.disk,false⟩ ∧
    ∀ e, ∃ u, Step fd c t (.commit k e) u ∧ u.lock.core.disk = restart c s.lock.core.disk e := by
  intro t
  have hit : Step fd c s (.refresh k x o) t := by
    unfold t; subst o; exact .refresh x waiting coh
  have same : t.lock = s.lock := by rcases ok with rfl | rfl <;> rfl
  have ready : t.gate = .ready k := by rcases ok with rfl | rfl <;> rfl
  have good : Valid fd c t := ((safe fd c s.lock.core.disk).transition _ _ _ valid hit).2
  have cache := good.2.2 k ready
  refine ⟨hit,same,ready,by rw [cache,same],?_⟩
  intro e
  have owner : t.lock.core.held.map Lease.Writer.key = some k := by rw [← good.2.1,ready]; rfl
  obtain ⟨w,held,eq⟩ := Option.map_eq_some_iff.mp owner
  have post : Step fd c t (.commit k e) (savedAfter c t w e) := by
    rw [← eq]; exact .commit w e held (by rw [eq]; exact ready)
  exact ⟨_,post,by simp [savedAfter,State.put,close,(good.1.1.2 w held).1,same]⟩

-- No retry by *this* terminal can commit before it has successfully
-- reloaded. Other terminals can still acquire, refresh and change the disk.
@[coder_level 1] def Event.repairs (i : Nat) : Event → Prop
  | .refresh k _ .reloaded => k.process = i
  | _ => False

@[coder_level 1] def Event.writes (i : Nat) : Event → Prop
  | .commit k _ => k.process = i
  | _ => False

@[coder_level 2] theorem until_reloaded {s t xs i} (valid : Valid fd c s) (pending : (s.localView i).force = true)
    (run : Trace fd c seed s xs t) (unfixed : ∀ a ∈ xs, ¬ a.repairs i) :
    (t.localView i).force = true ∧ ∀ a ∈ xs, ¬ a.writes i := by
  induction run with
  | nil => exact ⟨pending,by simp⟩
  | @cons s a u xs t hit _ ih =>
    simp only [List.singleton_append,List.forall_mem_cons] at unfixed ⊢
    have good := ((safe fd c seed).transition _ _ _ valid hit).2
    have step : (u.localView i).force = true ∧ ¬ a.writes i := by
      change Step fd c s a u at hit
      cases hit with
      | commit w e held ready =>
        have diff : w.key.process ≠ i := by
          intro eq; rw [← eq,valid.2.2 _ ready] at pending; cases pending
        exact ⟨by simp [savedAfter,State.put,close,Ne.symm diff,pending],diff⟩
      | @refresh k x waiting coh =>
        have no := unfixed.1
        cases h : check (s.localView k.process).force x <;>
          simp [h,updated,State.put,Event.repairs,Event.writes] at no ⊢ <;> grind
      | _ => exact ⟨pending,by simp [Event.writes]⟩
    have rest := ih good step.1 unfixed.2
    exact ⟨rest.1,step.2,rest.2⟩

-- Refresh is never itself a restart; the explicit commit is the only
-- step that can change this settled ledger.
@[coder_level 2] theorem quiet {s t xs} (run : Trace fd c seed s xs t)
    (noCommit : ∀ a ∈ xs, ∀ i, ¬ a.writes i) : t.lock.core.disk = s.lock.core.disk := by
  induction run with
  | nil => rfl
  | @cons s a u xs t hit _ ih =>
    simp only [List.singleton_append,List.forall_mem_cons] at noCommit
    rw [ih noCommit.2]
    change Step fd c s a u at hit
    cases hit with
    | commit w => exact False.elim (noCommit.1 w.key.process rfl)
    | refresh => simp [updated,State.put]; split <;> rfl
    | _ => rfl

theorem under_lock {s t k x o} (valid : Valid fd c s) (hit : Step fd c s (.refresh k x o) t) :
    s.lock.evidence = some (k,fd) ∧ t.lock = s.lock ∧
    (o = .current → t.localView = s.localView ∧ (s.localView k.process).saved = s.lock.core.disk) ∧
    (o = .reloaded → t.localView k.process = ⟨s.lock.core.disk,false⟩) := by
  cases hit with
  | refresh x waiting coh =>
    have owner : s.lock.core.held.map Lease.Writer.key = some k := by
      rw [← valid.2.1,waiting]; rfl
    obtain ⟨w,held,eq⟩ := Option.map_eq_some_iff.mp owner
    refine ⟨by simp [valid.1.2,held,eq],?_,?_,?_⟩
    · unfold updated; split <;> rfl
    · intro h; rw [h]; exact ⟨rfl,coh h⟩
    · intro h; simp [h,updated,State.put]

-- A repair with identical sampled revision still requires the reload
-- branch on the next acquisition. No commit is implicit in this path.
theorem repair {s : State} (w : Lease.Writer) (held : s.lock.core.held = some w)
    (waiting : s.gate = .checking w.key) :
    let k := w.key
    let bad : Checks := {config := false}
    let retry := Lease.Key.mk k.process (s.lock.core.epoch + 1)
    let xs := [Event.refresh k bad .invalidConfig,.release k,
      .reclaim k.process (.path fd) (.lease (.acquired retry)),.refresh retry {} .reloaded]
    ∃ t, Trace fd c seed s xs t ∧ t.gate = .ready retry ∧
      t.lock.core.disk = s.lock.core.disk ∧ t.localView k.process = ⟨s.lock.core.disk,false⟩ := by
  intro k bad retry xs
  let u := updated s k .invalidConfig
  let v := close u s.lock.core.disk
  let r := claimed fd v retry
  have reject : Step fd c s (.refresh k bad .invalidConfig) u :=
    .refresh (k := k) bad waiting (fun h => by cases h)
  have idle : Step fd c u (.release k) v := .release w held
  have take : Step fd c v (.reclaim k.process (.path fd) (.lease (.acquired retry))) r :=
    .take _ rfl
  have must : (r.localView retry.process).force = true := by
    simp [r,claimed,v,close,u,updated,State.put,retry]
  have checkAgain : check (r.localView retry.process).force {} = .reloaded := by rw [must]; rfl
  have post : Step fd c r (.refresh retry {} .reloaded) (updated r retry .reloaded) := by
    rw [← checkAgain]
    exact .refresh {} rfl (by simp [Coherent,checkAgain])
  exact ⟨_,.cons reject (.cons idle (.cons take (.cons post .nil))),rfl,rfl,
    by simp [updated,State.put,retry,r,claimed,v,close]⟩

-- One peer advances a paused ledger. Terminal 7 still sees 27 units
-- when it reacquires; the held snapshot has 54. Compare the alternatives
-- at that very same state, not at independently chosen fixtures.
@[coder_level 4] theorem witnesses (graph : Bool) :
    let cfg := Session.fixture 100
    let disk := paused graph 100
    let id : LockIdentity.Identity := ⟨3,41⟩
    let peer : Lease.Key := ⟨9,1⟩
    let mine : Lease.Key := ⟨7,2⟩
    let pay := Restart.mk graph 1 44 none (billed .pause 1)
    let finish := Restart.mk graph 2 45 none (billed .complete 1)
    let newer := restart cfg disk pay
    let good : Checks := {revision := some false}
    let bad := {good with routePermits := false}
    let first := claimed id (initial disk) peer
    let owner := updated first peer .current
    let wait := claimed id (savedAfter cfg owner ⟨peer,disk⟩ pay) mine
    let fresh := updated wait mine .reloaded
    let done := savedAfter cfg fresh ⟨mine,newer⟩ finish
    let blocked := updated wait mine .incompatible
    (system id cfg disk).init (initial disk) ∧
    Trace id cfg disk (initial disk) [
      .reclaim 9 (.path id) (.lease (.acquired peer)),.refresh peer {} .current,
      .commit peer pay,.reclaim 7 (.path id) (.lease (.acquired mine))] wait ∧
    (wait.localView 7).saved.state.goal.used = 27 ∧ wait.lock.core.disk.state.goal.used = 54 ∧
    Step id cfg wait (.denied mine finish) wait ∧
    Trace id cfg disk wait [.refresh mine good .reloaded,.commit mine finish] done ∧
    (fresh.localView 7).saved.state.goal.used = 54 ∧ done.lock.core.disk.state.goal.used = 81 ∧
    calls done.lock.core.disk = 3 ∧ done.lock.core.disk.state.goal.status = .complete ∧
    Trace id cfg disk wait [.refresh mine bad .incompatible,.denied mine finish] blocked ∧
    blocked.lock = wait.lock ∧ (blocked.localView 7).saved = disk ∧
    ¬ Coherent wait mine (check false {}) := by
  intro cfg disk id peer mine pay finish newer good bad first owner wait fresh done blocked
  refine ⟨⟨rfl,paused_consistent graph _ (by decide)⟩,?_,?_,?_,.denied finish (by intro h; cases h),
    ?_,?_,?_,?_,?_,?_,rfl,rfl,?_⟩
  · have a : Step id cfg (initial disk) (.reclaim 9 (.path id) (.lease (.acquired peer))) first :=
      .take 9 rfl
    have b : Step id cfg first (.refresh peer {} .current) owner :=
      .refresh (k := peer) {} rfl (fun _ => rfl)
    have d : Step id cfg owner (.commit peer pay) (savedAfter cfg owner ⟨peer,disk⟩ pay) :=
      .commit ⟨peer,disk⟩ pay rfl rfl
    have g : Step id cfg (savedAfter cfg owner ⟨peer,disk⟩ pay)
        (.reclaim 7 (.path id) (.lease (.acquired mine))) wait := .take 7 rfl
    exact .cons a (.cons b (.cons d (.cons g .nil)))
  · cases graph <;> rfl
  · cases graph <;> rfl
  · have hit : Step id cfg wait (.refresh mine good .reloaded) fresh :=
      .refresh (k := mine) good rfl (fun h => by cases h)
    have post : Step id cfg fresh (.commit mine finish) done := .commit ⟨mine,newer⟩ finish rfl rfl
    exact .cons hit (.cons post .nil)
  · cases graph <;> rfl
  · cases graph <;> rfl
  · cases graph <;> rfl
  · cases graph <;> rfl
  · have hit : Step id cfg wait (.refresh mine bad .incompatible) blocked :=
      .refresh (k := mine) bad rfl (fun h => by cases h)
    have off : Step id cfg blocked (.denied mine finish) blocked := .denied finish (by intro h; cases h)
    exact .cons hit (.cons off .nil)
  · intro coherence
    have eq := congrArg (fun d : Saved => d.state.goal.used) (coherence rfl)
    have old : (wait.localView mine.process).saved.state.goal.used = 27 := by cases graph <;> rfl
    have now : wait.lock.core.disk.state.goal.used = 54 := by cases graph <;> rfl
    exact (by decide : (27 : Nat) ≠ 54) (old.symm.trans (eq.trans now))

end Coder.System.Refresh

namespace Coder.System.Refresh
open GoalResume

-- Configuration and I/O errors have priority. Even if a mismatched
-- identity does not surface as .incompatible, it cannot authorize use.
@[coder_level 1] theorem checked (force : Bool) (x : Checks)
    (ok : check force x = .current ∨ check force x = .reloaded) : x.sameId ∧ x.sameCwd := by
  rcases ok with fast | slow
  · have h := (current_iff force x).mp fast
    grind
  · have full : reload x = .reloaded := by
      unfold check at slow
      split at slow <;> grind
    have h := (compatible x).mp full
    exact ⟨h.2.1,h.2.2.1⟩

variable {fd : LockIdentity.Identity} {c : Session.Config} {seed : Saved}

-- Read the history backwards from a ready writer. A successful refresh
-- must occur in it, unless this very key was ready throughout. In either
-- case, the suffix contains no writer or release by anyone.
@[coder_level 1] def inert : Event → Prop
  | .reclaim _ _ (.lease .busy) | .denied .. => True
  | _ => False

@[coder_level 2] theorem origin {s t xs k} (valid : Valid fd c s) (run : Trace fd c seed s xs t)
    (ready : t.gate = .ready k) :
    (s.gate = .ready k ∧ s = t ∧ ∀ a ∈ xs, inert a) ∨
    ∃ pre post x o, xs = pre ++ .refresh k x o :: post ∧ (o = .current ∨ o = .reloaded) ∧
      x.sameId ∧ x.sameCwd ∧ ∀ a ∈ post, inert a := by
  induction run with
  | nil => exact .inl ⟨ready,rfl,by simp⟩
  | @cons s a u xs t hit _ ih =>
    have good := ((safe fd c seed).transition _ _ _ valid hit).2
    rcases ih good ready with ⟨r,rfl,rest⟩ | ⟨pre,post,x,o,rfl,ok⟩
    · change Step fd c s a u at hit
      cases hit with
      | miss h =>
        have owner : s.lock.core.held.map Lease.Writer.key = some k := by rw [← valid.2.1,r]; rfl
        obtain ⟨w,held,_⟩ := Option.map_eq_some_iff.mp owner
        simp [LockIdentity.apply,held] at h
        subst_vars
        exact .inl ⟨r,rfl,by simpa [inert]⟩
      | denied => exact .inl ⟨r,rfl,by simpa [inert]⟩
      | @refresh j x waiting coh =>
        have ok : j = k ∧ (check (s.localView j.process).force x = .current ∨
            check (s.localView j.process).force x = .reloaded) := by
          cases h : check (s.localView j.process).force x <;>
            simp [h,updated,State.put] at r ⊢ <;> assumption
        have eq := ok.1
        subst k
        have h := checked _ _ ok.2
        exact .inr ⟨[],xs,x,_,rfl,ok.2,h.1,h.2,rest⟩
      | take | release | commit => cases r
    · exact .inr ⟨a :: pre,post,x,o,rfl,ok⟩

@[coder_level 3] theorem writer {s t xs k e} (init : Consistent c seed)
    (run : Trace fd c seed (initial seed) xs s) (post : Step fd c s (.commit k e) t) :
    s.lock.evidence = some (k,fd) ∧ (s.localView k.process).saved = s.lock.core.disk ∧
    t.lock.core.disk = restart c s.lock.core.disk e ∧
    ∃ pre tail x o, xs = pre ++ .refresh k x o :: tail ∧ (o = .current ∨ o = .reloaded) ∧
      x.sameId ∧ x.sameCwd ∧ ∀ a ∈ tail, inert a := by
  have reach := run.reachable (.start ⟨rfl,init⟩)
  obtain ⟨ready,proof,disk,paid,_⟩ := latest fd c ((safe fd c seed).reachable reach) post
  rw [disk] at paid
  refine ⟨proof,disk,paid,?_⟩
  exact (origin ((safe fd c seed).initial _ ⟨rfl,init⟩) run ready).resolve_left (by simp [initial])

@[coder_level 3] theorem mismatch {s t u xs k x o} (valid : Valid fd c s)
    (hit : Step fd c s (.refresh k x o) t) (bad : x.sameId = false ∨ x.sameCwd = false)
    (run : Trace fd c seed t xs u) (noReload : ∀ a ∈ xs, ¬ a.repairs k.process) :
    t.lock = s.lock ∧ t.gate = .blocked k ∧ (u.localView k.process).force = true ∧
    ∀ a ∈ xs, ¬ a.writes k.process := by
  have neither : o ≠ .current ∧ o ≠ .reloaded := by
    cases hit with
    | refresh =>
      apply not_or.mp
      intro ok
      obtain ⟨a,b⟩ := checked _ _ ok
      grind
  obtain ⟨same,stop,_,force,_⟩ := refused fd c hit neither
  exact ⟨same,stop,until_reloaded fd c seed ((safe fd c seed).transition _ _ _ valid hit).2 force run noReload⟩

end Coder.System.Refresh
