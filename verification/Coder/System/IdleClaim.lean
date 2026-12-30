import Coder.System.Refresh

/-! A terminal waits with no writer. Retaining the same open descriptor,
process, saved image and local cache does not retain a lease. No policy or
writer state is carried between the two acquisitions. -/
namespace Coder.System.Authority.IdleClaim
open GoalResume

variable (fd : LockIdentity.Identity) (c : Session.Config) (d : Saved) (pid : Nat)

@[coder_level 1] def blank : Saved := {state := Session.initial c}

@[coder_level 2] theorem blank_iff : Consistent c (blank c) ↔ Session.Admissible c := by
  constructor
  · exact fun h => h.2.1.2.2 rfl
  · exact fun h => ⟨rfl,⟨rfl,rfl,fun _ => h⟩,Session.balanced c (.start ⟨rfl,h⟩),rfl⟩

@[coder_level 0] def old : Lease.Key := ⟨pid,1⟩
@[coder_level 0] def fresh : Lease.Key := ⟨pid,2⟩

@[coder_level 1] def vacant (n : Nat) : LockIdentity.State := ⟨⟨d,n,none⟩,none⟩
@[coder_level 1] def owned (k : Lease.Key) : LockIdentity.State :=
  ⟨⟨d,k.epoch,some ⟨k,d⟩⟩,some (k,fd)⟩

-- Exact lock equations, usable without opening Refresh or assuming any
-- extra property of the configuration, disk or owner process.
@[coder_level 2] theorem take :
    LockIdentity.apply fd c (vacant d 0) (.reclaim pid (.path fd)) =
      (.lease (.acquired (old pid)),owned fd d (old pid)) :=
  LockIdentity.stable fd c _ rfl pid

@[coder_level 2] theorem release :
    LockIdentity.apply fd c (owned fd d (old pid)) (.idle (old pid)) =
      (.lease .abandoned,vacant d 1) := by
  simp [LockIdentity.apply,LockIdentity.finish,Lease.apply,owned,old,vacant]

@[coder_level 2] theorem reclaim :
    LockIdentity.apply fd c (vacant d 1) (.reclaim pid (.path fd)) =
      (.lease (.acquired (fresh pid)),owned fd d (fresh pid)) :=
  LockIdentity.stable fd c _ rfl pid

@[coder_level 2] theorem acquired_iff (obs : LockIdentity.Sample) (k : Lease.Key) :
    (LockIdentity.apply fd c (vacant d 1) (.reclaim pid obs)).1 = .lease (.acquired k) ↔
      obs = .path fd ∧ k = fresh pid := by
  rw [LockIdentity.acquired_iff]
  exact ⟨fun h => h.2,fun h => ⟨rfl,h⟩⟩

-- Explicit endpoints. The checking and ready cuts share a lock image
-- but differ at the gate. Only the free cut is the input wait.
@[coder_level 1] def first : Refresh.State :=
  ⟨owned fd d (old pid),(Refresh.initial d).localView,.checking (old pid)⟩

@[coder_level 1] def idle : Refresh.State :=
  ⟨vacant d 1,(Refresh.initial d).localView,.free⟩

@[coder_level 1] def checking : Refresh.State :=
  ⟨owned fd d (fresh pid),(Refresh.initial d).localView,.checking (fresh pid)⟩

@[coder_level 1] def ready : Refresh.State :=
  ⟨owned fd d (fresh pid),(Refresh.initial d).localView,.ready (fresh pid)⟩

@[coder_level 2] theorem take_step :
    Refresh.Step fd c (Refresh.initial d) (.reclaim pid (.path fd) (.lease (.acquired (old pid))))
      (first fd d pid) := .take pid rfl

@[coder_level 2] theorem release_step :
    Refresh.Step fd c (first fd d pid) (.release (old pid)) (idle d) :=
  .release ⟨old pid,d⟩ rfl

@[coder_level 2] theorem reclaim_step :
    Refresh.Step fd c (idle d) (.reclaim pid (.path fd) (.lease (.acquired (fresh pid))))
      (checking fd d pid) := .take pid rfl

-- The current branch needs more than a successful fast check on the supplied
-- metadata. Its cache/disk coherence premise follows from the cuts above.
@[coder_level 2] theorem current (x : Refresh.Checks) (same : Refresh.check false x = .current) :
    Refresh.Step fd c (checking fd d pid) (.refresh (fresh pid) x .current) (ready fd d pid) := by
  have result : Refresh.check ((checking fd d pid).localView (fresh pid).process).force x =
      .current := same
  have step := Refresh.Step.refresh (fd := fd) (c := c) (s := checking fd d pid)
    (k := fresh pid) x rfl (fun _ => rfl)
  rw [result] at step
  exact step

@[coder_level 2] theorem current_step :
    Refresh.Step fd c (checking fd d pid) (.refresh (fresh pid) {} .current) (ready fd d pid) :=
  current fd c d pid {} rfl

@[coder_level 1] def events : List Refresh.Event :=
  [.reclaim pid (.path fd) (.lease (.acquired (old pid))),.release (old pid),
   .reclaim pid (.path fd) (.lease (.acquired (fresh pid))),.refresh (fresh pid) {} .current]

@[coder_level 1] def labels : List LockIdentity.Event :=
  [(.reclaim pid (.path fd),.lease (.acquired (old pid))),(.idle (old pid),.lease .abandoned),
   (.reclaim pid (.path fd),.lease (.acquired (fresh pid)))]

@[coder_level 2] theorem history :
    Refresh.Trace fd c d (Refresh.initial d) (events fd pid) (ready fd d pid) :=
  .cons (take_step fd c d pid) (.cons (release_step fd c d pid)
    (.cons (reclaim_step fd c d pid) (.cons (current_step fd c d pid) .nil)))

@[coder_level 1] theorem projection :
    (events fd pid).filterMap Refresh.Event.project = labels fd pid := rfl

@[coder_level 3] theorem projected :
    LockIdentity.Trace fd c d (vacant d 0) (labels fd pid) (owned fd d (fresh pid)) :=
  Refresh.forward fd c d (history fd c d pid)

@[coder_level 2] theorem idle_eq :
    let s := idle d
    s.lock = vacant d 1 ∧ s.lock.core.held = none ∧ s.lock.evidence = none ∧
    s.lock.core.epoch = 1 ∧ s.gate = .free ∧ s.lock.core.disk = d ∧
    s.localView = (Refresh.initial d).localView := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

@[coder_level 2] theorem ready_eq :
    let s := ready fd d pid
    s.lock = owned fd d (fresh pid) ∧ s.gate = .ready (fresh pid) ∧
    s.localView = (Refresh.initial d).localView ∧ s.lock.core.disk = d ∧
    s.lock.core.epoch = 2 ∧ s.lock.core.held = some ⟨fresh pid,d⟩ ∧
    s.lock.evidence = some (fresh pid,fd) ∧ s.lock = (checking fd d pid).lock ∧
    s.localView = (checking fd d pid).localView ∧ ∀ i, s.localView i = ⟨d,false⟩ :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ => rfl⟩

@[coder_level 3] theorem run (ok : Consistent c d) :
    let t := ready fd d pid
    Reachable (Refresh.system fd c d) t ∧ Refresh.Valid fd c t ∧
    Reachable (LockIdentity.system fd c d) (owned fd d (fresh pid)) ∧
    LockIdentity.Valid fd c (owned fd d (fresh pid)) := by
  have reach := (history fd c d pid).reachable (.start ⟨rfl,ok⟩)
  have valid : Refresh.Valid fd c (ready fd d pid) := (Refresh.safe fd c d).reachable reach
  exact ⟨reach,valid,(Refresh.projection fd c d).reachable reach,valid.1⟩

@[coder_level 3] theorem fresh_run (budget : Session.Admissible c) :
    let d := blank c
    let t := ready fd d pid
    Reachable (Refresh.system fd c d) t ∧ Refresh.Valid fd c t ∧
    Reachable (LockIdentity.system fd c d) (owned fd d (fresh pid)) ∧
    LockIdentity.Valid fd c (owned fd d (fresh pid)) :=
  run fd c (blank c) pid ((blank_iff c).mpr budget)

-- Split at the unlocked wait. This cut, not a retained writer or a
-- coincidentally equal process number, is the common control origin.
@[coder_level 2] theorem waiting :
    Refresh.Trace fd c d (Refresh.initial d)
      [.reclaim pid (.path fd) (.lease (.acquired (old pid))),.release (old pid)] (idle d) :=
  .cons (take_step fd c d pid) (.cons (release_step fd c d pid) .nil)

@[coder_level 2] theorem resume :
    Refresh.Trace fd c d (idle d)
      [.reclaim pid (.path fd) (.lease (.acquired (fresh pid))),.refresh (fresh pid) {} .current]
      (ready fd d pid) :=
  .cons (reclaim_step fd c d pid) (.cons (current_step fd c d pid) .nil)

@[coder_level 1] theorem distinct :
    (old pid).process = (fresh pid).process ∧ old pid ≠ fresh pid ∧
    (old pid).epoch < (fresh pid).epoch := ⟨rfl,by simp [old,fresh],Nat.lt_succ_self 1⟩

@[coder_level 2] theorem stale (e : Restart) :
    let l := owned fd d (fresh pid)
    LockIdentity.apply fd c l (.idle (old pid)) = (.lease .stale,l) ∧
    LockIdentity.apply fd c l (.commit (old pid) e) = (.lease .stale,l) ∧
    l.evidence ≠ some (old pid,fd) ∧ l.core.held.map Lease.Writer.key ≠ some (old pid) := by
  simp [LockIdentity.apply,LockIdentity.finish,Lease.apply,owned,old,fresh]

-- A checking state and a ready state have identical lock images. Only
-- the latter admits a commitment, and only for epoch two. This contrast
-- does not add a commit to the positive prefix.
@[coder_level 3] theorem gate (e : Restart) :
    let s := checking fd d pid
    let t := ready fd d pid
    t.lock = s.lock ∧ t.localView = s.localView ∧
    Refresh.Step fd c s (.denied (fresh pid) e) s ∧
    (∀ k u, ¬ Refresh.Step fd c s (.commit k e) u) ∧
    Refresh.Step fd c t (.denied (old pid) e) t ∧
    ∀ k, (∃ u, Refresh.Step fd c t (.commit k e) u) ↔ k = fresh pid := by
  intro s t
  refine ⟨rfl,rfl,.denied e (by intro h; cases h),?_,
    .denied e (by simp [t,ready,old,fresh]),?_⟩
  · intro k u h
    cases h with
    | commit _ _ _ yes => cases yes
  · intro k
    constructor
    · rintro ⟨u,h⟩
      cases h with
      | commit _ _ _ yes => exact (Refresh.Gate.ready.inj yes).symm
    · rintro rfl
      exact ⟨_,.commit ⟨fresh pid,d⟩ e rfl rfl⟩

-- Earlier keys cannot come back, even after unrelated peers or later
-- commits. Derive this on the projection of the SAME refresh suffix.
@[coder_level 3] theorem retired (ok : Consistent c d) {xs : List Refresh.Event} {t : Refresh.State}
    (tail : Refresh.Trace fd c d (idle d) xs t) (e : Restart) :
    t.lock.evidence ≠ some (old pid,fd) ∧ t.gate.owner ≠ some (old pid) ∧
    LockIdentity.apply fd c t.lock (.commit (old pid) e) = (.lease .stale,t.lock) ∧
    LockIdentity.apply fd c t.lock (.idle (old pid)) = (.lease .stale,t.lock) ∧
    Refresh.Step fd c t (.denied (old pid) e) t ∧
    ∀ u, ¬ Refresh.Step fd c t (.commit (old pid) e) u ∧
      ¬ Refresh.Step fd c t (.release (old pid)) u := by
  have start := (waiting fd c d pid).reachable (.start ⟨rfl,ok⟩)
  have valid : Refresh.Valid fd c t := (Refresh.safe fd c d).reachable (tail.reachable start)
  have v : Refresh.Valid fd c (idle d) := (Refresh.safe fd c d).reachable start
  have late := LockIdentity.no_late fd c d v.1 rfl (old pid) (Nat.le_refl 1)
    (Refresh.forward fd c d tail) e
  have off : t.lock.evidence ≠ some (old pid,fd) := by
    intro h
    have done := (LockIdentity.committed_iff fd c valid.1 (old pid) e).mpr h
    rw [late] at done; cases done
  have free : t.lock.core.held.map Lease.Writer.key ≠ some (old pid) := by
    intro eq
    obtain ⟨w,held,key⟩ := Option.map_eq_some_iff.mp eq
    exact off (by rw [valid.1.2,held]; simp [key])
  have stop : t.gate.owner ≠ some (old pid) := by rw [valid.2.1]; exact free
  have no : t.gate ≠ .ready (old pid) := fun h => stop (by rw [h]; rfl)
  refine ⟨off,stop,late,?_,.denied e no,?_⟩
  · simp [LockIdentity.apply,LockIdentity.finish,Lease.apply,free]
  · intro u
    constructor
    · intro commit; exact no (Refresh.latest fd c valid commit).1
    · intro rel
      have sim := (Refresh.projection fd c d).simulate _ _ _ rel
      change LockIdentity.apply fd c t.lock (.idle (old pid)) = (.lease .abandoned,u.lock) at sim
      simp [LockIdentity.apply,LockIdentity.finish,Lease.apply,free] at sim

-- A miss preserves the whole refresh state. A competitor acquired the
-- second epoch during the wait; busy precedes all path inspection.
@[coder_level 3] theorem busy (peer : Nat) (other : peer ≠ pid) (obs : LockIdentity.Sample) :
    let t := checking fd d peer
    LockIdentity.apply fd c t.lock (.reclaim pid obs) = (.lease .busy,t.lock) ∧
    Refresh.Step fd c t (.reclaim pid obs (.lease .busy)) t ∧
    Refresh.Trace fd c d (idle d)
      [.reclaim peer (.path fd) (.lease (.acquired (fresh peer))),
       .reclaim pid obs (.lease .busy)] t ∧
    t.lock.evidence = some (fresh peer,fd) ∧ t.lock.evidence ≠ some (fresh pid,fd) ∧
    t.gate.owner ≠ some (fresh pid) ∧
    (∀ x o u, ¬ Refresh.Step fd c t (.refresh (fresh pid) x o) u) ∧
    (∀ e u, ¬ Refresh.Step fd c t (.commit (fresh pid) e) u) := by
  intro t
  have hit := LockIdentity.busy fd c t.lock (by intro h; cases h) pid obs
  refine ⟨hit,.miss hit,.cons (reclaim_step fd c d peer) (.cons (.miss hit) .nil),rfl,
    by simp [t,checking,owned,fresh,other],by simp [t,checking,Refresh.Gate.owner,fresh,other],?_,?_⟩
  · intro x o u step
    cases step with
    | refresh _ wait => exact other (congrArg Lease.Key.process (Refresh.Gate.checking.inj wait))
  · intro e u step
    exact (gate fd c d peer e).2.2.2.1 (fresh pid) u step

-- No epoch two for the caller even after that peer immediately leaves.
@[coder_level 3] theorem after_peer (peer : Nat) (obs : LockIdentity.Sample) :
    let k := Lease.Key.mk pid 3
    let t := Refresh.claimed fd (Refresh.close (checking fd d peer) d) k
    Refresh.Trace fd c d (idle d)
      [.reclaim peer (.path fd) (.lease (.acquired (fresh peer))),
       .reclaim pid obs (.lease .busy),.release (fresh peer),
       .reclaim pid (.path fd) (.lease (.acquired k))] t ∧
    t.lock = owned fd d k ∧ t.gate = .checking k ∧ k ≠ fresh pid := by
  intro k t
  have miss := LockIdentity.busy fd c (checking fd d peer).lock (by intro h; cases h) pid obs
  have rel : Refresh.Step fd c (checking fd d peer) (.release (fresh peer))
      (Refresh.close (checking fd d peer) d) := .release ⟨fresh peer,d⟩ rfl
  have takeAgain : Refresh.Step fd c (Refresh.close (checking fd d peer) d)
      (.reclaim pid (.path fd) (.lease (.acquired k))) t := .take pid rfl
  exact ⟨.cons (reclaim_step fd c d peer) (.cons (.miss miss) (.cons rel (.cons takeAgain .nil))),
    rfl,rfl,by simp [k,fresh]⟩

-- A replaced sample while free has a different verdict and consumes no
-- generation. Only a later matching acquisition and refresh lead to ready.
@[coder_level 3] theorem replaced (path : LockIdentity.Identity)
    (diff : path.dev ≠ fd.dev ∨ path.ino ≠ fd.ino) :
    LockIdentity.apply fd c (vacant d 1) (.reclaim pid (.path path)) = (.replaced,vacant d 1) ∧
    Refresh.Step fd c (idle d) (.reclaim pid (.path path) .replaced) (idle d) ∧
    (∀ k x o u, ¬ Refresh.Step fd c (idle d) (.refresh k x o) u) ∧
    (∀ k e u, ¬ Refresh.Step fd c (idle d) (.commit k e) u) ∧
    Refresh.Trace fd c d (idle d)
      [.reclaim pid (.path path) .replaced,
       .reclaim pid (.path fd) (.lease (.acquired (fresh pid))),
       .refresh (fresh pid) {} .current] (ready fd d pid) := by
  have hit := LockIdentity.replaced fd c (vacant d 1) rfl pid path diff
  refine ⟨hit,.miss hit,?_,?_,.cons (.miss hit) (resume fd c d pid)⟩
  · intro k x o u step
    cases step with
    | refresh _ wait => cases wait
  · intro k e u step
    cases step with
    | commit _ _ _ yes => cases yes

-- Optional first validation: releasing from ready instead of checking
-- gives exactly the same free cut and three projected lock events.
@[coder_level 3] theorem first_current :
    let xs : List Refresh.Event :=
      [.reclaim pid (.path fd) (.lease (.acquired (old pid))),.refresh (old pid) {} .current,
       .release (old pid),.reclaim pid (.path fd) (.lease (.acquired (fresh pid))),
       .refresh (fresh pid) {} .current]
    Refresh.Trace fd c d (Refresh.initial d) xs (ready fd d pid) ∧
      xs.filterMap Refresh.Event.project = labels fd pid := by
  intro xs
  let t := Refresh.updated (first fd d pid) (old pid) .current
  have check : Refresh.Step fd c (first fd d pid) (.refresh (old pid) {} .current) t :=
    .refresh (k := old pid) {} rfl (fun _ => rfl)
  have give : Refresh.Step fd c t (.release (old pid)) (idle d) := .release ⟨old pid,d⟩ rfl
  exact ⟨.cons (take_step fd c d pid) (.cons check (.cons give (resume fd c d pid))),rfl⟩

-- All four transitions preserve the disk and every process cache; only
-- the lock and gate move. Validity is derived from this reachable prefix.
@[coder_level 3] theorem frames (ok : Consistent c d) :
    ∀ t ∈ [Refresh.initial d,first fd d pid,idle d,checking fd d pid,ready fd d pid],
      Reachable (Refresh.system fd c d) t ∧ Refresh.Valid fd c t ∧
      t.lock.core.disk = d ∧ t.localView = (Refresh.initial d).localView := by
  have a : Reachable (Refresh.system fd c d) (Refresh.initial d) := .start ⟨rfl,ok⟩
  have b := a.next (take_step fd c d pid)
  have u := b.next (release_step fd c d pid)
  have v := u.next (reclaim_step fd c d pid)
  have z := v.next (current_step fd c d pid)
  intro t mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨by assumption,(Refresh.safe fd c d).reachable (by assumption),rfl,rfl⟩

-- The same three projected labels do not suffice for readiness. Here
-- the descriptor, writer, and disk still agree but the cache must reload.
@[coder_level 3] theorem invalid :
    let k := fresh pid
    let s := checking fd d pid
    let t := Refresh.updated s k .invalidConfig
    let xs := [Refresh.Event.reclaim pid (.path fd) (.lease (.acquired (old pid))),
      .release (old pid),.reclaim pid (.path fd) (.lease (.acquired k)),
      .refresh k {config := false} .invalidConfig]
    Refresh.Trace fd c d (Refresh.initial d) xs t ∧
    xs.filterMap Refresh.Event.project = labels fd pid ∧ t.lock = (ready fd d pid).lock ∧
    t.gate = .blocked k ∧ (t.localView pid).saved = d ∧ (t.localView pid).force = true ∧
    ∀ key e, Refresh.Step fd c t (.denied key e) t ∧ ∀ u, ¬ Refresh.Step fd c t (.commit key e) u := by
  intro k s t xs
  have stop : Refresh.Step fd c s (.refresh k {config := false} .invalidConfig) t :=
    .refresh (k := k) {config := false} rfl (fun h => by cases h)
  have bad := Refresh.refused fd c stop (by simp)
  exact ⟨.cons (take_step fd c d pid) (.cons (release_step fd c d pid)
    (.cons (reclaim_step fd c d pid) (.cons stop .nil))),rfl,rfl,bad.2⟩

end Coder.System.Authority.IdleClaim
