import Coder.System.Lease
import Coder.System.Refinement

/-! One shared lock object, independent contenders and a retained descriptor
across idle release. `fd` is its stable device/inode pair. A successful
sample is evidence at reacquisition, not a guarantee about later pathnames.
The lease is logical writer authority, not the OS handle's lifetime. -/
namespace Coder.System.LockIdentity
open GoalResume

@[coder_level 0] structure Identity where
  dev : Nat
  ino : Nat
  deriving DecidableEq

-- The path result is consulted only after try_lock succeeds. Busy is
-- determined by the competing writer table, before checking any metadata.
@[coder_level 1] inductive Sample where
  | missing | pathError | descriptorError
  | path (id : Identity)
  deriving DecidableEq

@[coder_level 1] inductive Action where
  | reclaim (process : Nat) (sample : Sample)
  | idle (key : Lease.Key)
  | commit (key : Lease.Key) (event : Restart)

@[coder_level 1] inductive Result where
  | lease (verdict : Lease.Verdict)
  | missing | replaced | pathError | descriptorError
  deriving DecidableEq

-- Only the projection coalesces failed identity checks into Lease.invalid.
@[coder_level 0] def Result.coarse : Result → Lease.Verdict
  | .lease v => v
  | _ => .invalid

@[coder_level 1] structure State where
  core : Lease.State
  evidence : Option (Lease.Key × Identity) := none

variable (fd : Identity) (c : Session.Config)

-- Specify validation by equality of the whole sample. The concrete
-- evaluator below instead compares the two Unix metadata fields.
@[coder_level 1] def project : Action → Lease.Action
  | .reclaim i obs => .acquire i (decide (obs = .path fd))
  | .idle key => .abandon key
  | .commit key e => .commit key e

def finish (s : State) (a : Lease.Action) : Result × State :=
  let (v,t) := Lease.apply c s.core a
  (.lease v,⟨t,if v = .stale then s.evidence else none⟩)

def apply (s : State) : Action → Result × State
  | .reclaim i obs =>
    if s.core.held.isSome then (.lease .busy,s) else
    match obs with
    | .missing => (.missing,s)
    | .pathError => (.pathError,s)
    | .descriptorError => (.descriptorError,s)
    | .path path =>
      if path.dev = fd.dev ∧ path.ino = fd.ino then
        let key := Lease.Key.mk i (s.core.epoch + 1)
        (.lease (.acquired key),⟨Lease.next c s.core (.acquire i true),some (key,path)⟩)
      else (.replaced,s)
  | .idle key => finish c s (.abandon key)
  | .commit key e => finish c s (.commit key e)

@[coder_level 1] def next (s : State) (a : Action) := (apply fd c s a).2

theorem agrees (s : State) (a : Action) :
    ((apply fd c s a).1.coarse,(next fd c s a).core) = Lease.apply c s.core (project fd a) := by
  cases a with
  | reclaim i obs =>
    cases lock : s.core.held with
    | some w => simp [next,apply,Result.coarse,project,Lease.apply,lock]
    | none =>
      cases obs with
      | path path =>
        have eq : path = fd ↔ path.dev = fd.dev ∧ path.ino = fd.ino := by
          cases path; cases fd; simp
        by_cases same : path.dev = fd.dev ∧ path.ino = fd.ino <;>
          simp [next,apply,Result.coarse,project,Lease.next,Lease.apply,lock,eq,same]
      | _ => simp [next,apply,Result.coarse,project,Lease.apply,lock]
  | _ => simp [next,apply,finish,Result.coarse,project]

@[coder_invariant] def Valid (s : State) : Prop :=
  Lease.Valid c s.core ∧ s.evidence = s.core.held.map (fun w => (w.key,fd))

-- A commit must either be rejected as stale or have the exact sampled
-- evidence for its author. Commit is not a guarantee of a provider send.
def Allowed (s : State) (a : Action) : Prop :=
  Lease.Allowed c s.core (project fd a) ∧ match a with
    | .reclaim _ obs => next fd c s a = s ∨ (s.core.held = none ∧ obs = .path fd)
    | .idle _ => True
    | .commit key _ => (apply fd c s a).1 = .lease .stale ∨ s.evidence = some (key,fd)

variable (seed : Saved)

@[coder_level 0] abbrev Event := Action × Result

def system : Machine State Event where
  init := fun s => s = ⟨{disk := seed},none⟩ ∧ Consistent c seed
  step := fun s e t => apply fd c s e.1 = (e.2,t)
  valid := Valid fd c
  permitted := fun s e => Allowed fd c s e.1

def projection : Projection (system fd c seed) (Lease.system c seed) where
  state := State.core
  event := fun e => some (project fd e.1)
  start := by rintro _ ⟨rfl,ok⟩; exact ⟨rfl,ok⟩
  simulate := by
    rintro s ⟨a,v⟩ t hit
    change apply fd c s a = (v,t) at hit
    have eq := agrees fd c s a
    unfold next at eq
    rw [hit] at eq
    exact congrArg Prod.snd eq.symm

@[coder_level 1] theorem stable (s : State) (idle : s.core.held = none) (i : Nat) :
    let key := Lease.Key.mk i (s.core.epoch + 1)
    apply fd c s (.reclaim i (.path fd)) =
      (.lease (.acquired key),⟨{s.core with epoch := key.epoch,held := some ⟨key,s.core.disk⟩},
        some (key,fd)⟩) := by
  simp [apply,idle,Lease.next,Lease.apply]

@[coder_level 1] theorem busy (s : State) (held : s.core.held ≠ none) (i : Nat) (obs : Sample) :
    apply fd c s (.reclaim i obs) = (.lease .busy,s) := by simp [apply,held]

@[coder_level 1] theorem replaced (s : State) (idle : s.core.held = none) (i : Nat) (path : Identity)
    (changed : path.dev ≠ fd.dev ∨ path.ino ≠ fd.ino) :
    apply fd c s (.reclaim i (.path path)) = (.replaced,s) := by
  have diff : ¬ (path.dev = fd.dev ∧ path.ino = fd.ino) := by grind
  simp [apply,idle,diff]

@[coder_level 1] theorem missing (s : State) (idle : s.core.held = none) (i : Nat) :
    apply fd c s (.reclaim i .missing) = (.missing,s) ∧
    apply fd c s (.reclaim i .pathError) = (.pathError,s) ∧
    apply fd c s (.reclaim i .descriptorError) = (.descriptorError,s) := by simp [apply,idle]

@[coder_level 1] theorem denied (s : State) (i : Nat) {obs : Sample} (bad : obs ≠ .path fd) :
    next fd c s (.reclaim i obs) = s := by
  unfold next
  by_cases idle : s.core.held = none
  · cases obs with
    | path path =>
      have diff : path.dev ≠ fd.dev ∨ path.ino ≠ fd.ino := by
        by_cases h : path.dev = fd.dev
        · exact .inr fun same => bad (by cases path; cases fd; simp_all)
        · exact .inl h
      rw [replaced fd c s idle i path diff]
    | _ => simp [apply,idle]
  · rw [busy fd c s idle]

@[coder_level 1] theorem acquired_iff (s : State) (i : Nat) (obs : Sample) (key : Lease.Key) :
    (apply fd c s (.reclaim i obs)).1 = .lease (.acquired key) ↔
    s.core.held = none ∧ obs = .path fd ∧ key = ⟨i,s.core.epoch + 1⟩ := by
  by_cases idle : s.core.held = none
  · cases obs with
    | path path =>
      by_cases eq : path = fd
      · subst path; rw [stable fd c s idle]; simp [idle,eq_comm]
      · have diff : path.dev ≠ fd.dev ∨ path.ino ≠ fd.ino := by
          cases path; cases fd; simp_all; grind
        rw [replaced fd c s idle i path diff]; simp [eq]
    | _ => simp [apply,idle]
  · rw [busy fd c s idle]; simp [idle]

@[coder_level 1] theorem stale (s : State) (key : Lease.Key) (e : Restart)
    (wrong : s.core.held.map Lease.Writer.key ≠ some key) :
    apply fd c s (.commit key e) = (.lease .stale,s) := by
  cases lock : s.core.held with
  | none => simp [apply,finish,Lease.apply,lock]
  | some w =>
    have diff : w.key ≠ key := by simpa [lock] using wrong
    simp [apply,finish,Lease.apply,lock,diff]

theorem committed_iff {s : State} (ok : Valid fd c s) (key : Lease.Key) (e : Restart) :
    (apply fd c s (.commit key e)).1 = .lease .committed ↔
      s.evidence = some (key,fd) := by
  cases lock : s.core.held with
  | none => simp [apply,finish,Lease.apply,ok.2,lock]
  | some w =>
    by_cases eq : w.key = key <;> simp [apply,finish,Lease.apply,ok.2,lock,eq]

theorem preserve {s : State} (valid : Valid fd c s) (a : Action) :
    Allowed fd c s a ∧ Valid fd c (next fd c s a) := by
  have hit : (Lease.system c s.core.disk).step s.core (project fd a) (next fd c s a).core :=
    congrArg Prod.snd (agrees fd c s a).symm
  obtain ⟨permit,good⟩ := (Lease.safe c s.core.disk).transition _ _ _ valid.1 hit
  suffices h : (Allowed fd c s a) ∧
      (next fd c s a).evidence = (next fd c s a).core.held.map (fun w => (w.key,fd)) from
    ⟨h.1,good,h.2⟩
  cases a with
  | reclaim i obs =>
    by_cases idle : s.core.held = none
    · by_cases same : obs = .path fd
      · subst obs
        exact ⟨⟨permit,.inr ⟨idle,rfl⟩⟩,by rw [next,stable fd c s idle]; rfl⟩
      · have eq := denied fd c s i same
        exact ⟨⟨permit,.inl eq⟩,by rw [eq]; exact valid.2⟩
    · have eq : next fd c s (.reclaim i obs) = s := by rw [next,busy fd c s idle]
      exact ⟨⟨permit,.inl eq⟩,by rw [eq]; exact valid.2⟩
  | idle key =>
    refine ⟨⟨permit,trivial⟩,?_⟩
    by_cases eq : s.core.held.map Lease.Writer.key = some key <;>
      simp [next,apply,finish,Lease.apply,eq,valid.2]
  | commit key e =>
    by_cases eq : s.core.held.map Lease.Writer.key = some key
    · obtain ⟨w,lock,rfl⟩ := Option.map_eq_some_iff.mp eq
      exact ⟨⟨permit,.inr (by simp [valid.2,lock])⟩,by simp [next,apply,finish,Lease.apply,lock]⟩
    · have reject := stale fd c s key e eq
      exact ⟨⟨permit,.inl (by rw [reject])⟩,by rw [next,reject]; exact valid.2⟩

theorem safe : Safe (system fd c seed) := by
  constructor
  · rintro _ ⟨rfl,ok⟩; exact ⟨⟨ok,by simp⟩,rfl⟩
  · rintro s ⟨a,v⟩ t valid hit
    change apply fd c s a = (v,t) at hit
    have h := preserve fd c valid a
    rw [next,hit] at h
    exact h

@[coder_level 1] abbrev Trace := Execution (system fd c seed) (fun e => [e])

theorem prefixes {s t xs ys} (reach : Reachable (system fd c seed) s)
    (run : Trace fd c seed s (xs ++ ys) t) :
    ∃ u, Trace fd c seed s xs u ∧ Trace fd c seed u ys t ∧
      Valid fd c u ∧ Reachable (Lease.system c seed) u.core ∧
      ∀ a v tail, ys = (a,v) :: tail → Allowed fd c u a ∧ (apply fd c u a).1 = v := by
  induction xs generalizing s with
  | nil =>
    refine ⟨s,.nil,run,(safe fd c seed).reachable reach,(projection fd c seed).reachable reach,?_⟩
    intro a v tail eq
    subst ys
    cases run with
    | cons hit _ =>
      exact ⟨(safe fd c seed).dispatch reach hit,congrArg Prod.fst hit⟩
  | cons e xs ih =>
    cases run with
    | cons hit tail =>
      obtain ⟨u,head,rest⟩ := ih (.next reach hit) tail
      exact ⟨u,.cons hit head,rest⟩

@[coder_level 1] def labels (xs : List Event) := xs.map fun e => project fd e.1

theorem forward {s t xs} (run : Trace fd c seed s xs t) :
    t.core = (labels fd xs).foldl (Lease.next c) s.core := by
  induction run with
  | nil => rfl
  | @cons s e u xs t hit _ ih =>
    have eq : Lease.next c s.core (project fd e.1) = u.core :=
      (projection fd c seed).simulate s e u hit
    simp only [labels,List.singleton_append,List.map_cons,List.foldl_cons,eq] at ih ⊢
    exact ih

theorem serial {s t xs} (valid : Valid fd c s) (run : Trace fd c seed s xs t) :
    t.core.disk = (Lease.commits c s.core (labels fd xs)).foldl (restart c) s.core.disk ∧
    s.core.epoch ≤ t.core.epoch := by
  rw [forward fd c seed run]
  have h := Lease.serial c valid.1 (labels fd xs)
  exact ⟨h.1,h.2.1⟩

@[coder_level 2] theorem no_late {s t xs} (valid : Valid fd c s) (idle : s.core.held = none)
    (key : Lease.Key) (past : key.epoch ≤ s.core.epoch)
    (run : Trace fd c seed s xs t) (e : Restart) :
    apply fd c t (.commit key e) = (.lease .stale,t) := by
  have h : Lease.apply c t.core (.commit key e) = (.stale,t.core) := by
    rw [forward fd c seed run]
    exact Lease.no_late c valid.1 idle key past (labels fd xs) e
  simp [apply,finish,h]

@[coder_level 2] theorem after_idle {s : State} (valid : Valid fd c s) (w : Lease.Writer)
    (held : s.core.held = some w) :
    let u := next fd c s (.idle w.key)
    apply fd c s (.idle w.key) = (.lease .abandoned,u) ∧
    u.core.held = none ∧ u.evidence = none ∧ u.core.disk = s.core.disk ∧
    (∀ obs, obs ≠ .path fd → next fd c u (.reclaim w.key.process obs) = u) ∧
    ∀ xs t, Trace fd c seed u xs t → ∀ e, apply fd c t (.commit w.key e) = (.lease .stale,t) := by
  intro u
  have idle : u.core.held = none := by simp [u,next,apply,finish,Lease.apply,held]
  have past : w.key.epoch ≤ u.core.epoch := by
    simp [u,next,apply,finish,Lease.apply,held,(valid.1.2 w held).2]
  refine ⟨?_,idle,?_,?_,fun _ bad => denied fd c u _ bad,fun _ _ run =>
    no_late fd c seed (preserve fd c valid (.idle w.key)).2 idle w.key past run⟩
  all_goals simp [u,next,apply,finish,Lease.apply,held]

@[coder_level 1] theorem record {s t a v xs} (hit : (apply fd c s a).1 = v)
    (tail : Trace fd c seed (next fd c s a) xs t) : Trace fd c seed s ((a,v)::xs) t := by
  subst v
  exact .cons (e := (a,(apply fd c s a).1)) (t := next fd c s a) rfl tail

@[coder_level 4] theorem witnesses (graph : Bool) :
    let cfg := Session.fixture 100
    let disk := paused graph 100
    let start : State := ⟨{disk := disk},none⟩
    let id : Identity := ⟨3,41⟩
    let old : Lease.Key := ⟨7,1⟩
    let fresh : Lease.Key := ⟨7,2⟩
    let pay := Restart.mk graph 1 44 none (billed .pause 2)
    let done : State := ⟨{disk := restart cfg disk pay,epoch := 2},none⟩
    (system id cfg disk).init start ∧
    Trace id cfg disk start [(.reclaim 7 (.path id),.lease (.acquired old)),
      (.reclaim 9 (.path ⟨3,42⟩),.lease .busy),(.idle old,.lease .abandoned),
      (.reclaim 7 (.path ⟨3,42⟩),.replaced),(.reclaim 7 (.path ⟨4,41⟩),.replaced),
      (.reclaim 7 .missing,.missing),(.reclaim 7 (.path id),.lease (.acquired fresh)),
      (.commit old pay,.lease .stale),(.commit fresh pay,.lease .committed)] done ∧
    calls done.core.disk = 2 ∧ done.core.disk.state.goal.used = 54 := by
  intro cfg disk start id old fresh pay done
  refine ⟨⟨rfl,paused_consistent graph _ (by decide)⟩,?_,by cases graph <;> rfl,by cases graph <;> rfl⟩
  iterate 9 refine record id cfg disk rfl ?_
  exact .nil

end Coder.System.LockIdentity
