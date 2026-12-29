import Coder.System.Handoff

/-! Shared goal writer. A lock epoch is a ghost name for one acquisition,
not a serialized Rust counter. The writer loads under the exclusive lock;
commit/release projects one explicit restart with no intervening save.
The process may abandon only *before* the modeled restart. Stable filesystem
identity, coherent refresh and successful writes are external premises. -/
namespace Coder.System.Lease
open GoalResume

@[coder_level 0] structure Key where
  process : Nat
  epoch : Nat
  deriving DecidableEq

@[coder_level 1] structure Writer where
  key : Key
  snapshot : Saved

@[coder_level 1] structure State where
  disk : Saved
  epoch : Nat := 0
  held : Option Writer := none

@[coder_level 1] inductive Action where
  | acquire (process : Nat) (validated : Bool)
  | abandon (key : Key)
  | commit (key : Key) (event : Restart)

@[coder_level 1] inductive Verdict where
  | acquired (key : Key) | busy | invalid | stale | abandoned | committed
  deriving DecidableEq

-- `committed` is the linearization point of a restart attempt, not
-- necessarily a send: goal and spending policy may still deny submission.
variable (c : Session.Config)

def apply (s : State) : Action → Verdict × State
  | .acquire i valid =>
    if s.held.isSome then (.busy,s)
    else if valid then
      let key := Key.mk i (s.epoch + 1)
      (.acquired key,{s with epoch := key.epoch, held := some ⟨key,s.disk⟩})
    else (.invalid,s)
  | .abandon key =>
    if s.held.map Writer.key = some key then (.abandoned,{s with held := none}) else (.stale,s)
  | .commit key e =>
    match s.held with
    | none => (.stale,s)
    | some w => if w.key = key then
        (.committed,{s with disk := restart c w.snapshot e, held := none})
      else (.stale,s)

@[coder_invariant] def Valid (s : State) :=
  Consistent c s.disk ∧ ∀ w, s.held = some w → w.snapshot = s.disk ∧ w.key.epoch = s.epoch

def Allowed (s : State) (a : Action) : Prop :=
  match a with
  | .commit key e => (apply c s a).1 = .stale ∨
      ((s.held.map Writer.key = some key) ∧
      (restart c s.disk e = s.disk ∨
       let cfg := {c with run := e.run,cap := e.cap}
       Session.Permit cfg (reset cfg s.disk) (.send (Session.fresh cfg (reset cfg s.disk)))))
  | .acquire _ v => (apply c s a).2 = s ∨ (s.held = none ∧ v = true)
  | .abandon key => (apply c s a).2 = s ∨ s.held.map Writer.key = some key

def system (initial : Saved) : Machine State Action where
  init s := s = {disk := initial} ∧ Consistent c initial
  step s a t := (apply c s a).2 = t
  valid := Valid c
  permitted := Allowed c

theorem safe (initial : Saved) : Safe (system c initial) := by
  constructor
  · rintro _ ⟨rfl,ok⟩; exact ⟨ok,by simp⟩
  · rintro s a _ h rfl
    change Valid c s at h
    change Allowed c s a ∧ Valid c (apply c s a).2
    cases a with
    | acquire i v =>
      cases lock : s.held with
      | some w => exact ⟨.inl (by simp [apply,lock]),by simpa [apply,lock] using h⟩
      | none =>
        cases v with
        | false => exact ⟨.inl (by simp [apply,lock]),by simpa [apply,lock] using h⟩
        | true => exact ⟨.inr ⟨lock,rfl⟩,by simp [Valid,apply,lock,h.1]⟩
    | abandon key =>
      by_cases eq : s.held.map Writer.key = some key
      · exact ⟨.inr eq,by simp [Valid,apply,eq,h.1]⟩
      · exact ⟨.inl (by simp [apply,eq]),by simpa [apply,eq] using h⟩
    | commit key e =>
      cases lock : s.held with
      | none => exact ⟨.inl (by simp [apply,lock]),by simpa [apply,lock] using h⟩
      | some w =>
        by_cases eq : w.key = key
        · have latest := (h.2 w lock).1
          obtain ⟨next,change⟩ := preserve {c with run := e.run,cap := e.cap} e.graph s.disk e.model e.reply h.1
          exact ⟨.inr ⟨by simp [lock,eq],change.imp_right And.left⟩,
            by simp only [Valid,apply,lock,eq,↓reduceIte,latest]; exact ⟨next,by simp⟩⟩
        · exact ⟨.inl (by simp [apply,lock,eq]),by simpa [apply,lock,eq] using h⟩

@[coder_level 1] theorem busy {s : State} (held : s.held ≠ none) (i : Nat) (v : Bool) :
    apply c s (.acquire i v) = (.busy,s) := by
  simp [apply,held]

@[coder_level 2] theorem revoked {s : State} (ok : Valid c s) (key : Key) (e : Restart)
    (past : key.epoch < s.epoch ∨ s.held = none) : apply c s (.commit key e) = (.stale,s) := by
  cases lock : s.held with
  | none => simp [apply,lock]
  | some w =>
    have current := (ok.2 w lock).2
    have diff : w.key ≠ key := by grind
    simp [apply,lock,diff]

@[coder_level 1] def next (s : State) (a : Action) := (apply c s a).2

-- Derive the serialization independently of `apply`, from the lock table.
-- Refusals remain in the original trace; this is a ledger projection only.
@[coder_level 1] def accepted (s : State) : Action → List Restart
  | .commit key e => if s.held.map Writer.key = some key then [e] else []
  | _ => []

@[coder_level 2] def commits (s : State) : List Action → List Restart
  | [] => []
  | a :: xs => accepted s a ++ commits (next c s a) xs

theorem linearize {s : State} (ok : Valid c s) (a : Action) :
    (next c s a).disk = (accepted s a).foldl (restart c) s.disk ∧
    s.epoch ≤ (next c s a).epoch ∧ Valid c (next c s a) := by
  refine ⟨?_,?_,((safe c s.disk).transition _ _ _ ok (show (system c s.disk).step s a (next c s a) from rfl)).2⟩
  · cases a with
    | commit key e =>
      cases lock : s.held with
      | none => simp [accepted,next,apply,lock]
      | some w =>
        by_cases eq : w.key = key <;> simp [accepted,next,apply,lock,eq,(ok.2 w lock).1]
    | acquire i valid => cases valid <;> cases lock : s.held <;> simp [accepted,next,apply,lock]
    | abandon key => simp only [accepted,next,apply]; split <;> rfl
  · cases a <;> simp only [next,apply] <;> split <;> try split
    all_goals simp

theorem serial {s : State} (ok : Valid c s) (xs : List Action) :
    let t := xs.foldl (next c) s
    t.disk = (commits c s xs).foldl (restart c) s.disk ∧ s.epoch ≤ t.epoch ∧ Valid c t := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,Nat.le_refl _,ok⟩
  | cons a xs ih =>
    obtain ⟨disk,epoch,good⟩ := linearize c ok a
    obtain ⟨tail,more,done⟩ := ih good
    exact ⟨by simp only [List.foldl_cons,commits,List.foldl_append,tail,disk],Nat.le_trans epoch more,done⟩

-- Once a key is released even a later acquisition by the *same* process
-- cannot spend it. The epoch is a proof name, not a filesystem generation.
@[coder_level 2] theorem no_late {s : State} (ok : Valid c s) (idle : s.held = none) (key : Key)
    (past : key.epoch ≤ s.epoch) (xs : List Action) (e : Restart) :
    let t := xs.foldl (next c) s
    apply c t (.commit key e) = (.stale,t) := by
  induction xs generalizing s with
  | nil => exact revoked c ok key e (.inr idle)
  | cons a xs ih =>
    have good := (linearize c ok a).2.2
    by_cases held : (next c s a).held = none
    · exact ih good held (Nat.le_trans past (linearize c ok a).2.1)
    · have strict : s.epoch < (next c s a).epoch := by
        cases a <;> simp [next,apply,idle] at held ⊢
        split <;> simp_all
      have suffix := serial c good xs
      exact revoked c suffix.2.2 key e (.inl (Nat.lt_of_le_of_lt past (Nat.lt_of_lt_of_le strict suffix.2.1)))

@[coder_level 4] theorem after_recovery (j : Recovery.Job) (cut : Recovery.Cut) (prior : List Nat) (model : Nat)
    (reach : Reachable (Session.machine j.config) j.source) (owed : j.source.pending = true)
    (matched : prior.length = j.source.bill.calls) (unknown : j.receipt.charge = none)
    (xs : List Action) (attempt : Restart) (limit : Nat) (cap : attempt.cap = some limit) :
    let s := recovered j cut prior model
    let t := (xs.foldl (next j.config) {disk := s}).disk
    Consistent j.config t ∧ s.models <+: t.models ∧ s.state.goal.used ≤ t.state.goal.used ∧
    Session.spent t.state = none ∧ restart j.config t attempt = t := by
  intro s t
  have initial : Consistent j.config s := handoff _ _ _ _ reach owed matched
  have valid : Valid j.config {disk := s} := ⟨initial,by simp⟩
  have h := serial j.config valid xs
  unfold t; rw [h.1]
  let events := commits j.config {disk := s} xs
  obtain ⟨ok,models,units,_⟩ := history j.config s events initial
  exact ⟨ok,models,units,capped_after_recovery j cut prior model events reach owed unknown attempt limit cap⟩

-- A busy acquisition cannot steal the held request. Reacquiring an
-- already used key's process number does not restore that key.
@[coder_level 4] theorem witnesses (graph : Bool) :
    let cfg := Session.fixture 100
    let s : State := {disk := paused graph 100}
    let first : Key := ⟨7,1⟩
    let second : Key := ⟨7,2⟩
    let pay := Restart.mk graph 1 44 none (billed .pause 2)
    let trace := [Action.acquire 7 true,.acquire 9 true,.commit first pay,
      .acquire 7 true,.commit first pay]
    let t := trace.foldl (next cfg) s
    Valid cfg s ∧ Valid cfg t ∧ (t.held.map Writer.key = some second) ∧
      (commits cfg s trace).length = 1 ∧ calls t.disk = 2 ∧ t.disk.state.goal.used = 54 ∧
      (apply cfg t (.commit first pay)).1 = .stale ∧
      (apply cfg t (.commit second pay)).1 = .committed := by
  intro cfg s first second pay trace t
  have initial : Valid cfg s := ⟨paused_consistent graph _ (by decide),by simp [s]⟩
  exact ⟨initial,(serial cfg initial trace).2.2,rfl,rfl,by cases graph <;> rfl,
    by cases graph <;> rfl,rfl,rfl⟩

end Coder.System.Lease
