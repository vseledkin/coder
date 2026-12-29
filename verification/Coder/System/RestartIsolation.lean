import Coder.System.Handoff
import Coder.System.Interleave

/-! Disjoint single-writer sessions. Each slot starts after recovery of one
reserved update. An event is an explicit restart attempt, not a reopen;
its matching reply, if admitted, settles in the same step. There are no
shared files, transport effects or implicit attempts in this product. -/
namespace Coder.System.RestartIsolation
open GoalResume

-- Bind the session identity to the slot, not to a run or billing stamp.
structure Origin (i : Nat) where
  job : Recovery.Job
  cut : Recovery.Cut
  prior : List Nat
  model : Nat
  owner : job.config.owner = i
  reach : Reachable (Session.machine job.config) job.source
  owed : job.source.pending = true
  matched : prior.length = job.source.bill.calls

@[coder_level 1] def Origin.saved {i : Nat} (o : Origin i) := recovered o.job o.cut o.prior o.model

-- Permission is required for an actual send, not for a denied attempt.
def component {i : Nat} (o : Origin i) : Machine Saved Restart where
  init := fun s => s = o.saved
  step := fun s e t => t = restart o.job.config s e
  valid := Consistent o.job.config
  permitted := fun s e =>
    let c := {o.job.config with run := e.run, cap := e.cap}
    restart o.job.config s e = s ∨
      Session.Permit c (reset c s) (.send (Session.fresh c (reset c s)))

theorem component_safe {i : Nat} (o : Origin i) : Safe (component o) := by
  constructor
  · rintro _ rfl
    exact handoff _ _ _ _ o.reach o.owed o.matched
  · rintro s e _ ok rfl
    obtain ⟨next,change⟩ := preserve {o.job.config with run := e.run, cap := e.cap}
      e.graph s e.model e.reply ok
    exact ⟨change.imp_right And.left,next⟩

@[coder_level 0] abbrev Profile := (i : Nat) → Origin i
@[coder_level 0] abbrev Store := Nat → Saved
@[coder_level 0] abbrev Attempt := Nat × Restart

variable (p : Profile)

@[coder_level 4] def product := interleave fun i => component (p i)

@[coder_level 4] theorem safe : Safe (product p) := interleave_safe _ fun i => component_safe (p i)

@[coder_level 1] def start : Store := fun i => (p i).saved

def applyAt (s : Store) (a : Attempt) : Store := fun i =>
  if a.1 = i then restart (p i).job.config (s i) a.2 else s i

@[coder_level 2] theorem step_iff (s : Store) (a : Attempt) (t : Store) :
    (product p).step s a t ↔ t = applyAt p s a := by
  constructor
  · rintro ⟨hit,frame⟩
    funext i
    by_cases same : a.1 = i
    · subst i; rw [applyAt,ite_eq_left rfl]; exact hit
    · rw [applyAt,ite_eq_right same]; exact frame i (Ne.symm same)
  · rintro rfl
    exact ⟨by simp [component,applyAt],fun i ne => ite_eq_right (Ne.symm ne)⟩

-- The executable schedules cover all reachable prefixes in both directions.
@[coder_level 2] theorem reachable_iff (t : Store) : Reachable (product p) t ↔
    ∃ xs : List Attempt, t = xs.foldl (applyAt p) (start p) := by
  constructor
  · intro reach
    induction reach with
    | start h => exact ⟨[],funext h⟩
    | @next s a u _ step ih =>
      obtain ⟨xs,rfl⟩ := ih
      exact ⟨xs ++ [a],by rw [List.foldl_append]; exact (step_iff p _ _ _).mp step⟩
  · rintro ⟨xs,rfl⟩
    have run (s : Store) (h : Reachable (product p) s) :
        Reachable (product p) (xs.foldl (applyAt p) s) := by
      induction xs generalizing s with
      | nil => exact h
      | cons a xs ih => exact ih _ (.next h ((step_iff p s a _).mpr rfl))
    exact run _ (.start fun _ => rfl)

-- The projection keeps order and multiplicity, including denied attempts.
@[coder_level 0] def events (i : Nat) (xs : List Attempt) :=
  xs.filterMap (focus (fun j => component (p j)) i).event

@[coder_level 2] theorem project (i : Nat) (xs : List Attempt) (s : Store) :
    xs.foldl (applyAt p) s i = (events p i xs).foldl (restart (p i).job.config) (s i) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    rw [List.foldl_cons,ih]
    by_cases same : a.1 = i <;> simp [events,focus,applyAt,same]

-- Even different peer schedules give exactly the same saved state.
@[coder_level 2] theorem noninterference (i : Nat) (xs ys : List Attempt) (s t : Store)
    (same : s i = t i) (localEvents : events p i xs = events p i ys) :
    xs.foldl (applyAt p) s i = ys.foldl (applyAt p) t i := by
  rw [project,project,same,localEvents]

@[coder_invariant, coder_level 3] def Preserved (c : Session.Config) (a b : Saved) : Prop :=
  Consistent c b ∧ a.models <+: b.models ∧ a.state.goal.used ≤ b.state.goal.used ∧
  a.state.bill.cost + a.state.bill.extra ≤ b.state.bill.cost + b.state.bill.extra

-- Compare with any reachable prefix, not just the original handoff.
@[coder_level 4] theorem suffix {s : Store} (reach : Reachable (product p) s) (xs : List Attempt) (i : Nat) :
    Preserved (p i).job.config (s i) (xs.foldl (applyAt p) s i) := by
  rw [project]
  exact history _ _ _ ((safe p).reachable reach i)

@[coder_level 4] theorem preserved {s : Store} (reach : Reachable (product p) s) (i : Nat) :
    Preserved (p i).job.config (p i).saved (s i) := by
  obtain ⟨xs,rfl⟩ := (reachable_iff p s).mp reach
  exact suffix p (s := start p) (.start fun _ => rfl) xs i

-- A peer step frames the first owner, preserves both histories and, if it
-- sends, uses a permitted key the first owner cannot post even in the same run.
@[coder_level 4] theorem two_owners {s t : Store} {i j : Nat} {e : Restart} (distinct : i ≠ j)
    (reach : Reachable (product p) s) (step : (product p).step s (j,e) t) :
    t i = s i ∧ Preserved (p i).job.config (p i).saved (t i) ∧
    Preserved (p j).job.config (p j).saved (t j) ∧
    (t j = s j ∨
      let c := {(p j).job.config with run := e.run, cap := e.cap}
      let before := reset c (s j)
      let id := Session.fresh c before
      Session.Permit c before (.send id) ∧
      ∀ run waiting reply, Session.step {(p i).job.config with run} waiting (.post id reply) = none) := by
  have next := Reachable.next reach step
  refine ⟨step.2 i distinct,preserved p next i,preserved p next j,?_⟩
  rcases (safe p).dispatch reach step with denied | sent
  · exact .inl (Eq.trans step.1 denied)
  · refine .inr ⟨sent,fun run waiting reply => Session.foreign_post _ _ _ _ (.inr ?_)⟩
    change (p j).job.config.owner ≠ (p i).job.config.owner
    rw [(p i).owner,(p j).owner]
    exact Ne.symm distinct

-- One owner's capped denial stutters on the entire product. In particular
-- it cannot spend the other owner's tickets or append to either journal.
@[coder_level 4] theorem capped_denial {s : Store} (reach : Reachable (product p) s) (i : Nat)
    (unknown : (p i).job.receipt.charge = none) (e : Restart) (limit : Nat)
    (cap : e.cap = some limit) :
    let c := {(p i).job.config with run := e.run, cap := e.cap}
    Session.spent (s i).state = none ∧ Session.ticket c (reset c (s i)) = none ∧
    Session.nativeTicket c (reset c (s i)) = none ∧
    ∀ t, (product p).step s (i,e) t ↔ t = s := by
  have denial : Session.spent (s i).state = none ∧ restart (p i).job.config (s i) e = s i := by
    obtain ⟨xs,rfl⟩ := (reachable_iff p s).mp reach
    rw [project]
    exact capped_after_recovery _ _ _ _ _ (p i).reach (p i).owed unknown e limit cap
  intro c
  have stop : Spending.policy c.cap (Session.spent (reset c (s i))) ≠ .allow := by
    rw [(retained c (s i)).2.2.2.2.1,denial.1]
    simp [c,cap,Spending.policy,Spending.rules,Spending.Pattern.test]
  refine ⟨denial.1,Session.blocked _ _ (.inr (.inr (.inr (.inr (.inr stop))))),?_,?_⟩
  · simp [Session.nativeTicket,SigilGoal.allowed,Session.gate,stop]
  intro t
  constructor
  · rintro ⟨hit,frame⟩
    funext j
    by_cases same : j = i
    · subst j; exact Eq.trans hit denial.2
    · exact frame j same
  · rintro rfl; exact ⟨denial.2.symm,fun _ _ => rfl⟩

-- Owner 17 is Recovery.fixture. The peer shares its run number, visit
-- serial and billing stamp, but has a priced receipt on its own storage.
open Session in
@[coder_level 3] def sampleJob (i : Nat) : Recovery.Job :=
  let c := {fixture 100 with owner := i}
  let s := initial c
  {Recovery.fixture with
    config := c, source := dispatched s ⟨63,[fresh c s]⟩
    receipt := if i = 17 then measured .complete else billed .pause 1}

@[coder_level 3] def sample : Profile := fun i =>
  { job := sampleJob i
    cut := if i = 17 then .recorded else .debited
    prior := [], model := 0, owner := rfl, owed := rfl, matched := rfl
    reach := by
      let c := (sampleJob i).config
      let s := Session.initial c
      have init : Reachable (Session.machine c) s :=
        .start ⟨rfl,by simp [Session.Admissible,c,sampleJob,Session.fixture,Option.mem_def]⟩
      refine .next (e := .send (Session.fresh c s)) init ?_
      simp [Session.machine,Session.step]
      refine ⟨rfl,⟨63,[Session.fresh c s]⟩,?_,rfl⟩
      simp [Session.ticket,Sigil.claim,Sigil.ready,s,c,sampleJob,Session.fixture,Session.initial]
      rfl }

@[coder_level 0] def capped (run : Nat) : Restart :=
  ⟨true,1,run,some 1000000000,billed .pause 2⟩

@[coder_level 0] def schedule : List Attempt :=
  [(17,capped 43),(18,capped 43),
   (17,{capped 44 with graph := false, cap := none, model := 2}),
   (18,{capped 44 with model := 3}),(17,capped 45)]

-- Both owners do real work. Even after a priced uncapped reply, only the
-- unpriced owner stutters on the final probe; a blanket denial is wrong.
@[coder_level 4] theorem witnesses :
    let t := schedule.foldl (applyAt sample) (start sample)
    Reachable (product sample) t ∧ (sample 17).job = Recovery.fixture ∧
    (t 17).models = [0,2] ∧ (t 18).models = [0,1,3] ∧
    Session.spent (t 17).state = none ∧ Session.spent (t 18).state = some 50000000 ∧
    (product sample).step t (17,capped 46) t ∧ ¬ (product sample).step t (18,capped 46) t := by
  intro t
  have reach : Reachable (product sample) t := (reachable_iff sample _).mpr ⟨schedule,rfl⟩
  have deny := capped_denial sample reach 17 rfl (capped 46) 1000000000 rfl
  refine ⟨reach,rfl,rfl,rfl,deny.1,by decide,(deny.2.2.2 t).mpr rfl,?_⟩
  intro wrong
  have bad : [0,1,3] = [0,1,3,1] := congrArg Saved.models wrong.1
  contradiction

end Coder.System.RestartIsolation

namespace Coder.System.RestartIsolation

-- The HTTP fixtures keep a single controller and model. Observe both owners
-- after recovery and after every attempt, including every denied attempt.
@[coder_level 0] def observed (graph : Bool) : List Attempt :=
  schedule.map fun (i,e) => (i,{e with graph, model := 0})

@[coder_level 4] def row (graph : Bool) : List Nat :=
  let states := (observed graph).scanl (applyAt sample) (start sample)
  graph.toNat :: states.flatMap fun s => Handoff.snapshot (s 17) ++ Handoff.snapshot (s 18)

end Coder.System.RestartIsolation

@[coder_level 4] def Coder.restartIsolation := [false,true].map System.RestartIsolation.row
