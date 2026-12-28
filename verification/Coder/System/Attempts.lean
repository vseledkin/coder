import Coder.System.Progress

/-! Ordered validation before dispatch. Rejection means no modeled transition,
not that an external operation was attempted and had no side effects. -/
namespace Coder.System.Attempts

variable {S E : Type} {m : Machine S E}

-- A deterministic decision procedure for the transition relation. Permission
-- is checked separately, not inferred from the proposed successor.
@[coder_level 1] structure Evaluator (m : Machine S E) where
  eval : S → E → Option S
  exactStep : ∀ s e t, eval s e = some t ↔ m.step s e t
  allowed : ∀ s e, Decidable (m.permitted s e)

@[coder_level 0] inductive Verdict | accepted | rejected deriving DecidableEq

@[coder_level 1] structure Observation (S E : Type) where
  before : S
  event : E
  verdict : Verdict
  after : S

@[coder_level 1] structure Trace (S E : Type) where
  state : S
  log : List (Observation S E)

@[coder_level 0] def select (v : Verdict) (log : List (Observation S E)) : List E :=
  log.filterMap fun o => if o.verdict = v then some o.event else none

variable (d : Evaluator m)

@[coder_level 1] def check (s : S) (e : E) : Observation S E :=
  letI := d.allowed s e
  if m.permitted s e then
    match d.eval s e with
    | some t => ⟨s,e,.accepted,t⟩
    | none => ⟨s,e,.rejected,s⟩
  else ⟨s,e,.rejected,s⟩

@[coder_level 1] def run (s : S) : List E → Trace S E
  | [] => ⟨s,[]⟩
  | e :: es =>
    let o := check d s e
    let tail := run o.after es
    ⟨tail.state,o :: tail.log⟩

-- Even without Safe or a reachable start, the validator never accepts on
-- post-state permission, and a failed check cannot update modeled state.
@[coder_level 1] theorem decision (s : S) (e : E) :
    let o := check d s e
    o.before = s ∧ o.event = e ∧
    (o.verdict = .accepted → m.permitted s e ∧ m.step s e o.after) ∧
    (o.verdict = .rejected → o.after = s) := by
  unfold check
  split
  · rename_i allowed
    cases hit : d.eval s e with
    | none => simp
    | some t => exact ⟨rfl,rfl,fun _ => ⟨allowed,(d.exactStep _ _ _).mp hit⟩,by simp⟩
  · simp

@[coder_level 1] theorem ordered (s : S) (es : List E) :
    (run d s es).log.map Observation.event = es := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    simp [run,ih,(decision d s e).2.1]

@[coder_level 1] theorem append (s : S) (xs ys : List E) :
    let a := run d s xs
    let b := run d a.state ys
    run d s (xs ++ ys) = ⟨b.state,a.log ++ b.log⟩ := by
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih => simp [run,ih]

-- Index by the proposal prefix, not by the number of accepted events.
-- The pre-state is the result of evaluating exactly that prefix.
@[coder_level 2] theorem position (s : S) (xs : List E) (e : E) (ys : List E) :
    let a := run d s xs
    let o := check d a.state e
    (run d s (xs ++ e :: ys)).log[xs.length]? = some o ∧ o.before = a.state ∧ o.event = e ∧
    (o.verdict = .accepted → m.permitted a.state e ∧ m.step a.state e o.after) ∧
    (o.verdict = .rejected → o.after = a.state) := by
  have len : (run d s xs).log.length = xs.length := by
    simpa using congrArg List.length (ordered d s xs)
  refine ⟨?_,decision d _ _⟩
  rw [append]
  simp [run,len]

-- Safety supplies the *pre-state* permission for every real step. Thus the
-- explicit guard neither invents transitions nor masks any legal successor.
@[coder_level 2] theorem checked (safe : Safe m) {s : S} (reach : Reachable m s) (e : E) :
    check d s e = match d.eval s e with
      | some t => ⟨s,e,.accepted,t⟩
      | none => ⟨s,e,.rejected,s⟩ := by
  unfold check
  cases hit : d.eval s e with
  | none => simp
  | some t => simp [safe.dispatch reach ((d.exactStep s e t).mp hit)]

@[coder_invariant, coder_level 2] def Sound (m : Machine S E) (o : Observation S E) : Prop :=
  Reachable m o.before ∧ m.valid o.before ∧ Reachable m o.after ∧ m.valid o.after ∧
  match o.verdict with
  | .accepted => m.permitted o.before o.event ∧ m.step o.before o.event o.after
  | .rejected => o.after = o.before ∧ ∀ t, ¬ m.step o.before o.event t

@[coder_level 2] theorem sound (safe : Safe m) {s : S} (reach : Reachable m s) (e : E) :
    Sound m (check d s e) := by
  rw [checked d safe reach]
  have valid := safe.reachable reach
  cases hit : d.eval s e with
  | some t =>
    have step := (d.exactStep s e t).mp hit
    have next := Reachable.next reach step
    exact ⟨reach,valid,next,safe.reachable next,safe.dispatch reach step,step⟩
  | none =>
    refine ⟨reach,valid,reach,valid,rfl,fun t step => ?_⟩
    have bad := (d.exactStep s e t).mpr step
    simp [hit] at bad

-- Per-record validity alone would allow unrelated reachable states to be
-- spliced together. Require adjacency across the complete, unfiltered log.
@[coder_invariant, coder_level 1] def Linked (s : S) : List (Observation S E) → S → Prop
  | [], t => t = s
  | o :: os, t => o.before = s ∧ Linked o.after os t

@[coder_invariant, coder_level 2] structure Valid (m : Machine S E) (s : S) (a : Trace S E) : Prop where
  reach : Reachable m a.state
  valid : m.valid a.state
  linked : Linked s a.log a.state
  observations : ∀ o ∈ a.log, Sound m o
  execution : Execution m (fun e => [e]) s (select .accepted a.log) a.state

@[coder_level 2] theorem safety (safe : Safe m) {s : S} (reach : Reachable m s) (es : List E) :
    Valid m s (run d s es) := by
  induction es generalizing s with
  | nil => exact ⟨reach,safe.reachable reach,rfl,by simp [run],.nil⟩
  | cons e es ih =>
    have head := sound d safe reach e
    have tail := ih head.2.2.1
    refine ⟨tail.reach,tail.valid,⟨(decision d s e).1,tail.linked⟩,?_,?_⟩
    · intro o mem
      rcases List.mem_cons.mp mem with rfl | later
      · exact head
      · exact tail.observations _ later
    · have rest := tail.execution
      rw [run,checked d safe reach]
      rw [checked d safe reach] at rest
      cases hit : d.eval s e with
      | none => rw [hit] at rest; exact rest
      | some t =>
        rw [hit] at rest
        exact .cons (e := e) ((d.exactStep s e t).mp hit) rest

-- Every prefix is independently safe and has the exact log prefix in the
-- complete run, including repetitions of a rejected proposal.
@[coder_level 2] theorem prefixes (safe : Safe m) {s : S} (reach : Reachable m s) {xs es : List E}
    (part : xs <+: es) :
    Valid m s (run d s xs) ∧ (run d s xs).log <+: (run d s es).log ∧
    select .rejected (run d s xs).log <+: select .rejected (run d s es).log := by
  obtain ⟨ys,rfl⟩ := part
  rw [append]
  exact ⟨safety d safe reach _,⟨_,rfl⟩,by simp [select,List.filterMap_append]⟩

-- A denied observation stays at its original position. The suffix starts
-- from the same pre-state and cannot erase the denial from either log.
@[coder_level 2] theorem rejection (safe : Safe m) {s : S} (reach : Reachable m s)
    (xs : List E) (e : E) (ys : List E) (noStep : ∀ t, ¬ m.step (run d s xs).state e t) :
    let a := run d s xs
    let b := run d a.state ys
    let full := run d s (xs ++ e :: ys)
    full = ⟨b.state,a.log ++ ⟨a.state,e,.rejected,a.state⟩ :: b.log⟩ ∧
      select .rejected full.log = select .rejected a.log ++ e :: select .rejected b.log := by
  have pre := (safety d safe reach xs).reach
  have miss : d.eval (run d s xs).state e = none := by
    cases h : d.eval (run d s xs).state e with
    | none => rfl
    | some t => exact False.elim (noStep t ((d.exactStep _ _ _).mp h))
  rw [append]
  simp [run,checked d safe pre,miss,select,List.filterMap_append]

-- A proposal forbidden by the pre-state cannot even begin a modeled step.
@[coder_level 2] theorem forbidden (safe : Safe m) {s : S} (reach : Reachable m s)
    (xs : List E) (e : E) (ys : List E) (deny : ¬ m.permitted (run d s xs).state e) :
    let a := run d s xs
    let b := run d a.state ys
    run d s (xs ++ e :: ys) = ⟨b.state,a.log ++ ⟨a.state,e,.rejected,a.state⟩ :: b.log⟩ :=
  (rejection d safe reach xs e ys fun _ h =>
    deny (safe.dispatch (safety d safe reach xs).reach h)).1

section Foreground
open Session
variable (c : Config)

@[coder_level 2] def session : Evaluator (machine c) where
  eval := step c
  exactStep := fun _ _ _ => Iff.rfl
  allowed := by
    intro s e
    change Decidable (Permit c s e)
    cases e <;> simp only [Permit] <;> infer_instance

theorem agrees {s : State} (reach : Reachable (machine c) s) (es : List Event) :
    let a := run (session c) s es
    a.state = es.foldl (Progress.attempt c) s ∧
    (select .accepted a.log).countP Progress.productive = Progress.count c s es := by
  induction es generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons e es ih =>
    rw [run,checked (session c) (safe c) reach]
    rw [show (session c).eval s e = step c s e from rfl,List.foldl_cons,Progress.count]
    cases hit : step c s e with
    | none => simpa [Progress.attempt,hit,select] using ih reach
    | some t =>
      have next : Reachable (machine c) t := .next reach (show (machine c).step s e t from hit)
      obtain ⟨state,total⟩ := ih next
      cases h : Progress.productive e <;>
        simp [Progress.attempt,hit,select,state,h] at total ⊢ <;> omega

theorem progress {s : State} (reach : Reachable (machine c) s) (es : List Event) :
    let a := run (session c) s es
    let work := (select .accepted a.log).countP Progress.productive
    Valid (machine c) s a ∧ Progress.fuel a.state + work = Progress.fuel s ∧ work ≤ 2 * c.limit := by
  refine ⟨safety _ (safe c) reach es,?_⟩
  obtain ⟨state,total⟩ := agrees c reach es
  rw [state,total]
  exact Progress.attempts c reach es

-- The second enqueue is an accepted stutter. The matching post consumes
-- the pending visit, so its duplicate fails. The next send uses a fresh
-- key but is forbidden by the queued input, with room in both budgets.
@[coder_level 4] theorem witnesses :
    let cfg := fixture 100
    let s := initial cfg
    let id := fresh cfg s
    let waiting := dispatched s ⟨63,[id]⟩
    let queued := {waiting with queued := true}
    let r := measured .progress
    let done := posted cfg queued r
    let ask := Event.send id
    let post := Event.post id r
    let again := Event.send (fresh cfg done)
    let a := run (session cfg) s [ask,.enqueue,.enqueue,post,post,again]
    Reachable (machine cfg) s ∧ Valid (machine cfg) s a ∧
    a = ⟨done,[⟨s,ask,.accepted,waiting⟩,⟨waiting,.enqueue,.accepted,queued⟩,
      ⟨queued,.enqueue,.accepted,queued⟩,⟨queued,post,.accepted,done⟩,
      ⟨done,post,.rejected,done⟩,⟨done,again,.rejected,done⟩]⟩ ∧
    select .accepted a.log = [ask,.enqueue,.enqueue,post] ∧ select .rejected a.log = [post,again] ∧
    a.state.bill.calls = 1 ∧ a.state.goal.used = 27 ∧ a.state.goal.status = .active ∧
    ¬ Permit cfg done post ∧ ¬ Permit cfg done again := by
  intro cfg s id waiting queued r done ask post again a
  have reach : Reachable (machine cfg) s :=
    .start ⟨rfl,by simp [Admissible,cfg,fixture,Option.mem_def]⟩
  have log : a = ⟨done,[⟨s,ask,.accepted,waiting⟩,⟨waiting,.enqueue,.accepted,queued⟩,
      ⟨queued,.enqueue,.accepted,queued⟩,⟨queued,post,.accepted,done⟩,
      ⟨done,post,.rejected,done⟩,⟨done,again,.rejected,done⟩]⟩ := by
    have askOK : check (session cfg) s ask = ⟨s,ask,.accepted,waiting⟩ := rfl
    have input : check (session cfg) waiting .enqueue = ⟨waiting,.enqueue,.accepted,queued⟩ := rfl
    have repeated : check (session cfg) queued .enqueue = ⟨queued,.enqueue,.accepted,queued⟩ := rfl
    have postOK : check (session cfg) queued post = ⟨queued,post,.accepted,done⟩ := rfl
    have dup : check (session cfg) done post = ⟨done,post,.rejected,done⟩ := rfl
    have stop : check (session cfg) done again = ⟨done,again,.rejected,done⟩ := rfl
    simp only [a,run,askOK,input,repeated,postOK,dup,stop]
  refine ⟨reach,safety _ (safe cfg) reach _,log,?_⟩
  rw [log]
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_,?_⟩
  · intro permit
    have bad : false = true := permit.1
    contradiction
  · intro permit
    have bad : true = false := permit.2.2.2.2.2.2.1
    contradiction

end Foreground
end Coder.System.Attempts
