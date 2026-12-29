import Coder.System.LeasedMail

/-! Drawing and accepting a key need not be adjacent. Policy for the terminal
stop channel: never turn a stop against a painted run into an idle draft, or
bind a stop to an active run which replaced the one last painted. The absence
of both keys leaves ordinary idle commands to their own lease policy. -/
namespace Coder.System.PaintGuard
open Lifecycle AccountedGoal

@[coder_level 2] structure State where
  driver : LeasedMail.State
  painted : Option Goal.Token := none

@[coder_level 2] inductive Event where
  | draw
  | input (a : LeasedMail.Action)

@[coder_level 2] def start (i : Nat) : State := ⟨LeasedMail.start i, none⟩

@[coder_level 2] def target (d : LeasedMail.State) : Option Goal.Token :=
  (GoalMailbox.put d.box (.key (some .pause))).map Goal.Packet.key

@[coder_level 2] def reject (s : State) : Event → Bool
  | .input (.key (some _)) => decide (s.painted ≠ target s.driver)
  | _ => false

@[coder_level 2] def allow (s : State) (e : Event) : Option LeasedMail.Action :=
  match e with
  | .draw => none
  | .input a => if reject s e then none else some a

@[coder_level 3] def step (s : State) (e : Event) : State :=
  match e with
  | .draw => {s with painted := target s.driver}
  | .input a => if reject s e then s else {s with driver := LeasedMail.step s.driver a}

@[coder_level 3] def run (s : State) (xs : List Event) := xs.foldl step s

@[coder_level 3] def stream (s : State) : List Event → List LeasedMail.Action
  | [] => []
  | e :: es => (allow s e).toList ++ stream (step s e) es

@[coder_level 3] theorem project (s : State) (xs : List Event) :
    (run s xs).driver = LeasedMail.run s.driver (stream s xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons e es ih =>
    change (run (step s e) es).driver = _
    rw [ih,stream]
    cases e with
    | draw => rfl
    | input a =>
      simp only [LeasedMail.run,List.foldl_append,step,allow]
      cases reject s (.input a) <;> rfl

@[coder_level 2] theorem changed (s : State) (v : BusyGoal.Verb)
    (h : s.painted ≠ target s.driver) :
    let e := Event.input (.key (some v))
    reject s e ∧ allow s e = none ∧ step s e = s := by
  simp [reject,allow,step,h]

@[coder_level 2] theorem captured (d : LeasedMail.State) (v : BusyGoal.Verb) (p : Goal.Packet)
    (hit : GoalMailbox.put d.box (.key (some v)) = some p) :
    target d = some p.key := by
  cases eq : d.box.shown with
  | none => simp [GoalMailbox.put,eq] at hit
  | some w =>
    have hold : Goal.capture w v = some p := by simpa [GoalMailbox.put,eq] using hit
    obtain ⟨active,slot,_⟩ := Goal.enter hold
    have live : w.book.localState.goal.any (·.status == .active) = true := active
    have split := BusyGoal.defer (Goal.panel w) .pause rfl rfl
    simp only [target,GoalMailbox.put,eq,Option.bind_some,Goal.capture,split,slot]
    simp [Goal.panel,Goal.sample,live]

@[coder_level 3] theorem last_draw (s : State) (xs : List Event) (k : Goal.Token)
    (shown : (run s xs).painted = some k) :
    s.painted = some k ∧ .draw ∉ xs ∨ ∃ pre gap, xs = pre ++ .draw :: gap ∧ .draw ∉ gap ∧
      target (run s pre).driver = some k := by
  induction xs generalizing s with
  | nil => exact .inl ⟨shown,by simp⟩
  | cons e es ih =>
    rcases ih (step s e) shown with ⟨prev,free⟩ | ⟨pre,gap,eq,free,tag⟩
    · cases e with
      | draw => exact .inr ⟨[],es,rfl,free,prev⟩
      | input a =>
        refine .inl ⟨?_,by simp [free]⟩
        simp only [step] at prev
        split at prev <;> exact prev
    · exact .inr ⟨e :: pre,gap,by rw [eq]; rfl,free,tag⟩

@[coder_level 3] theorem consent (i : Nat) (xs : List Event) (v : BusyGoal.Verb) (p : Goal.Packet)
    (ok : reject (run (start i) xs) (.input (.key (some v))) = false)
    (hit : GoalMailbox.put (run (start i) xs).driver.box (.key (some v)) = some p) :
    let s := run (start i) xs
    ∃ pre gap, xs = pre ++ .draw :: gap ∧ .draw ∉ gap ∧
      target (run (start i) pre).driver = some p.key ∧
      (step s (.input (.key (some v)))).driver.box.mail = s.driver.box.mail ++ [p] := by
  intro s
  have eq : s.painted = target s.driver := by simpa [reject] using ok
  rcases last_draw (start i) xs p.key (eq.trans (captured s.driver v p hit)) with ⟨old,_⟩ | ⟨pre,gap,h,n,t⟩
  · contradiction
  refine ⟨pre,gap,h,n,t,?_⟩
  change reject s (.input (.key (some v))) = false at ok
  change GoalMailbox.put s.driver.box (.key (some v)) = some p at hit
  simp [step,ok,LeasedMail.step,LeasedMail.offer,GoalMailbox.step,hit]

end Coder.System.PaintGuard
