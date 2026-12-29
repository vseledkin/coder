import Coder.System.Levels
/-! Numeric semantics after parsing. Each layer resolves its own aliases before
merging with the next layer. A modern value masks even an invalid old alias.
The Rust probe separately exercises the concrete grammar and serialization. -/
namespace Coder.ConfigMigration

structure Layer where
  seconds : Option Nat := none
  millis : Option Nat := none
  retries : Option Nat := none
  attempts : Option Nat := none
  enabled : Option Bool := none
  ttl : Option Nat := none

structure Settings where
  millis : Nat := 30000
  attempts : Nat := 3
  enabled : Bool := true
  ttl : Nat := 300
  deriving DecidableEq

def applyLayer (s : Settings) (l : Layer) : Settings :=
  ⟨l.millis.getD (l.seconds.map (· * 1000) |>.getD s.millis),
   l.attempts.getD (l.retries.map (· + 1) |>.getD s.attempts),
   l.enabled.getD s.enabled, l.ttl.getD s.ttl⟩

@[coder_level 0] def valid (s : Settings) := decide (1 ≤ s.millis ∧ s.millis ≤ 86400000 ∧
    1 ≤ s.attempts ∧ s.attempts ≤ 10 ∧ 1 ≤ s.ttl ∧ s.ttl ≤ 86400)

@[coder_level 2] def migrate (base overlay : Layer) : Option Settings :=
  let b := applyLayer {} base
  let m := applyLayer b overlay
  if valid b && valid m then some m else none

@[coder_level 0] def canonical (s : Settings) : Layer :=
  {millis := some s.millis, attempts := some s.attempts, enabled := some s.enabled, ttl := some s.ttl}

@[coder_level 2] theorem stable (s : Settings) (h : valid s) : migrate (canonical s) {} = some s := by
  have e : applyLayer {} (canonical s) = s := rfl
  have f : applyLayer s {} = s := rfl
  simp [migrate, e, f, h]

@[coder_level 2] theorem idempotent (b o : Layer) (s : Settings) (h : migrate b o = some s) :
    migrate (canonical s) {} = some s := by
  apply stable
  simp only [migrate] at h
  split at h <;> simp_all

theorem modern (s : Settings) (l : Layer) (n : Nat) :
    (applyLayer s {l with millis := some n}).millis = n := rfl

theorem override (s : Settings) (n : Nat) :
    (applyLayer s {seconds := some n}).millis = n * 1000 := rfl

@[coder_level 2] theorem reject_invalid_base (b o : Layer) (h : valid (applyLayer {} b) = false) :
    migrate b o = none := by simp [migrate,h]

-- The coordinator allocates the same nontransferable turn cap to each prompt.
@[coder_level 0] def budget (total count : Nat) := total / count

@[coder_level 0] theorem bounded (total count : Nat) : budget total count * count ≤ total := by
  exact Nat.div_mul_le_self total count

@[coder_level 2] def row (b : Layer) (o : Layer := {}) :=
  match migrate b o with
  | none => []
  | some s => [s.millis,s.attempts,s.enabled.toNat,s.ttl]

@[coder_level 2] def observations :=
  [row {seconds := some 7}, row {retries := some 4},
   row {seconds := some 4, millis := some 25}, row {millis := some 800} {millis := some 3000},
   row {enabled := some false, ttl := some 91}, row {millis := some 86400000},
   row {attempts := some 11}, row {ttl := some 9} {enabled := some true},
   row {}, row {retries := some 9}, row {retries := some 10}, row {seconds := some 0},
   row {seconds := some 86401}, row {ttl := some 0}, row {ttl := some 86401},
   row {millis := some 0} {millis := some 5},
   row {retries := some 99, attempts := some 2},
   row {enabled := some false, ttl := some 75} {enabled := some true, retries := some 0},
   row {seconds := some 1, retries := some 2} {millis := some 9, attempts := some 10},
   row {millis := some 1, attempts := some 1, ttl := some 86400},
   row {ttl := some 9} {enabled := some false}]
end Coder.ConfigMigration

@[coder_level 2] def Coder.configMigration := Coder.ConfigMigration.observations
@[coder_level 0] def Coder.milestoneBudget := [0,1,4,5,9,10,30,50,69,70].flatMap fun t =>
  [1,5].map fun n => [t,n,Coder.ConfigMigration.budget t n]

namespace Coder.ConfigMigration

-- A correct final file cannot substitute for a missing or rejected handoff.
def accepted (required : Nat) (checks : List Bool) :=
  checks.length == required && checks.all id

theorem checkpoints (required : Nat) (checks : List Bool) (h : accepted required checks) :
    checks.length = required ∧ ∀ x ∈ checks, x = true := by
  simpa [accepted] using h

def grades :=
  let flags := [false,true]
  let variants := flags.flatMap fun a => flags.flatMap fun b => flags.flatMap fun c =>
    flags.map fun d => [a,b,c,d]
  (variants ++ [[],[true,true,true],[true,true,true,true,true]]).map fun checks =>
    checks.map Bool.toNat ++ [(accepted 4 checks).toNat]
end Coder.ConfigMigration

def Coder.milestoneGrades := Coder.ConfigMigration.grades
