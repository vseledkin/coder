import Coder.System.Levels
import Coder.Startup

/- A local session or standalone task has been selected and locked. Check
   optional artifacts before loading state. Missing files are normal in older
   sessions. An append must never modify an inode shared with another file. -/
namespace Coder.SessionFiles

@[coder_level 0] inductive Shape | absent | regular | directory | link | pipe | alias
  deriving DecidableEq

@[coder_level 0] inductive Role | folder | input | log
  deriving DecidableEq

@[coder_level 0] def role (path : String) : Role :=
  if [".state", "log", "log/outputs"].contains path then .folder
  else if ["log/journal.jsonl", "log/harness.log"].contains path then .log
  else .input

def safe (r : Role) : Shape → Bool
  | .absent => true
  | .regular => r != .folder
  | .directory => r == .folder
  | .alias => r == .input
  | .link | .pipe => false

@[coder_level 0] abbrev Layout := List (String × Shape)

def admit (files : Layout) := Startup.openTask false (files.all fun (p,s) => safe (role p) s)

theorem reject (files : Layout) (p : String) (s : Shape)
    (present : (p, s) ∈ files) (unsafeEntry : safe (role p) s = false) :
    admit files = .invalid := by
  have bad : (files.all fun (n,k) => safe (role n) k) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have yes := List.all_eq_true.mp h (p,s) present
    simp [unsafeEntry] at yes
  simp [admit, Startup.openTask, bad]

theorem reject_redirects (r : Role) : safe r .link = false ∧ safe r .pipe = false := by
  exact ⟨rfl, rfl⟩

theorem append_private (s : Shape) :
    safe .log s = true ↔ s = .regular ∨ s = .absent := by
  cases s <;> decide

@[coder_level 0] structure Effects where
  admitted : Bool
  request : Bool
  branch : Bool
  changed : Bool
  diagnostic : Bool
  deriving DecidableEq

@[coder_level 3] def reopen (files : Layout) (fork : Bool) : Effects :=
  let result := admit files
  let accepted := result == .accepted
  let disk := Startup.commit ⟨false, false⟩ (!fork) result
  ⟨accepted, accepted && !fork, accepted && fork, disk.data, !fork && disk.diagnostic⟩

@[coder_level 3] theorem refusal (files : Layout) (fork : Bool) (invalid : admit files = .invalid) :
    reopen files fork = ⟨false,false,false,false,!fork⟩ := by
  simp [reopen, invalid, Startup.commit]

@[coder_level 3] theorem parent_unchanged (files : Layout) : (reopen files true).changed = false := by
  unfold reopen
  cases admit files <;> rfl

@[coder_level 0] def casesToRun : Layout := [
  ("log", .link), ("log/journal.jsonl", .link), ("prompt.md", .link),
  ("log/outputs", .link), ("task.md", .link), ("log/journal.jsonl", .pipe),
  ("prompt.md", .pipe), ("transcript.json", .pipe), (".state/checkpoint.json", .pipe),
  (".state/pending.json", .link), (".state/transcript.last_good.json", .link),
  ("log/journal.jsonl", .alias), ("log", .absent), ("log/journal.jsonl", .regular)]

@[coder_level 3] def runs : List (List Nat) :=
  [false, true].flatMap fun fork =>
    casesToRun.zipIdx.map fun (entry,i) =>
      let e := reopen [entry] fork
      [fork.toNat, i, e.admitted.toNat, e.request.toNat, e.branch.toNat,
        e.changed.toNat, e.diagnostic.toNat] ++ entry.1.toList.map Char.toNat

end Coder.SessionFiles
