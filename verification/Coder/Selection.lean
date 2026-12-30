import Coder.System.Levels
/- An explicit session prefix addresses on-disk directories, including
   directories whose metadata can no longer be read. -/
namespace Coder.Selection

@[coder_level 0] structure Entry where
  name : String
  metadata : Option String
  directory : Bool := true
  deriving DecidableEq

@[coder_level 0] inductive Check | starts | directory
@[coder_level 0] def checks := [Check.starts, .directory]

@[coder_level 0] def Check.test (key : String) (e : Entry) : Check → Bool
  | .starts => key.toList.isPrefixOf e.name.toList
  | .directory => e.directory

def matchesKey (key : String) (e : Entry) := checks.all (Check.test key e)

/-- The streaming scan stops at the second match, before loading either ID. -/
def scan (key : String) (seen : Option Entry) : List Entry → Option Entry
  | [] => seen
  | e :: rest =>
    if matchesKey key e then
      if seen.isNone then scan key (some e) rest else none
    else scan key seen rest

theorem seen_one (key : String) (e : Entry) (xs : List Entry) :
    scan key (some e) xs =
      if xs.filter (matchesKey key) = [] then some e else none := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : matchesKey key x <;> simp [scan, List.filter, h, ih]

theorem unique (key : String) (xs : List Entry) (e : Entry) :
    scan key none xs = some e ↔ xs.filter (matchesKey key) = [e] := by
  induction xs with
  | nil => simp [scan]
  | cons x xs ih =>
    cases h : matchesKey key x <;> simp [scan, List.filter, h, ih, seen_one]
    exact and_comm

/-- The caller supplies the result of Rust's Unicode blank check. -/
def select (blank : Bool) (key : String) (xs : List Entry) : Option Entry :=
  if blank then none else
    (scan key none xs).filter fun e => e.metadata == some e.name

theorem select_iff (blank : Bool) (key : String) (xs : List Entry) (e : Entry) :
    select blank key xs = some e ↔ blank = false ∧
      xs.filter (matchesKey key) = [e] ∧ e.metadata = some e.name := by
  cases blank <;> simp [select, Option.filter_eq_some_iff, unique]

theorem ambiguous (key : String) (a b : Entry) (xs rest : List Entry)
    (h : xs.filter (matchesKey key) = a :: b :: rest) :
    select false key xs = none := by
  cases hs : select false key xs with
  | none => rfl
  | some e => have := (select_iff _ _ _ _).mp hs; simp [h] at this

def remove (confirmed blank : Bool) (key : String) (xs : List Entry) :=
  if confirmed then select blank key xs else none

theorem remove_iff (confirmed blank : Bool) (key : String) (xs : List Entry) (e : Entry) :
    remove confirmed blank key xs = some e ↔ confirmed = true ∧ blank = false ∧
      xs.filter (matchesKey key) = [e] ∧ e.metadata = some e.name := by
  cases confirmed <;> simp [remove, select_iff]

def removals : List (List Nat) :=
  let first : Entry := {name := "shared-first", metadata := some "shared-first"}
  let second : Entry := {name := "shared-second", metadata := some "shared-second"}
  let damaged := {second with metadata := none}
  let mismatch := {second with metadata := first.metadata}
  let cases := [
    ("", true, true, [first]), (" ", true, true, [first]),
    ("absent", false, true, [first]), ("shared", false, false, [first]),
    ("shared", false, true, [first]), ("shared", false, true, [first, second]),
    ("shared", false, true, [first, damaged]), (second.name, false, true, [first, damaged]),
    (second.name, false, true, [first, mismatch]), (first.name, false, true, [first, damaged])]
  cases.zipIdx.map fun ((key, blank, confirmed, xs), i) =>
    let result := remove confirmed blank key xs
    let moved := result == some first
    [i, result.isSome.toNat, (!moved).toNat, moved.toNat, (!moved).toNat]

@[coder_level 0] inductive Format | markdown | html | json deriving DecidableEq

def format (flag : Option Format) (extension : Format) := flag.getD extension

theorem override_extension (flag ext : Format) : format (some flag) ext = flag := rfl

/-- A rendered result becomes visible only if the destination is free. -/
def publish {α : Type} (existing rendered : Option α) := existing.orElse (fun _ => rendered)

theorem preserve {α : Type} (old : α) (rendered : Option α) :
    publish (some old) rendered = some old := rfl

theorem failed_render {α : Type} (old : Option α) : publish old none = old := by
  cases old <;> rfl

theorem retry {α : Type} (output : α) :
    publish (publish none none) (some output) = some output := rfl

def exports : List (List Nat) :=
  let cases : List (Option Format × Format) := [
    (some .html, .json), (some .json, .html), (none, .html),
    (none, .markdown), (some .json, .markdown), (some .html, .markdown)]
  let formats := cases.zipIdx.map fun ((flag, ext), i) =>
    [i, match format flag ext with | .markdown => 0 | .html => 1 | .json => 2]
  let failed : Option String := publish none none
  let retried := publish failed (some "transcript")
  let kept := publish (some "keep") (some "transcript")
  formats ++ [[6,failed.isSome.toNat],[7,retried.isSome.toNat],[8,(kept == some "keep").toNat]]

@[coder_level 0] def Check.rust : Check → String
  | .starts => "entry\n            .file_name()\n            .as_encoded_bytes()\n            .starts_with(prefix.as_bytes())"
  | .directory => "entry.file_type()?.is_dir()"

@[coder_level 0] def source :=
  r#"//! Resolve explicit session IDs before reading potentially damaged metadata.

// Rust guideline compliant 2026-08-12

use super::{Record, Store};
use anyhow::{Context, Result, ensure};
use std::fs;

pub(super) fn select(
    store: &Store,
    prefix: &str,
    load: fn(&Store) -> Result<Record>,
) -> Result<Record> {
    ensure!(!prefix.trim().is_empty(), "Supply a nonempty session ID");
    let root = store.sessions()?;
    ensure!(root.is_dir(), "No session with that ID");
    let mut selected = None;
    for entry in fs::read_dir(root)? {
        let entry = entry?;
        if "# ++
  String.intercalate "\n            && " (checks.map Check.rust) ++ r#"
        {
            ensure!(
                selected.is_none(),
                "Ambiguous session ID. Supply more characters."
            );
            selected = Some(entry);
        }
    }
    let entry = selected.context("No session with that ID")?;
    let record = load(&Store(entry.path()))?;
    ensure!(
        entry.file_name() == record.id.as_str(),
        "Session ID mismatch"
    );
    Ok(record)
}
"#

end Coder.Selection
