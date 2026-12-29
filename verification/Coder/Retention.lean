import Coder.System.Levels
/- Cleanup must distinguish an inactive artifact from a missing project.
   A failed filesystem probe does not establish absence. -/
namespace Coder.Retention

@[coder_level 0] abbrev Path := List Char
@[coder_level 0] abbrev ExistsAt := Path → Option Bool

@[coder_level 0] def decode (marker : Path) : Path :=
  match marker.reverse with
  | '\n' :: rest => rest.reverse
  | _ => marker

@[coder_level 0] theorem exact_path (name : Path) : decode (name ++ ['\n']) = name := by
  simp [decode]

@[coder_level 0] inductive Check | absolute | missing | legacy
@[coder_level 0] def conditions := [Check.absolute, .missing, .legacy]

def Check.test (fs : ExistsAt) (marker : Path) : Check → Bool
  | .absolute => (decode marker).head? == some '/'
  | .missing => fs (decode marker) == some false
  | .legacy => decode marker == marker || fs marker == some false

def stale (fs : ExistsAt) (marker : Path) := conditions.all (Check.test fs marker)

theorem missing_only (fs : ExistsAt) (marker : Path) (h : stale fs marker = true) :
    (decode marker).head? = some '/' ∧ fs (decode marker) = some false ∧
      fs marker = some false := by
  simp [stale, conditions, Check.test] at h
  obtain ⟨abs, missing, same | raw⟩ := h
  · exact ⟨abs, missing, same ▸ missing⟩
  · exact ⟨abs, missing, raw⟩

theorem preserve_live (fs : ExistsAt) (name : Path) (live : fs name ≠ some false) :
    stale fs (name ++ ['\n']) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  exact live (by simpa only [exact_path] using (missing_only _ _ h).2.1)

@[coder_level 0] inductive Lock | absent | available | held | unsafeFile
def allowed : Lock → Bool
  | .absent | .available => true
  | .held | .unsafeFile => false

@[coder_level 0] structure Decision where
  listed : Bool
  present : Bool
  deriving DecidableEq

def collect (present expired dry : Bool) (lock : Lock) : Decision :=
  let listed := present && expired && allowed lock
  ⟨listed, present && !(listed && !dry)⟩

theorem preview (present expired : Bool) (lock : Lock) :
    (collect present expired true lock).present = present ∧
    (collect present expired true lock).listed = (collect present expired false lock).listed := by
  simp [collect]

theorem protected_data (expired dry : Bool) (lock : Lock) (blocked : allowed lock = false) :
    collect true expired dry lock = ⟨false,true⟩ := by simp [collect, blocked]

@[coder_level 2] theorem release :
    let held := collect true true false .held
    collect held.present true false .available = ⟨true,false⟩ := by rfl

def trace (present active retained dry : Bool) :=
  collect present (!(active || retained)) dry .available

theorem protected_trace (active retained dry : Bool)
    (ref : active = true ∨ retained = true) :
    trace true active retained dry = ⟨false,true⟩ := by
  rcases ref with h | h <;> simp [trace, collect, h]

@[coder_level 2] theorem busy_trash (expired dry : Bool) :
    trace true false (collect true expired dry .held).present dry = ⟨false,true⟩ := by
  apply protected_trace
  right
  simp [collect, allowed]

@[coder_level 2] def locks :=
  let cases := (List.range 3).flatMap fun _ =>
    [false,true].flatMap fun expired =>
      [Lock.absent,.available,.held,.unsafeFile].map fun lock => (expired,lock)
  [false,true].flatMap fun released =>
    cases.zipIdx.map fun ((expired, lock),i) =>
      let present := !released || (collect true expired false lock).present
      let current := match lock with
        | .held => if released then Lock.available else .held
        | l => l
      let before := collect present expired true current
      let after := collect present expired false current
      [released.toNat, i, before.listed.toNat, after.listed.toNat, (!after.present).toNat]

def traces :=
  [0,1,2].flatMap fun stage =>
    [0,1,2].map fun id =>
      let wasPresent := stage != 2 || id != 2
      let retained := id == 1 && stage != 2
      let action := trace wasPresent (id == 0) retained (stage == 0)
      [stage,id,action.listed.toNat,action.present.toNat]

@[coder_level 2] def snapshot :=
  let cwd := "/project \t\n".toList
  let missing := stale (fun p => some (p == cwd)) (cwd ++ ['\n'])
  let before := collect true missing true .available
  let after := collect before.present missing false .available
  [[before.listed.toNat,after.listed.toNat,after.present.toNat]]

@[coder_level 0] def Check.rust : Check → String
  | .absolute => "path.is_absolute()"
  | .missing => "matches!(path.try_exists(), Ok(false))"
  | .legacy => "(work == marker || matches!(Path::new(marker).try_exists(), Ok(false)))"

@[coder_level 0] def source :=
  "//! Cleanup eligibility for snapshot repositories and session data.\n\n" ++
  "// Rust guideline compliant 2026-08-12\n\n" ++
  "use std::{fs, io, os::unix::fs::OpenOptionsExt, path::Path};\n\n" ++
  "/// Only the last newline belongs to the record, even when the name ends in one.\n" ++
  "pub(super) fn missing_workdir(marker: &str) -> bool {\n" ++
  "    let work = marker.strip_suffix('\\n').unwrap_or(marker);\n" ++
  "    let path = Path::new(work);\n    " ++
  String.intercalate "\n        && " (conditions.map Check.rust) ++ "\n}\n\n" ++
  "/// A missing lock is normal for a preview or an older trash entry. A busy\n" ++
  "/// or unreadable one must prevent both removal and a promise of removal.\n" ++
  "pub(super) fn guard(path: &Path, create: bool) -> io::Result<Option<fs::File>> {\n" ++
  "    let opened = fs::OpenOptions::new()\n        .read(true)\n" ++
  "        .write(create)\n        .create(create)\n        .mode(0o600)\n" ++
  "        .custom_flags(nix::libc::O_NOFOLLOW | nix::libc::O_NONBLOCK)\n" ++
  "        .open(path);\n    let file = match opened {\n" ++
  "        Err(e) if !create && e.kind() == io::ErrorKind::NotFound => return Ok(None),\n" ++
  "        other => other?,\n    };\n    if !file.metadata()?.is_file() {\n" ++
  "        return Err(io::ErrorKind::InvalidData.into());\n    }\n" ++
  "    file.try_lock()?;\n    Ok(Some(file))\n}\n"

end Coder.Retention
