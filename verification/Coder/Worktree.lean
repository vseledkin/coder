import Coder.System.Levels
/- Git supplies complete NUL-delimited records and repository-relative paths.
   The model starts after parsing fields and normalizing case and components. -/
namespace Coder.Worktree

@[coder_level 0] def unavailable := ["bare", "prunable"]

def live (complete : Bool) (path : String) (records : List (String × List String)) : Bool :=
  path != "" && complete && records.any fun (name, fields) =>
    name == path && !(fields.any unavailable.contains)

theorem truncated (p : String) (rs : List (String × List String)) :
    live false p rs = false := by simp [live]

theorem stale (p : String) (fields : List String) (h : "prunable" ∈ fields) :
    live true p [(p, fields)] = false := by
  have hit : fields.any unavailable.contains = true :=
    List.any_eq_true.mpr ⟨"prunable", h, by decide⟩
  simp [live, hit]

@[coder_level 0] abbrev Path := List String

@[coder_level 0] def conflict (a b : Path) := a.isPrefixOf b || b.isPrefixOf a

@[coder_level 0] theorem symmetric (a b : Path) : conflict a b = conflict b a := Bool.or_comm ..

def allow (incoming ignored : List Path) :=
  !(ignored.any fun f => incoming.any (conflict f))

theorem protects (incoming ignored : List Path) (f g : Path)
    (hf : f ∈ ignored) (hg : g ∈ incoming) (h : allow incoming ignored = true) :
    conflict f g = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  have bad : (ignored.any fun x => incoming.any (conflict x)) = true :=
    List.any_eq_true.mpr ⟨f, hf, List.any_eq_true.mpr ⟨g, hg, hit⟩⟩
  simp [allow, bad] at h

theorem protects_subtree (incoming ignored : List Path) (f tail : Path)
    (hf : f ∈ ignored) (hg : f ++ tail ∈ incoming) : allow incoming ignored = false := by
  apply Bool.eq_false_iff.mpr
  intro permit
  have h := protects incoming ignored f (f ++ tail) hf hg permit
  have pre : f.isPrefixOf (f ++ tail) = true := List.isPrefixOf_iff_prefix.mpr ⟨tail, rfl⟩
  simp [conflict, pre] at h

@[coder_level 0] def removable (ignored : List Path) := ignored.isEmpty

@[coder_level 0] theorem retain (ignored : List Path) (p : Path) (h : p ∈ ignored) :
    removable ignored = false := by cases ignored <;> simp_all [removable]

-- Same file, both file/directory directions, near misses, folded case, LF and unrelated.
def runs : List (List Nat) :=
  let pairs : List (Path × Path) := [
    (["notes"], ["notes"]), (["notes"], ["notes", "page"]),
    (["notes", "page"], ["notes"]), (["notes"], ["notes-old"]),
    (["notes", "page"], ["notes", "new"]), (["notes"], ["notes"]),
    (["one\ntwo"], ["one\ntwo"]), (["other"], ["notes"])]
  pairs.zipIdx.map fun ((f, g), i) =>
    let merge := allow [g] [f]
    [i, merge.toNat, merge.toNat, (!(merge && conflict f g)).toNat, (removable [f]).toNat]

@[coder_level 0] def source := r#"//! Recognize complete, live records from Git's NUL-delimited worktree list.

// Rust guideline compliant 2026-08-12

pub(super) fn listed(list: &str, path: &str) -> bool {
    !path.is_empty()
        && list.ends_with("\0\0")
        && list.split("\0\0").any(|record| {
            let mut fields = record.split('\0');
            fields.next().and_then(|s| s.strip_prefix("worktree ")) == Some(path)
                && !fields.any(|field| matches!(field.split(' ').next(), Some("# ++
  String.intercalate " | " (unavailable.map fun s => "\"" ++ s ++ "\"") ++ r#")))
        })
}
"#

end Coder.Worktree
