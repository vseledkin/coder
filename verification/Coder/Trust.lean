import Coder.System.Levels
/- Project keys are canonical paths supplied by the caller. A missing or
   non-string value gives no decision. An explicit refusal is remembered. -/
namespace Coder.Trust

@[coder_level 0] abbrev Table := String → Option String

@[coder_level 0] def encode (allow : Bool) : String := if allow then "trusted" else "untrusted"

@[coder_level 0] def decode (s : Option String) : Option Bool :=
  if s == some (encode true) then some true
  else if s == some (encode false) then some false else none

@[coder_level 0] def record (t : Table) (key : String) (allow : Bool) : Table :=
  fun k => if k = key then some (encode allow) else t k

def visible (t : Table) (key : String) := decode (t key) == some true

@[coder_level 0] theorem explicit_only (s : Option String) :
    decode s = some true ↔ s = some "trusted" := by
  unfold decode
  split <;> simp_all [encode]

@[coder_level 0] theorem unknown (s : Option String)
    (yes : s ≠ some "trusted") (no : s ≠ some "untrusted") :
    decode s = none := by simp [decode, encode, yes, no]

@[coder_level 0] theorem remembered (t : Table) (k : String) (b : Bool) :
    decode (record t k b k) = some b := by
  cases b <;> simp [record, decode, encode]

@[coder_level 0] theorem preserve_other (t : Table) (k other : String) (b : Bool) (h : other ≠ k) :
    record t k b other = t other := by simp [record, h]

theorem unaffected (t : Table) (k : String) (xs : List (String × Bool))
    (h : ∀ x ∈ xs, x.1 ≠ k) :
    xs.foldl (fun acc x => record acc x.1 x.2) t k = t k := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, ih _ (fun y hy => h y (List.mem_cons_of_mem x hy))]
    exact preserve_other _ _ _ _ (Ne.symm (h x (by simp)))

def runs : List (List Nat) :=
  let key := "workspace "
  let other := "workspace"
  let empty : Table := fun _ => none
  let sibling := record empty other true
  let seeds := [empty,empty,empty,empty,sibling,sibling,
                record sibling key true, record sibling key false]
  seeds.zipIdx.flatMap fun (t,i) =>
    [false,true].map fun allow =>
      let updated := record t key allow
      [i,allow.toNat,(visible t key).toNat,(visible updated key).toNat,
       (visible updated other).toNat]

-- Emit the same exact labels for the read and write paths.
@[coder_level 0] def source : String := r#"//! Keep unknown folder decisions separate from an explicit refusal.

// Rust guideline compliant 2026-08-12

use serde_json::{Value, json};

pub(super) fn decision(settings: &Value, key: &str) -> Option<bool> {
    match settings["projects"][key].as_str()? {
        ""# ++ encode true ++ r#"" => Some(true),
        ""# ++ encode false ++ r#"" => Some(false),
        _ => None,
    }
}

pub(super) fn record(settings: &mut Value, key: &str, trusted: bool) -> &'static str {
    let projects = &mut settings["projects"];
    if !projects.is_object() {
        *projects = json!({});
    }
    let level = if trusted { ""# ++ encode true ++ r#"" } else { ""# ++ encode false ++ r#"" };
    projects[key] = json!(level);
    level
}
"#

end Coder.Trust
