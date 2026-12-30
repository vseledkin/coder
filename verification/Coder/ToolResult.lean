import Coder.System.Levels
/- A valid failure is still a tool result. An invalid envelope may not
   reach the renderer or the media writer, even in raw JSON mode. -/
namespace Coder.ToolResult

@[coder_level 0] inductive Flag | absent | no | yes | invalid
@[coder_level 0] inductive Verdict | success | failure | reject
  deriving BEq, DecidableEq

def classify (valid : Bool) (flag : Flag) : Verdict :=
  match valid, flag with
  | true, .absent | true, .no => .success
  | true, .yes => .failure
  | _, _ => .reject

@[coder_level 0] structure Output where
  ok : Bool
  stdout : Bool
  save : Bool
  deriving DecidableEq

def emit (valid : Bool) (flag : Flag) (raw printable media : Bool) : Output :=
  let v := classify valid flag
  ⟨v == .success, v != .reject && (raw || printable), v != .reject && !raw && media⟩

theorem success_iff (valid raw printable media : Bool) (flag : Flag) :
    (emit valid flag raw printable media).ok = true ↔
    valid = true ∧ (flag = .absent ∨ flag = .no) := by
  cases valid <;> cases flag <;> simp [emit, classify] <;> rfl

theorem reject (valid raw printable media : Bool) (flag : Flag)
    (bad : valid = false ∨ flag = .invalid) :
    emit valid flag raw printable media = ⟨false,false,false⟩ := by
  rcases bad with h|h
  · subst valid; cases flag <;> rfl
  · subst flag; cases valid <;> rfl

theorem raw_preserves_errors (printable media : Bool) :
    emit true .yes true printable media = ⟨false,true,false⟩ := by rfl

theorem no_raw_writes (valid printable media : Bool) (flag : Flag) :
    (emit valid flag true printable media).save = false := by simp [emit]

@[coder_level 0] inductive Block | text (hasString : Bool) | media | other | malformed

def Block.valid : Block → Bool
  | .text ok => ok
  | .malformed => false
  | _ => true

@[coder_level 0] inductive Content
  | blocks (parts : List Block)
  | absent (structured : Bool)
  | malformed
  | nonObject

def valid : Content → Bool
  | .blocks parts => parts.all Block.valid
  | .absent structured => structured
  | _ => false

@[coder_level 2] theorem no_partial (before after : List Block) (bad : Block)
    (h : bad.valid = false) (flag : Flag) (raw printable media : Bool) :
    emit (valid (.blocks (before ++ bad :: after))) flag raw printable media =
      ⟨false,false,false⟩ := by
  apply reject
  left
  simp [valid, h]

@[coder_level 0] def casesToRun : List Content :=
  [.blocks [.text true, .media], .blocks [], .absent true, .blocks [.other],
   .absent false, .nonObject, .nonObject, .nonObject, .malformed,
   .blocks [.media,.malformed], .blocks [.media,.malformed],
   .blocks [.media,.text false], .malformed]

@[coder_level 2] def observed :=
  casesToRun.zipIdx.flatMap fun (body,i) =>
    let flags := match body with
      | .nonObject => [Flag.absent]
      | _ => [.absent,.no,.yes,.invalid,.invalid]
    let (printable,media) := match body with
      | .blocks parts => (!parts.isEmpty, parts.any fun | .media => true | _ => false)
      | _ => (true,false)
    flags.zipIdx.flatMap fun (flag,j) =>
      [false,true].map fun raw =>
        let o := emit (valid body) flag raw printable media
        [i,j,raw.toNat,o.ok.toNat,o.stdout.toNat,o.save.toNat]

@[coder_level 0] def Flag.rust : Flag → String
  | .absent => "(true, None)"
  | .no => "(true, Some(Value::Bool(false)))"
  | .yes => "(true, Some(Value::Bool(true)))"
  | .invalid => "_"

@[coder_level 0] def Verdict.rust : Verdict → String
  | .success => "Ok(false)"
  | .failure => "Ok(true)"
  | .reject => "bail!(\"Invalid tools/call result\")"

@[coder_level 0] def source :=
  "//! Validate the tool result before displaying it or saving media.\n\n" ++
  "// Rust guideline compliant 2026-08-12\n\n" ++
  "use super::field;\nuse anyhow::{Result, bail};\nuse serde_json::Value;\n\n" ++
  "fn valid_part(part: &Value) -> bool {\n    match field(part, \"type\") {\n" ++
  "        Some(\"text\") => part[\"text\"].is_string(),\n        Some(_) => true,\n" ++
  "        None => false,\n    }\n}\n\n" ++
  "pub(super) fn failed(result: &Value) -> Result<bool> {\n" ++
  "    let valid = match result.get(\"content\") {\n" ++
  "        Some(Value::Array(parts)) => parts.iter().all(valid_part),\n" ++
  "        None => result[\"structuredContent\"].is_object(),\n        _ => false,\n    };\n" ++
  "    match (valid, result.get(\"isError\")) {\n" ++
  String.join ([Flag.absent,.no,.yes,.invalid].map fun flag =>
    "        " ++ flag.rust ++ " => " ++ (classify true flag).rust ++ ",\n") ++
  "    }\n}\n"

end Coder.ToolResult
