import Coder.Sigil.Consistency
import Lean.Data.Json

/-! Offline G0 fixture adapter. Validate only the five scripted, granted
reply sequences. No .sgl parsing, simulated grant enforcement or Rust receipt. -/
open Lean Coder

private def reply (v : Json) : Except String Agent.Reply := do
  match ← v.getStr? with
  | "empty" => return .empty
  | "cutoff" => return .cutoff
  | "answer" => return .answer
  | _ => throw "Unsupported scripted response"

private def check (rows : Array Json) : Except String Unit := do
  let mut scripts := #[]
  for row in rows do
    if (← row.getObjValAs? String "file") != "retry.sgl" then continue
    let grants ← row.getObjValAs? (List String) "grants"
    if grants.isEmpty then continue
    unless grants == ["model"] do throw "Unexpected scripted grant"
    let limit ← row.getObjValAs? Nat "turn_limit"
    let rs ← (← (← row.getObjVal? "replies").getArr?).toList.mapM reply
    let expected ← row.getObjVal? "expect"
    let actual := rs.foldl (SigilCoder.advance limit false) ({} : Agent.Turn)
    let status ← match actual.status with
      | .done => pure "success"
      | .error => pure "EmptyReply"
      | .exhausted => pure "TurnLimit"
      | .running => throw "Incomplete scripted history"
    unless (← expected.getObjValAs? String "exit") == status &&
           (← expected.getObjValAs? Nat "calls") == actual.calls do
      throw s!"Retry projection {scripts.size + 1} disagrees with SigilCoder.advance"
    scripts := scripts.push (limit, rs)
  let expected : Array (Nat × List Agent.Reply) := #[
    (4, [.empty, .empty, .empty, .answer]), (3, [.empty, .empty, .answer]),
    (2, [.empty, .empty, .answer]), (3, [.empty, .empty, .empty]),
    (6, [.empty, .empty, .cutoff, .empty, .empty, .answer])]
  unless scripts == expected do throw "Retry scenario inventory changed"

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "Expected the Sigil cases.json path")
  let json ← IO.ofExcept (Json.parse (← IO.FS.readFile file))
  IO.ofExcept do
    unless (← json.getObjValAs? String "language") == "sigil 0" do throw "Unknown version"
    check (← (← json.getObjVal? "execute").getArr?)
  IO.println "Lean checked five Sigil retry projections (status and call count)."
