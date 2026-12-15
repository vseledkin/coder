import Lean
import Coder.Catalog

open Lean Coder.Catalog

-- Render exact rates without any floating-point conversion.
def price (m : Nat) : String :=
  let digits := toString (1000 + m % 1000)
  if m % 1000 = 0 then toString (m / 1000)
  else toString (m / 1000) ++ "." ++ ((digits.drop 1).dropEndWhile (· == '0')).toString

def fields (e : Entry) : List String := Id.run do
  let mut xs := []
  for (key,v) in [("context_window",e.window), ("max_output_tokens",e.output), ("max_input_tokens",e.input)] do
    if v > 0 then xs := xs ++ ["\"" ++ key ++ "\":" ++ toString v]
  if e.codexMax > 0 then
    xs := xs ++ ["\"codex\":{\"context_window\":" ++ toString e.codexDefault ++
      ",\"max_context_window\":" ++ toString e.codexMax ++ "}"]
  if e.fallback then xs := xs ++ ["\"fallback_pricing\":true"]
  for (key, rates) in [("per_million",e.base),("long",e.long)] do
    if !rates.isEmpty then xs := xs ++ ["\"" ++ key ++ "\":[" ++ String.intercalate "," (rates.map price) ++ "]"]
  if e.threshold > 0 then xs := xs ++ ["\"long_above\":" ++ toString e.threshold]
  xs := xs ++ ["\"snapshot_at\":" ++ toString e.snapshot]
  if e.checked > 0 then xs := xs ++ ["\"verified_at\":" ++ toString e.checked]
  return xs

def render (entries : List Entry) : String :=
  let rows := entries.map fun e => "  \"" ++ e.id ++ "\": {" ++ String.intercalate "," (fields e) ++ "}"
  "{\n" ++ String.intercalate ",\n" rows ++ "\n}\n"

def readTable (file : String) : IO (List (String × Json)) := do
  let table ← IO.ofExcept <| Json.parse (← IO.FS.readFile file) >>= Json.getObj?
  return table.toList

def main (args : List String) : IO Unit := do
  let [dir] := args | throw <| IO.userError "Expected evidence directory"
  for (file,entries) in [("models.json", offline),("catalog/openai.json", openai)] do
    let text := render entries
    let path := dir ++ "/" ++ (file.splitOn "/").getLast! ++ ".expected"
    IO.FS.writeFile path text
    unless (← IO.FS.readFile ("../src/" ++ file)) == text do
      throw <| IO.userError s!"Catalog drift in src/{file}. Compare with {path}"
  let capabilities ← readTable "../src/capabilities.json"
  for (id, entry) in capabilities do
    let obj ← IO.ofExcept entry.getObj?
    unless !id.isEmpty && !obj.isEmpty do throw <| IO.userError "Empty capability"
    for (key,v) in obj.toList do
      let ok : Bool := match key with
        | "context_window" | "max_output_tokens" =>
          (v.getNat?.toOption.any fun n => 0 < n && n ≤ 100000000)
        | "input_modalities" => v.getArr?.toOption.any fun a =>
          !a.isEmpty && a.all fun x => ["text","audio","image","pdf","video"].contains (x.getStr?.toOption.getD "")
        | "reasoning" => v.getBool?.isOk
        | _ => false
      unless ok do throw <| IO.userError s!"Invalid {key} for {id}"
  let mut efforts := 0
  for (_, models) in (← readTable "../src/efforts.json") do
    let obj ← IO.ofExcept models.getObj?
    for (id,levels) in obj.toList do
      let s ← IO.ofExcept levels.getStr?
      unless !id.isEmpty && (s.isEmpty || (s.splitOn " ").all (["none","low","medium","high","xhigh","max"].contains ·)) do
        throw <| IO.userError s!"Invalid effort for {id}"
      efforts := efforts + 1
  unless capabilities.length == 5142 && efforts == 7853 do throw <| IO.userError "Review offline inventory size"
  IO.println s!"Lean matched {offline.length} bundled and {openai.length} OpenAI profiles and checked {capabilities.length} capabilities and {efforts} effort entries."
