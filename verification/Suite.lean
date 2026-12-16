/- Validate the independently maintained test plan against libtest discovery
   and fresh results. A passing Rust assertion is evidence from the runner,
   distinct from the kernel-checked semantic replay in Replay.lean. -/
import Std

structure Case where
  name : String
  kind : String
  observation : Option String

def readPlan : IO (List Case) := do
  let mut cases := []
  for line in (include_str "rust-tests.txt").splitOn "\n" do
    if line.isEmpty then continue
    let kind :: name :: rest := line.splitOn " " | throw (IO.userError s!"Invalid test: {line}")
    unless ["core", "macos", "reference", "editor"].contains kind && !name.isEmpty && rest.length ≤ 1 do
      throw (IO.userError s!"Invalid test: {line}")
    if kind == "macos" && !System.Platform.isOSX then continue
    if let some obs := rest.head? then
      unless kind == "core" && !obs.isEmpty && obs.toList.all Char.isAlpha do
        throw (IO.userError s!"Invalid observation: {line}")
    cases := ⟨name, kind, rest.head?⟩ :: cases
  return cases.reverse

def exactNames (label : String) (expected found : List String) : IO Unit := do
  unless expected.mergeSort == found.mergeSort && expected.eraseDups.length == expected.length do
    let lost := expected.filter (!found.contains ·)
    let extra := found.filter (!expected.contains ·)
    throw (IO.userError s!"{label} mismatch. Missing {lost}, unexpected {extra}. Expected {expected.length} unique entries, found {found.length}.")

def checkLog (path : System.FilePath) (required skipped : List String) : IO Unit := do
  let mut passed := []
  let mut ignored := []
  for line in (← IO.FS.lines path) do
    match line.splitOn " " with
    | ["test", name, "...", "ok"] => passed := name :: passed
    | "test" :: name :: "..." :: "ignored," :: _ => ignored := name :: ignored
    | ["test", name, "...", "ignored"] => ignored := name :: ignored
    | _ => pure ()
  exactNames s!"{path} passed" required passed
  exactNames s!"{path} ignored" skipped ignored

def main (args : List String) : IO Unit := do
  let [folder, mode] := args | throw (IO.userError "Expected run directory and reference mode")
  let root : System.FilePath := folder
  let cases ← readPlan
  let mut compiled := []
  for line in (← IO.FS.lines (root / "compiled.log")) do
    unless line.endsWith ": test" do throw (IO.userError s!"Unexpected libtest entry {line}")
    compiled := (line.dropEnd 6).toString :: compiled
  exactNames "compiled inventory" (cases.map (·.name)) compiled
  let editorReady ← (root / "neovim-ready").pathExists
  let refs := (cases.filter (·.kind == "reference")).map (·.name)
  let skipped := refs ++ (cases.filter fun c => c.kind == "editor" && !editorReady).map (·.name)
  let core := (cases.map (·.name)).filter (!skipped.contains ·)
  checkLog (root / "all.log") core skipped
  let tls := (cases.filter (·.observation == some "tls")).map (·.name)
  unless tls.length == 1 do throw (IO.userError "Missing unique TLS witness")
  checkLog (root / "minimal" / "run.log") tls []
  match mode with
  | "reference" => checkLog (root / "reference.log") refs []
  | "standalone" => IO.println s!"Freehand unavailable. {refs.length} reference tests excluded."
  | _ => throw (IO.userError "Unknown reference mode")
  let observations := cases.filterMap (·.observation)
  unless observations.eraseDups == observations do throw (IO.userError "Duplicate receipt name")
  let receipts := (← root.readDir).toList.map (·.fileName) |>.filter (·.endsWith ".json")
  exactNames "Rust observation files" (observations.map (· ++ ".json")) receipts
  IO.FS.writeFile (root / "observations") (String.intercalate "\n" observations ++ "\n")
  IO.println s!"Lean checked {core.length} Rust results, {if mode == "reference" then refs.length else 0} reference results and the minimal TLS rerun."
