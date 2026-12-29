/- Validate the independently maintained test plan against libtest discovery
   and fresh results. A passing Rust assertion is evidence from the runner,
   distinct from the kernel-checked semantic replay in Replay.lean. -/
import Std
import Coder.System.Custody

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

private def checkCompiled (root : System.FilePath) (expected : List String) : IO Unit := do
  let mut compiled := []
  for line in (← IO.FS.lines (root / "compiled.log")) do
    unless line.endsWith ": test" do throw (IO.userError s!"Unexpected libtest entry {line}")
    compiled := (line.dropEnd 6).toString :: compiled
  exactNames "compiled inventory" expected compiled

-- Only the two receipt owners in the sigil-runtime library, not CLI cases
-- or a claim to inventory every test in the package. Each runs in isolation.
private def sigilPlan : List (String × String) :=
  [("tests::mixed_runtime", "mixedRuntime"), ("tests::handles::private_handles", "privateHandles")]

private def checkSigil (dir : System.FilePath) : IO Unit := do
  let expected := sigilPlan.flatMap fun (_, id) => [id, id ++ ".log"]
  exactNames "sigil stages" ("compiled.log" :: expected) ((← dir.readDir).toList.map (·.fileName))
  checkCompiled dir (sigilPlan.map Prod.fst)
  for (owner, id) in sigilPlan do
    checkLog (dir / (id ++ ".log")) [owner] []
    let files := (← (dir / id).readDir).toList.map (·.fileName)
    exactNames s!"{id} files" [id ++ ".json"] files

def main (args : List String) : IO Unit := do
  let [folder, mode] := args | throw (IO.userError "Expected run directory and reference mode")
  let root : System.FilePath := folder
  let cases ← readPlan
  checkCompiled root (cases.map (·.name))
  let editorReady ← (root / "neovim-ready").pathExists
  let refs := (cases.filter (·.kind == "reference")).map (·.name)
  let skipped := refs ++ (cases.filter fun c => c.kind == "editor" && !editorReady).map (·.name)
  let core := (cases.map (·.name)).filter (!skipped.contains ·)
  checkLog (root / "all.log") core skipped
  checkSigil (root / "sigil")
  let tls := (cases.filter (·.observation == some "tls")).map (·.name)
  unless tls.length == 1 do throw (IO.userError "Missing unique TLS witness")
  checkLog (root / "minimal" / "run.log") tls []
  match mode with
  | "reference" => checkLog (root / "reference.log") refs []
  | "standalone" => IO.println s!"Freehand unavailable. {refs.length} reference tests excluded."
  | _ => throw (IO.userError "Unknown reference mode")
  let cli := cases.filterMap (·.observation)
  let observations := cli ++ sigilPlan.map Prod.snd
  unless observations.eraseDups == observations do throw (IO.userError "Duplicate receipt name")
  -- The writer uses exact plan lines, not normalized test identifiers.
  -- Reject case-only aliases even when running on a case-sensitive volume.
  unless Coder.System.Custody.distinct observations do
    throw (IO.userError "Case-insensitive receipt collision")
  let plan := Coder.System.ReceiptWriter.lines (include_str "rust-tests.txt")
  for c in cases do
    if let some id := c.observation then
      unless Coder.System.ReceiptWriter.registered plan c.name (id ++ ".json") do
        throw (IO.userError s!"Receipt writer does not recognize {c.name} {id}")
  let receipts := (← root.readDir).toList.map (·.fileName) |>.filter (·.endsWith ".json")
  exactNames "Rust observation files" (cli.map (· ++ ".json")) receipts
  IO.FS.writeFile (root / "observations") (String.intercalate "\n" observations ++ "\n")
  IO.println s!"Lean checked {sigilPlan.length} sigil-runtime library receipt owners."
  IO.println s!"Lean checked {core.length} Rust results, {if mode == "reference" then refs.length else 0} reference results and the minimal TLS rerun."
