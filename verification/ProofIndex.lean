import Coder
import Lean

/-! Export directly from the elaborated environment. Do not infer levels by
counting imports, reading theorem names, or looking at proof length. -/
open Lean Coder.System.Levels Coder.System.Hierarchy

private def invariant (info : ConstantInfo) : Bool :=
  info.type.getForallBody == mkSort .zero

private def role (env : Environment) (info : ConstantInfo) : CoreM String := do
  if invariantAttr.hasTag env info.name then
    unless invariant info do throwError "{info.name}: coder_invariant must define a proposition"
    return "invariant"
  match info with
  | .thmInfo _ => return "theorem"
  | .defnInfo _ => return if invariant info then "predicate" else "definition"
  | .inductInfo _ => return if invariant info then "relation" else "type"
  | _ => return ""

set_option maxHeartbeats 15000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let mut levels : Std.HashMap String Level := {}
  for (base, modules) in defaults do
    if base == .system then throwError "Whole-system level cannot be inherited"
    for mod in words modules do
      let key := "Coder." ++ mod
      if levels.contains key then throwError "Duplicate default level: {key}"
      unless (env.getModuleIdx? key.toName).isSome do throwError "Unknown model in level map: {key}"
      levels := levels.insert key base
  let mut rows := #[]
  let mut explicitCount := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`Coder).isPrefixOf mod do continue
    let (base,domain) ← if mod == `Coder then pure (Level.component,"receipts") else do
      let some base := levels[mod.toString]? | throwError "No default abstraction level: {mod}"
      let some domain := modelOwners.lookup mod.toString | throwError "No domain for {mod}"
      pure (base,domain)
    let file := (mod.toString.replace "." "/") ++ ".lean"
    for info in data.constants do
      let kind ← role env info
      if kind.isEmpty then continue
      let n := info.name
      let override := levelAttr.getParam? env n
      let level := resolve base override
      let loc ← findDeclarationRanges? n
      if loc.isNone && kind != "theorem" && override.isNone then continue
      if override.isSome then explicitCount := explicitCount + 1
      let source := if loc.isNone then "generated" else if override.isSome then "explicit" else "module"
      let line := loc.map (·.selectionRange.pos.line) |>.getD 0
      rows := rows.push (String.intercalate "\t" [label level,domain,kind,n.toString,s!"{file}:{line}",source])
  if explicitCount == 0 then throwError "No explicit Coder levels found"
  let header := "level\tdomain\trole\tdeclaration\tsource\tattribution\n"
  let index := header ++ String.intercalate "\n" rows.qsortOrd.toList ++ "\n"
  let some dest ← IO.getEnv "CODER_PROOF_INDEX" | throwError "Set CODER_PROOF_INDEX or run make proof-index"
  IO.FS.writeFile dest index
  IO.println s!"Indexed {rows.size} declarations, {explicitCount} explicit level overrides."
