import Coder.ProviderCache

/- Local numeric replay only. Never interpret input as source or log rows.
The caller selects the catalog tier and normalizes provider usage evidence. -/
def main : IO Unit := do
  let stdin ← IO.getStdin
  let mut calls := 0
  let mut sum := 0
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some [n,h,w,e,o,p,r,s,t,u,expected] := (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError "Invalid numeric input")
    match Coder.ProviderCache.checkRow ⟨n,some h,w,e,o,[p,r,s,t,u]⟩ expected with
    | none => throw (IO.userError "Invalid cache partition or price")
    | some false => throw (IO.userError "Per-request price mismatch")
    | some true => pure ()
    calls := calls + 1
    sum := sum + expected
  if calls == 0 then throw (IO.userError "Empty usage evidence")
  IO.println s!"{calls} {sum}"
