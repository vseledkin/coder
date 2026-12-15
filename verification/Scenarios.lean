import Coder.Interactive

-- Unsigned decimal lists are also JSON. Keep one pair per line for review.
def main (args : List String) : IO Unit := do
  let (inputs, runs) ← match args with
    | [] => pure (Coder.Product.inputs, Coder.Product.runs)
    | ["terminal"] => pure (Coder.Product.Interactive.journey.map Coder.Product.Interactive.encode,
                            Coder.Product.Interactive.runs)
    | _ => throw (IO.userError "Expected no arguments or terminal")
  unless inputs.length == runs.length do
    throw (IO.userError "Missing prediction for a product step")
  IO.println ("[\n" ++ String.intercalate ",\n"
    ((inputs.zip runs).map fun (input, row) => toString [input, row]) ++ "\n]")
