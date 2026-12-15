import Coder.Product

-- Unsigned decimal lists are also JSON. Keep one pair per line for review.
def main : IO Unit :=
  IO.println ("[\n" ++ String.intercalate ",\n"
    ((Coder.Product.inputs.zip Coder.Product.runs).map fun (input, row) =>
      toString [input, row]) ++ "\n]")
