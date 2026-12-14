/- Plain summaries have no explicit heading. The activity line and print
   preview have a character budget. The full view keeps the whole line. -/
namespace Coder.Summary

inductive Mode | hidden | titles | full

def first (mode : Mode) (line : List Char) : List Char :=
  match mode with
  | .hidden => []
  | .titles => line.take 100
  | .full => line

def body (mode : Mode) (text : List Char) : List Char :=
  match mode with
  | .full => text
  | _ => []

theorem preview_size (line : List Char) :
    (first .titles line).length = min 100 line.length := by simp [first]

theorem stable (line tail : List Char) (enough : 100 ≤ line.length) :
    first .titles (line ++ tail) = first .titles line := by
  simp [first, List.take_append_of_le_length enough]

theorem full_preserves_suffix (line text : List Char) :
    first .full line = first .titles line ++ line.drop 100 ∧ body .full text = text := by
  simp [first, body]

def measure (mode : Mode) (n : Nat) :=
  let line := List.replicate n '界'
  [(first mode line).length, (!(body mode "more".toList).isEmpty).toNat]

def modes := [1,99,100,101,200].map fun n =>
  [n, (first .titles (List.replicate n '界')).length] ++
    [.hidden, .titles, .full].flatMap fun m => measure m n

def streamed :=
  let line := List.replicate 100 '界' ++ "KEEP THIS ENDING".toList
  -- Print preview, saved original and full replay of the streamed text.
  [Mode.titles, .full, .full].zipIdx.map fun (m,i) =>
    let shown := first m line
    [i, (shown.take 100).length, (shown.drop 100 == "KEEP THIS ENDING".toList).toNat,
      (body m "Last paragraph.".toList == "Last paragraph.".toList).toNat]

end Coder.Summary
