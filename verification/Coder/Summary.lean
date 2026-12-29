import Coder.System.Levels
/- Plain summaries have no explicit heading. The activity line and print
   preview have a character budget. The full view keeps the whole line. -/
namespace Coder.Summary

@[coder_level 0] inductive Mode | hidden | titles | full

def first (mode : Mode) (line : List Char) : List Char :=
  match mode with
  | .hidden => []
  | .titles => line.take 100
  | .full => line

def body (mode : Mode) (text : List Char) : List Char :=
  match mode with
  | .full => text
  | _ => []

@[coder_level 0] theorem preview_size (line : List Char) :
    (first .titles line).length = min 100 line.length := by simp [first]

@[coder_level 0] theorem stable (line tail : List Char) (enough : 100 ≤ line.length) :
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

-- During a busy turn, isolate summary events from edits and clock ticks.
-- The heading parser supplies complete title IDs; zero denotes “Thinking”.
inductive Step | pending | heading (id : Nat) | finish | retry

structure Activity where
  title : Nat
  notes : Nat
  deriving DecidableEq

def advance (mode : Mode) (a : Activity) : Step → Activity
  | .pending => a
  | .heading id => match mode with
    | .hidden => a
    | _ => { a with title := id }
  | .finish => match mode with
    | .full => ⟨0, a.notes + 1⟩
    | _ => a
  | .retry => ⟨0, 0⟩

-- A new heading replaces the old one directly even across an arbitrary
-- number of body chunks, part boundaries and incomplete heading fragments.
theorem steady_title (a : Activity) (steps : List Step)
    (quiet : ∀ s ∈ steps, s = .pending ∨ s = .finish) :
    steps.foldl (advance .titles) a = a := by
  induction steps with
  | nil => rfl
  | cons s rest ih =>
    simp only [List.forall_mem_cons] at quiet
    rcases quiet.1 with rfl | rfl <;> exact ih quiet.2

@[coder_level 2] def frames (mode : Mode) (a : Activity) : List Step → List (List Nat)
  | [] => []
  | step :: rest =>
    let b := advance mode a step
    -- Retry invalidates provisional transcript rows even in hidden mode.
    let dirty := match step with | .retry => true | _ => decide (b ≠ a)
    [b.title, b.notes, dirty.toNat] :: frames mode b rest

@[coder_level 2] def thinkingFrames := [Mode.titles, .hidden, .full].flatMap fun mode =>
  frames mode ⟨0, 0⟩ [.pending, .heading 1, .pending, .pending, .finish,
    .pending, .heading 2, .pending, .finish, .heading 3, .retry]

end Coder.Summary
