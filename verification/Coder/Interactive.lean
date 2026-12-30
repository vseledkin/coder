import Coder.System.Levels
import Coder.Product
import Coder.Draft

/- One terminal session across process restarts. An interrupted exchange
   can save visible text without completing a model call. The next Enter
   must deliver the recovered draft to the same conversation. -/
namespace Coder.Product.Interactive

@[coder_level 0] inductive Input where
  | typeText (id : Nat)
  | dropFile (id image : Nat)
  | submitDraft

@[coder_level 0] inductive End where
  | answer (id : Nat)
  | interrupt (visible queued : Nat)

@[coder_level 0] structure Turn where
  restart : Bool
  input : Input
  result : End

@[coder_level 0] inductive Entry where
  | user (text image : Nat)
  | assistant (text : Nat)
  | interrupted
  deriving DecidableEq

@[coder_level 1] structure State where
  saved : Disk := ⟨{}, false⟩
  transcript : List Entry := []
  draft : List Draft.Part := []

@[coder_level 1] def restart (s : State) : State := { s with draft := [] }

@[coder_level 1] def submitted (s : State) : Input → List Draft.Part
  | .typeText n => [.text n]
  | .dropFile n image => [.text n, .file image]
  | .submitDraft => s.draft

@[coder_level 0] def textId (parts : List Draft.Part) : Nat :=
  (parts.findSome? (fun | .text n => some n | _ => none)).getD 0

@[coder_level 2] def prompt (s : State) (t : Turn) : Nat × Nat :=
  let active := if t.restart then restart s else s
  let parts := (Draft.enter false (submitted active t.input)).outbound
  (textId parts, (parts.findSome? Draft.path).getD 0)

@[coder_level 2] def request (s : State) (t : Turn) : List Entry :=
  s.transcript ++ [.user (prompt s t).1 (prompt s t).2]

@[coder_level 1] def reply : End → List Entry
  | .answer id => [.assistant id]
  | .interrupt visible _ =>
    (if visible == 0 then [] else [.assistant visible]) ++ [.interrupted]

-- The provider has no completed reply at cancellation. Keep this separate
-- from the transcript projection, which includes any already visible text.
@[coder_level 1] def launch (e : End) : Launch :=
  ⟨false, true, 1, match e with | .answer _ => [.answer] | .interrupt .. => []⟩

@[coder_level 3] def step (s : State) (t : Turn) : State :=
  let pending := match t.result with
    | .answer _ => []
    | .interrupt _ queued => Draft.restore (Draft.enter true [.text queued])
  ⟨save s.saved (prompt s t).1 (launch t.result), request s t ++ reply t.result, pending⟩

@[coder_level 1] theorem capture (s : State) (r : Bool) (n image : Nat) (e : End) :
    prompt s ⟨r, .dropFile n image, e⟩ = (n, image) := rfl

@[coder_level 3] theorem recover (s : State) (r : Bool) (input : Input) (visible queued : Nat) (e : End) :
    let next := step s ⟨r, input, .interrupt visible queued⟩
    prompt next ⟨false, .submitDraft, e⟩ = (queued, 0) ∧
    next.saved.data.calls = s.saved.data.calls := by
  exact ⟨rfl, rfl⟩

@[coder_level 2] theorem resume (s : State) (n : Nat) (e : End) :
    request s ⟨true, .typeText n, e⟩ = s.transcript ++ [.user n 0] ∧
    (restart s).saved = s.saved ∧ (restart s).draft = [] := by
  exact ⟨rfl, rfl, rfl⟩

@[coder_level 0] def userId : Entry → Option Nat
  | .user n _ => some n
  | _ => none

-- Arbitrary turns preserve agreement between the product prompt history
-- and the user projection of the richer terminal transcript.
@[coder_level 3] theorem history (s : State) (turns : List Turn)
    (h : s.transcript.filterMap userId = s.saved.data.prompts) :
    let final := turns.foldl step s
    final.transcript.filterMap userId = final.saved.data.prompts := by
  induction turns generalizing s with
  | nil => exact h
  | cons t ts ih =>
    apply ih (step s t)
    have noUsers : (reply t.result).filterMap userId = [] := by
      cases t.result with
      | answer => rfl
      | interrupt visible _ => cases visible <;> rfl
    simp [step, request, List.filterMap_append, noUsers, userId, h, save,
      launch, Startup.openTask, Startup.commit]

@[coder_level 0] def journey : List Turn := [
  ⟨false, .typeText 1, .answer 1⟩,
  ⟨false, .dropFile 2 1, .interrupt 2 3⟩,
  ⟨false, .submitDraft, .answer 3⟩,
  ⟨true, .typeText 4, .answer 4⟩]

@[coder_level 0] def encode (t : Turn) : List Nat :=
  let (typed, image) := match t.input with
    | .typeText n => (n, 0)
    | .dropFile n i => (n, i)
    | .submitDraft => (0, 0)
  let (response, queued) := match t.result with
    | .answer n => (n, 0)
    | .interrupt n q => (n, q)
  [t.restart.toNat, typed, image, response, queued]

@[coder_level 0] def messages (xs : List Entry) : List Nat :=
  xs.length :: xs.flatMap fun
    | .user id image => [1, id, image]
    | .assistant id => [2, id, 0]
    | .interrupted => [3, 0, 0]

@[coder_level 3] def observe (s : State) (t : Turn) : List Nat :=
  let next := step s t
  [next.saved.data.calls, textId next.draft] ++
    messages (request s t) ++ messages next.transcript

def runs : List (List Nat) :=
  (journey.foldl (fun (s, rows) t =>
    (step s t, rows ++ [observe s t])) (({} : State), [])).2

theorem resumed_history :
    (journey.foldl step {}).saved.data.prompts = [1, 2, 3, 4] := by decide

end Coder.Product.Interactive
