import Coder.Discovery

/-! Console-only minimal recovery. The driver starts with an already
submitted, non-context Input on a recoverable branch (not local help).
Two editor projections: a separate accepted Alt-P pick and ordinary plain
Enter with no picker binding. No change to inline completion or recall. -/
namespace Coder.System.PickReclaim

@[coder_level 0] inductive Side where
  | native | external
  deriving DecidableEq

-- The target label distinguishes native picker objects, not principals.
@[coder_level 1] inductive Choice where
  | native (target : Nat) (row : Discovery.Row)
  | external (revision model : Nat)
  deriving DecidableEq

@[coder_level 0] def command (p : Choice) : String :=
  "/model " ++ toString (match p with | .native _ r => r.2 | .external _ m => m)

@[coder_level 0] def blank (text : String) := text.toList.all Char.isWhitespace

@[coder_level 0] theorem notBlank (p : Choice) : blank (command p) = false := by
  simp [blank,command]

-- No undo stack, menu, pending-completion token or general event queue.
-- The supplied history is only a text projection at the indicated cut.
@[coder_level 1] structure Screen where
  side : Side
  text : String := ""
  history : List String := []
  deriving DecidableEq

@[coder_level 1] structure Input where
  text : String
  choice : Option Choice
  deriving DecidableEq

-- Busy precedes refresh. Invalid means a recoverable invalid configuration.
-- Removed assumes successful interactive replacement and supplies its replay.
@[coder_level 1] inductive Failure where
  | busy | invalid | removed (history : List String)
  deriving DecidableEq

-- Only consulted on a real restore. The caller supplies cleaning, other
-- queued ordinary text and any nonblank unfinished draft at that moment.
@[coder_level 1] structure Render where
  clean : String → String := id
  queued : List String := []
  unfinished : Option String := none

@[coder_level 1] def merged (r : Render) (text : String) : String :=
  String.intercalate "\n\n" (r.clean text :: (r.queued ++ r.unfinished.toList))

-- The terminal has NO choice guard. Sending Restore here loses the row.
@[coder_level 1] def update (s : Screen) (i : Input) (r : Render) : Screen :=
  {s with text := merged r i.text}

@[coder_level 1] def resume (s : Screen) : Failure → Screen
  | .removed h => {s with side := .native,history := h}
  | _ => s

-- Guard each console site before constructing a Restore update. No check
-- of command spelling, target kind, menu contents or editor text here.
@[coder_level 1] def requestsRestore (f : Failure) (i : Input) : Bool :=
  match f with
  | .busy => !i.choice.isSome
  | .invalid => !i.choice.isSome
  | .removed _ => !i.choice.isSome

-- None means a successful reclaim with usable refresh. The output is a
-- handoff to the existing validators, NOT application of the model choice.
@[coder_level 2] def driver (s : Screen) (i : Input) (cut : Option Failure) (r : Render) :
    Screen × Option (Side × Input) :=
  match cut with
  | none => (s,some (s.side,i))
  | some f => (resume (if requestsRestore f i then update s i r else s) f,none)

@[coder_level 1] theorem guard (f : Failure) (i : Input) :
    requestsRestore f i = true ↔ i.choice = none := by
  cases f <;> simp [requestsRestore]

@[coder_level 2] theorem forward (s : Screen) (i : Input) (cut : Option Failure) (r : Render)
    (side : Side) (j : Input) : (driver s i cut r).2 = some (side,j) ↔
      cut = none ∧ s.side = side ∧ i = j := by
  cases cut <;> simp [driver]

@[coder_level 2] theorem discarded (s : Screen) (p : Choice) (text : String) (r : Render) (f : Failure) :
    requestsRestore f ⟨text,some p⟩ = false ∧
    driver s ⟨text,some p⟩ (some f) r = (resume s f,none) := by
  cases f <;> exact ⟨rfl,rfl⟩

@[coder_level 2] theorem manual (s : Screen) (text : String) (r : Render) (f : Failure) :
    requestsRestore f ⟨text,none⟩ = true ∧
    driver s ⟨text,none⟩ (some f) r = (resume {s with text := merged r text} f,none) := by
  cases f <;> exact ⟨rfl,rfl⟩

-- Ordinary idle text-only Draft, no pending or newly accepted choice, no
-- expansion/drops, no local interception. The original inline recall append
-- is before reclaim; repeated manual submissions need not preserve history.
@[coder_level 2] def enter (s : Screen) (cut : Option Failure) (r : Render) :=
  if blank s.text then (s,none)
  else driver {s with text := "",history := s.history ++ [s.text]} ⟨s.text,none⟩ cut r

-- Alt-P restores the parked draft before delivering a separate Input.
-- No inline-completion semantics are inferred from this source.
@[coder_level 1] inductive Source where
  | palette
  deriving DecidableEq

@[coder_level 2] def pick (s : Screen) (how : Source) (p : Choice) (cut : Option Failure) (r : Render) :=
  match how with
  | .palette => driver s ⟨command p,some p⟩ cut r

@[coder_level 2] theorem contention (s : Screen) (p : Choice) (r : Render) :
    pick s .palette p (some .busy) r = (s,none) ∧
    pick s .palette p (some .invalid) r = (s,none) ∧
    ∀ h, pick s .palette p (some (.removed h)) r = ({s with side := .native,history := h},none) :=
  ⟨rfl,rfl,fun _ => rfl⟩

-- Serial, explicitly accepted Alt-P submissions with no intervening edits
-- or unrelated updates. Only session replacement changes the projected UI.
@[coder_level 2] structure Miss where
  choice : Choice
  failure : Failure
  render : Render

@[coder_level 2] def failures : Screen → List Miss → Screen × List (Side × Input)
  | s, [] => (s,[])
  | s, a :: as =>
    let head := pick s .palette a.choice (some a.failure) a.render
    let tail := failures head.1 as
    (tail.1,head.2.toList ++ tail.2)

@[coder_level 2] theorem failedPrefix (s : Screen) (xs : List Miss) :
    failures s xs = ((xs.map Miss.failure).foldl resume s,[]) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    simp only [failures,pick,(discarded ..).2,List.map_cons,List.foldl_cons,ih]
    rfl

@[coder_invariant, coder_level 2] def Parked (s : Screen) (out : Screen × List (Side × Input)) : Prop :=
  out.1.text = s.text ∧ out.2 = []

@[coder_level 2] theorem parked (s : Screen) (xs : List Miss) : Parked s (failures s xs) := by
  rw [failedPrefix]
  refine ⟨?_,rfl⟩
  change ((xs.map Miss.failure).foldl resume s).text = s.text
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => rw [List.map_cons,List.foldl_cons,ih]; cases a.failure <;> rfl

-- Empty Enter does not reissue a choice. Enter on a nonempty parked line
-- can submit it, even when its spelling equals that of the failed pick.
@[coder_level 2] theorem nextEnter (s : Screen) (xs : List Miss) (r : Render) :
    let u := (failures s xs).1
    (enter u none r).2 = if blank s.text then none else some (u.side,⟨s.text,none⟩) := by
  intro u
  have same : u.text = s.text := (parked s xs).1
  cases h : blank s.text <;> simp [enter,same,h,driver]

@[coder_level 2] theorem reselect (s : Screen) (xs : List Miss) (p : Choice) (r : Render) :
    let u := (failures s xs).1
    pick u .palette p none r = (u,some (u.side,⟨command p,some p⟩)) := by
  rfl

-- Exact manual-text claims require no cleaning change or merging. Rendering
-- alone supplies no origin or destination evidence at the next submission.
@[coder_level 1] def Alone (r : Render) (text : String) : Prop :=
  r.clean text = text ∧ r.queued = [] ∧ r.unfinished = none

@[coder_level 1] theorem isolated (r : Render) (t : String) (only : Alone r t) : merged r t = t := by
  obtain ⟨clean,queue,draft⟩ := only
  simp [merged,clean,queue,draft]

@[coder_level 2] theorem restored (s : Screen) (r : Render) (f : Failure)
    (line : blank s.text = false) (only : Alone r s.text) :
    enter s (some f) r = (resume {s with history := s.history ++ [s.text]} f,none) := by
  simp [enter,line,(manual ..).2,isolated r _ only]

@[coder_level 2] theorem submitted (s : Screen) (r : Render) (line : blank s.text = false) :
    enter s none r = ({s with text := "",history := s.history ++ [s.text]},some (s.side,⟨s.text,none⟩)) := by
  simp [enter,line,driver]

@[coder_level 2] def blocked (s : Screen) (rs : List Render) :=
  rs.foldl (fun u r => (enter u (some .busy) r).1) s

-- Each attempt here is a new manual Enter. The text remains editable;
-- repeated history append, rather than history preservation, is expected.
@[coder_level 2] theorem manualBusy (s : Screen) (rs : List Render)
    (line : blank s.text = false) (ok : ∀ r ∈ rs, Alone r s.text) :
    blocked s rs = {s with history := s.history ++ List.replicate rs.length s.text} := by
  induction rs generalizing s with
  | nil => simp [blocked]
  | cons r rs ih =>
    obtain ⟨one,rest⟩ := List.forall_mem_cons.mp ok
    change blocked (enter s (some .busy) r).1 rs = _
    rw [restored s r .busy line one]
    let u := {s with history := s.history ++ [s.text]}
    change blocked u rs = _
    rw [ih u line rest]
    simp [u,List.replicate_succ]

@[coder_level 2] theorem replacement (s : Screen) (h : List String) (r : Render)
    (line : blank s.text = false) (alone : Alone r s.text) :
    let out := enter s (some (.removed h)) r
    out.2 = none ∧ out.1.text = s.text ∧ out.1.history = h ∧
      (enter out.1 none r).2 = some (.native,⟨s.text,none⟩) := by
  dsimp only
  rw [restored s r (.removed h) line alone]
  exact ⟨rfl,rfl,rfl,congrArg Prod.snd (submitted {s with side := .native,history := h} r line)⟩

-- The terminal's unguarded text path cannot distinguish identical spelling
-- at all. For any one missing console check on an empty idle composer, a
-- subsequent unbound Enter can submit the choice spelling on the then-current
-- side. This is a counterfactual bypass, not an automatic submission.
@[coder_level 1] theorem lossy (s : Screen) (t : String) (p : Choice) (r : Render) :
    update s ⟨t,some p⟩ r = update s ⟨t,none⟩ r := rfl

@[coder_level 2] theorem bypass (s : Screen) (empty : s.text = "") (p : Choice) (f : Failure)
    (r : Render) (alone : Alone r (command p)) :
    let i : Input := ⟨command p,some p⟩
    let guarded := driver s i (some f) r
    let old := resume (update s i r) f
    guarded.2 = none ∧ (enter guarded.1 none r).2 = none ∧
    old.text = command p ∧ (enter old none r).2 = some ((resume s f).side,⟨command p,none⟩) := by
  dsimp only
  rw [(discarded ..).2]
  cases f <;> simp [resume,enter,empty,show blank "" = true by rfl,update,isolated r _ alone,driver,notBlank]

namespace Controls

@[coder_level 2] theorem sharedName :
    let s : Screen := {side := .external}
    let p := Choice.native 1 ((1,8),2)
    let raw : Input := ⟨command p,none⟩
    let xs : List Miss := [⟨p,.busy,{}⟩,⟨.external 8 2,.invalid,{}⟩]
    let z := failures s xs
    z = (s,[]) ∧ (enter z.1 none {}).2 = none ∧
    (enter (update s ⟨command p,some p⟩ {}) none {}).2 = some (.external,raw) ∧
    (pick z.1 .palette p none {}).2 = some (.external,⟨command p,some p⟩) ∧
    (pick z.1 .palette (.external 9 2) none {}).2 = some (.external,⟨command p,some (.external 9 2)⟩) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

-- A genuine underlying draft equal to the failed command is not erased.
-- An independent recall entry can also already exist at console entry.
@[coder_level 2] theorem sameDraft :
    let p := Choice.native 1 ((1,8),2)
    let t := command p
    let s : Screen := {side := .external,text := t,history := [t]}
    let r : Render := {queued := ["Q"],unfinished := some "D"}
    let failed := pick s .palette p (some .busy) r
    failed = (s,none) ∧ (enter failed.1 none {}).2 = some (.external,⟨t,none⟩) ∧
    (driver s ⟨t,some p⟩ (some .invalid) r).1 = s ∧
    (driver s ⟨t,none⟩ (some .invalid) r).1.text = t ++ "\n\nQ\n\nD" ∧
    (pick s .palette p (some (.removed ["H"])) r).1 = {side := .native,text := t,history := ["H"]} ∧
    (enter (enter s (some (.removed [])) {}).1 none {}).2 = some (.native,⟨t,none⟩) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Controls
end Coder.System.PickReclaim
