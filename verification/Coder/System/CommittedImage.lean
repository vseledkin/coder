import Coder.System.TaskLedger

/-! Once config selects a checkpoint, a pending file is NOT required
for the image to contain an irreplaceable paid result. Keep checkpoint
selection separate from decoding the chosen transcript and from recovery
of any remaining tool tail. Configuration identity and raw equality are
supplied observations, not claims about digest collisions or storage. -/
namespace Coder.System.CommittedImage
open TaskCommit

@[coder_level 1] structure Context where
  switchId : Option Nat
  installed : Option Nat
  fork : Bool
  pending : Bool

@[coder_level 1] def committed (c : Context) : Bool :=
  c.switchId.isNone || c.switchId == c.installed

-- A fork can read the winning image but cannot publish to the parent.
-- In the uncommitted branch, none of the staged conversion is installed.
@[coder_level 2] inductive Choice where
  | ordinary
  | discard
  | refuse
  | selected (version : Version)

@[coder_level 2] def choose (c : Context) (d : Disk) : Choice :=
  match d.staged with
  | none => .ordinary
  | some (old,v) =>
    if !committed c then .discard
    else if d.raw = none ∨ d.raw = old ∨ d.raw = some v.image.items then .selected v
    else .refuse

@[coder_level 2] def applyCut (c : Context) (d : Disk) (cut : Cut) : Disk :=
  if c.fork then d else
  match choose c d with
  | .discard => {d with staged := none}
  | .selected _ => reload d cut
  | _ => d

variable (c : Context) (d : Disk) (old : Option (List Nat)) (v : Version)

@[coder_level 2] theorem pending_independent (p : Bool) (cut : Cut) :
    choose {c with pending := p} d = choose c d ∧
    applyCut {c with pending := p} d cut = applyCut c d cut := by
  exact ⟨rfl,rfl⟩

@[coder_level 2] theorem parent (b : c.fork) (xs : List Cut) :
    xs.foldl (applyCut c) d = d := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [applyCut,b,ih]

@[coder_level 2] theorem uncommitted (m : Nat) (migration : c.switchId = some m)
    (other : c.installed ≠ some m) (stage : d.staged = some (old,v)) (cut : Cut) :
    choose c d = .discard ∧
    applyCut c d cut = if c.fork then d else {d with staged := none} := by
  have no : committed c = false := by simp [committed,migration,Ne.symm other]
  simp [choose,stage,no,applyCut]

@[coder_level 2] theorem selection (live : committed c) (stage : d.staged = some (old,v)) :
    (choose c d = .selected v ↔ Compatible d old v) ∧
    (choose c d = .refuse ↔ ¬Compatible d old v) := by
  by_cases safe : Compatible d old v <;> unfold Compatible at * <;> simp [choose,live,stage,safe]

@[coder_level 3] theorem refuse (live : committed c) (stage : d.staged = some (old,v))
    (bad : ¬Compatible d old v) (xs : List Cut) :
    choose c d = .refuse ∧ xs.foldl (applyCut c) d = d ∧
    TaskLedger.selectImage d false = some {d with staged := none} := by
  have no := (selection c d old v live stage).2.mpr bad
  refine ⟨no,?_,((TaskLedger.selection _ _ _ stage).2 bad).2⟩
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [applyCut,no,ih]

@[coder_level 3] theorem recover (live : committed c) (write : c.fork = false)
    (stage : d.staged = some (old,v)) (ok : Compatible d old v) (xs : List Cut) :
    let t := xs.foldl (applyCut c) d
    Recoverable (some v) t ∧ applyCut c t .done = clean (some v) := by
  have one (s : Disk) (safe : Recoverable (some v) s) (a : Cut) :
      applyCut c s a = reload s a := by
    rcases safe with rfl | ⟨o,w,h,st,good⟩
    · simp [applyCut,write,choose,clean,reload]
    · simp [applyCut,write,(selection c s o w live st).1.mpr good]
  have all (s : Disk) (safe : Recoverable (some v) s) :
      Recoverable (some v) (xs.foldl (applyCut c) s) := by
    induction xs generalizing s with
    | nil => exact safe
    | cons a xs ih =>
      rw [List.foldl_cons,one _ safe]
      exact ih _ (preserve _ safe)
  have h := all d (.inr ⟨_,_,rfl,stage,ok⟩)
  exact ⟨h,(one _ h _).trans (complete h)⟩

-- A damaged ordinary answer, no pending file, but a newer paid ledger.
-- The previous pending-only guard would discard the only staged answer.
@[coder_level 3] theorem answer (saved y : Version) (foreign : List Nat)
    (different : foreign ≠ saved.image.items) (changed : foreign ≠ y.image.items)
    (missing : saved.good ≠ y.image.items) (failures : List Cut) :
    let c : Context := ⟨none,none,false,false⟩
    let d := {publish .task (some saved) y .second with raw := some foreign}
    let t := failures.foldl (applyCut c) d
    choose c d = .refuse ∧ t = d ∧ t.metadata = some y ∧ t.good ≠ some y.image.items ∧
    t.staged = some (some saved.image.items,y) ∧
    TaskLedger.selectImage d false = some {d with staged := none} := by
  intro c d t
  obtain ⟨no,eq,old⟩ := refuse c d (some saved.image.items) y rfl rfl (by
    simp [Compatible,d,different,changed]) failures
  change t = d at eq
  exact ⟨no,eq,by rw [eq]; rfl,by rw [eq]; exact fun h => missing (Option.some.inj h),
    by rw [eq]; rfl,old⟩

-- There is one separate domain: a chat save containing only a user
-- append. Here a verified copy of the entire accepted prefix suffices.
-- Role, decoding and receipt identity are observations, not inferred
-- from a comparison of token totals or from the absence of a tool file.
@[coder_level 1] structure Inspection where
  task : Bool
  validEdit : Bool
  sameStamp : Bool
  user : Nat → Bool

@[coder_level 2] def editedQuestion (i : Inspection) (c : Context) (d : Disk) :
    Option CheckpointGate.State := do
  guard (!i.task && i.validEdit && i.sameStamp && !c.pending && c.switchId.isNone)
  let x ← d.metadata
  let (prior, y) ← d.staged
  let raw ← d.raw
  let last ← y.image.items.getLast?
  guard (i.user last && !x.image.rollback && y.rollback.isNone &&
    y.image.generation == x.image.generation + 1 &&
    prior == some x.image.items && d.good == prior &&
    y.image.items == x.image.items ++ [last])
  return { raw, good := x.image.items, disk := x.image, live := y.image, staged := some y.image }

-- The fallback applies only on a conflict, never instead of a repair.
@[coder_level 2] def fallbackEdit (i : Inspection) (c : Context) (d : Disk) :=
  match choose c d with
  | .refuse => (editedQuestion i c d).map CheckpointGate.load
  | _ => none

@[coder_level 3] theorem protected_conflict (i : Inspection)
    (live : committed c) (stage : d.staged = some (old,v)) (bad : ¬Compatible d old v)
    (protect : i.task ∨ ¬i.validEdit ∨ ¬i.sameStamp ∨ c.pending ∨ c.switchId.isSome)
    (xs : List Cut) :
    fallbackEdit i c d = none ∧ xs.foldl (applyCut c) d = d := by
  obtain ⟨no,eq,_⟩ := refuse c d old v live stage bad xs
  refine ⟨?_,eq⟩
  rcases protect with h|h|h|h|h <;> simp [fallbackEdit,no,editedQuestion,h,guard]
  intro _ _ _ _ eq
  simp [eq] at h

-- Non-vacuity in the other direction: no fallback for an assistant
-- answer, a stale generation or an incomplete backup, even in chat.
@[coder_level 3] theorem question_only (i : Inspection) (t : CheckpointGate.State)
    (stage : d.staged = some (old,v)) (took : fallbackEdit i c d = some t) :
    ∃ x q, d.metadata = some x ∧ i.user q ∧ v.image.items = x.image.items ++ [q] ∧
      old = some x.image.items ∧ d.good = old ∧
      v.image.generation = x.image.generation + 1 ∧ v.rollback = none ∧
      x.image.rollback = false ∧ c.pending = false ∧ i.sameStamp := by
  unfold fallbackEdit at took
  split at took <;> try contradiction
  cases md : d.metadata <;> cases raw : d.raw <;> cases last : v.image.items.getLast? <;>
    simp [editedQuestion,stage,guard,md,raw,last] at took <;>
    split at took <;> try contradiction
  simp at took
  split at took <;> first | contradiction | grind

@[coder_level 3] theorem question_edit (x : Version) (q : Nat) (raw : List Nat)
    (i : Inspection) (chat : i.task = false) (valid : i.validEdit) (same : i.sameStamp)
    (role : i.user q) (settled : x.rollback = none) (accepted : x.image.rollback = false)
    (before : raw ≠ x.image.items) (after : raw ≠ x.image.items ++ [q]) :
    let y := {x with image := {x.image with items := x.image.items ++ [q], generation := x.image.generation + 1}}
    let d := {publish .chat (some x) y .first with raw := some raw}
    let c : Context := ⟨none,none,false,false⟩
    ∃ t, fallbackEdit i c d = some t ∧ t.staged = none ∧ t.live.items = raw ∧
      t.live.generation = x.image.generation ∧ t.live.rollback ∧ t.good = x.image.items ∧
      t.notices = 1 ∧ t.live.edits = x.image.edits + 1 ∧ CheckpointGate.load t = t := by
  intro y d c
  let s := {CheckpointGate.save x.image q true with raw}
  have no : choose c d = .refuse := (selection c d _ y rfl
      (show d.staged = some (some x.image.items,y) from rfl)).2.mpr (by
    simp [Compatible,d,y,before,after])
  have ok : editedQuestion i c d = some s := by
    simp [editedQuestion,chat,valid,same,role,settled,accepted,guard,d,y,c,publish,
      suffix,clean,Version.good,s,CheckpointGate.save,CheckpointGate.clean]
  refine ⟨CheckpointGate.load s,by simp [fallbackEdit,no,ok],?_⟩
  obtain ⟨a,b,e,f,g,h,j⟩ := CheckpointGate.external_edit x.image q raw before after
  exact ⟨a,b,e,f,g,h,j,(CheckpointGate.stable s).2.2.2.2⟩

end Coder.System.CommittedImage
