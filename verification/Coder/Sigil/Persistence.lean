import Coder.System.Levels
import Init

/-! Interrupted single-summary compaction. The journal here projects only usage
rows; the seed has history but no charges. On reopen the obstruction is gone,
the journal prefix is restored, and there are no concurrent edits. A retained
checkpoint matches the installed transcript. Subsequent prompts fit, each with
one successful ordinary reply. Historical exit classification and comparisons
of full HTTP bodies and prices belong to the driver, not these count rows. -/
namespace Coder.SigilPersistence

@[coder_level 0] abbrev History := List Nat

@[coder_level 0] structure Intent where
  hash : Nat
  id : Nat

-- Fresh main IDs are disjoint from the original submission ID. The numbers
-- identify messages and requests, not their on-disk encodings.
@[coder_level 0] inductive Id | summary (id : Nat) | main (turn : Nat)
  deriving DecidableEq

@[coder_level 0] structure Counts where
  input : Nat
  reads : Nat
  shortWrites : Nat
  longWrites : Nat
  output : Nat

@[coder_level 0] structure Receipt where
  id : Id
  usage : Option Counts  -- none is missing telemetry, not a measured zero

@[coder_level 0] def reported (reads : Nat) : Option Counts := some ⟨40, reads, 3, 2, 2⟩

structure State where
  history : History
  checkpoint : Option History := none
  archives : List History := []
  submission : Option Intent := none
  outbox : Option Receipt := none
  uncertain : List (Nat × Nat) := []
  journal : List Receipt := []
  calls : Nat := 0
  summaryCalls : Nat := 0
  -- Physical observations survive process boundaries in the fixture only.
  summaries : List Intent := []
  mains : List History := []

@[coder_level 1] def submit (s : State) (i : Intent) : State :=
  {s with submission := some i, summaries := s.summaries ++ [i]}

-- Atomic metadata commit, before journal append. An unresolved intent is
-- settled with unknown usage and suppressed by the original hash and ID.
@[coder_level 1] def settle (s : State) (usage : Option Counts) : State :=
  match s.submission with
  | none => s
  | some i =>
    {s with
      submission := none, outbox := some ⟨.summary i.id, usage⟩,
      calls := s.calls + 1, summaryCalls := s.summaryCalls + 1,
      uncertain := if usage.isSome then s.uncertain else (i.hash, i.id) :: s.uncertain}

@[coder_level 1] def post (s : State) : List Receipt :=
  match s.outbox with
  | none => s.journal
  | some r => if s.journal.any (·.id == r.id) then s.journal else s.journal ++ [r]

@[coder_level 1] def flush (s : State) : State := {s with journal := post s, outbox := none}

-- Install a pending snapshot by assignment, never by concatenation. Recover
-- an existing charge before classifying any still-outstanding submission.
def recover (s : State) : State :=
  let loaded := {s with history := s.checkpoint.getD s.history, checkpoint := none}
  flush (settle (flush loaded) none)

@[coder_invariant, coder_level 2] def Clean (s : State) : Prop :=
  s.checkpoint = none ∧ s.submission = none ∧ s.outbox = none

theorem recover_clean (s : State) (h : Clean s) : recover s = s := by
  cases s
  simp_all [Clean, recover, settle, flush, post]

theorem recover_idempotent (s : State) : recover (recover s) = recover s := by
  apply recover_clean
  cases hi : s.submission <;> simp [Clean, recover, settle, flush, hi]

@[coder_level 0] inductive Cut
  | held                    -- killed before the provider responds
  | blocked                 -- journal write fails after the metadata commit
  | appended                -- same event already posted, outbox not cleared
  | lastGood (new : History) -- forced replacement, last-good write fails

def interrupt (cut : Cut) (old : History) (i : Intent) : State :=
  let initial : State := {history := old}
  let start := match cut with
    | .lastGood _ => {initial with mains := [old]} -- overflow: no usage
    | _ => initial
  let pending := submit start i
  let charged := settle pending (reported 8)
  match cut with
  | .held => pending
  | .blocked => charged
  | .appended => {charged with journal := post charged}
  | .lastGood new =>
    let paid := flush charged
    let archived := {paid with archives := paid.archives ++ [paid.history]}
    {archived with checkpoint := some new, history := new}

theorem billing_cuts (old : History) (i : Intent) :
    let held := interrupt .held old i
    let blocked := interrupt .blocked old i
    let appended := interrupt .appended old i
    let event : Receipt := ⟨.summary i.id, reported 8⟩
    held.submission = some i ∧ held.calls = 0 ∧ held.journal = [] ∧ held.outbox = none ∧
    blocked.submission = none ∧ blocked.calls = 1 ∧ blocked.journal = [] ∧
    blocked.outbox = some event ∧ appended = {blocked with journal := [event]} := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem replacement_cut (old new : History) (i : Intent) :
    let s := interrupt (.lastGood new) old i
    s.mains = [old] ∧ s.summaries = [i] ∧ s.archives = [old] ∧
    s.checkpoint = some new ∧ s.history = new ∧
    s.journal = [⟨.summary i.id, reported 8⟩] ∧ s.calls = 1 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

@[coder_level 0] structure Turn where
  prompt : Nat
  answer : Nat

def resume (s : State) (t : Turn) : State :=
  let ready := recover s
  let request := ready.history ++ [t.prompt]
  let event : Receipt := ⟨.main ready.calls, reported 0⟩
  {ready with
    history := request ++ [t.answer], mains := ready.mains ++ [request],
    calls := ready.calls + 1, journal := ready.journal ++ [event]}

@[coder_level 0] def postings (s : State) (i : Intent) := s.journal.filter (·.id == .summary i.id)

@[coder_level 0] def Cut.active (old : History) : Cut → History
  | .lastGood new => new
  | _ => old

@[coder_level 0] def Cut.forced : Cut → Bool | .lastGood _ => true | _ => false

@[coder_level 0] def Cut.unanswered : Cut → Bool | .held => true | _ => false

-- The exact remaining history is stronger than a prefix test: replay cannot
-- duplicate the checkpoint or any previous answer, even on later restarts.
@[coder_invariant] structure Recovered (cut : Cut) (old : History) (i : Intent) (ts : List Turn) (s : State) : Prop where
  clean : Clean s
  history : s.history = cut.active old ++ ts.flatMap (fun t => [t.prompt, t.answer])
  archives : s.archives = if cut.forced then [old] else []
  sends : s.summaries = [i]
  mains : s.mains.length = cut.forced.toNat + ts.length
  receipt : postings s i = [⟨.summary i.id, if cut.unanswered then none else reported 8⟩]
  journal : s.journal = ⟨.summary i.id, if cut.unanswered then none else reported 8⟩ ::
    (List.range ts.length).map (fun n => ⟨.main (1 + n), reported 0⟩)
  rows : s.journal.length = 1 + ts.length
  calls : s.calls = 1 + ts.length
  summaryCalls : s.summaryCalls = 1
  uncertain : s.uncertain = if cut.unanswered then [(i.hash, i.id)] else []

theorem recover_once (cut : Cut) (old : History) (i : Intent) :
    Recovered cut old i [] (recover (interrupt cut old i)) := by
  cases cut <;> constructor <;> simp [Clean, postings, recover, interrupt, submit,
    settle, flush, post, reported, Cut.active, Cut.unanswered, Cut.forced]

theorem resume_preserves {cut : Cut} {old : History} {i : Intent} {ts : List Turn} {s : State}
    (h : Recovered cut old i ts s) (t : Turn) : Recovered cut old i (ts ++ [t]) (resume s t) := by
  constructor
  · simpa only [resume, recover_clean s h.clean, Clean] using h.clean
  · simp [resume, recover_clean s h.clean, h.history]
  · simpa only [resume, recover_clean s h.clean] using h.archives
  · simpa only [resume, recover_clean s h.clean] using h.sends
  · simp [resume, recover_clean s h.clean, h.mains, Nat.add_assoc]
  · simpa [postings, resume, recover_clean s h.clean] using h.receipt
  · simp [resume, recover_clean s h.clean, h.journal, h.calls, List.range_succ]
  · simp [resume, recover_clean s h.clean, h.rows, Nat.add_assoc]
  · simp [resume, recover_clean s h.clean, h.calls, Nat.add_assoc]
  · simpa only [resume, recover_clean s h.clean] using h.summaryCalls
  · simpa only [resume, recover_clean s h.clean] using h.uncertain

theorem successful_resumes (cut : Cut) (old : History) (i : Intent) (t : Turn) (ts : List Turn) :
    Recovered cut old i (t :: ts) (ts.foldl resume (resume (interrupt cut old i) t)) := by
  have more (s : State) (prior : List Turn) (h : Recovered cut old i prior s) :
      Recovered cut old i (prior ++ ts) (ts.foldl resume s) := by
    induction ts generalizing s prior with
    | nil => simpa using h
    | cons a rest ih => simpa using ih _ _ (resume_preserves h a)
  have first := resume_preserves (recover_once cut old i) t
  simp only [resume, recover_idempotent] at first
  exact more _ [t] first

-- Distinct item identities for the seeded history, replacement, and two
-- prompts. Only identity, order and prefix equality matter in this projection.
@[coder_level 0] def original : History := [1,2,3]
@[coder_level 0] def compacted : History := [4,3]
@[coder_level 0] def intent : Intent := ⟨7,42⟩

def observations (cut : Cut) (row : State → List Nat) :=
  let again := resume (interrupt cut original intent) ⟨5,6⟩
  let last := resume again ⟨8,6⟩
  [row again, row last]

@[coder_level 0] def common (s : State) :=
  [s.summaries.length, s.mains.length, (postings s intent).length, s.journal.length, s.calls]

@[coder_level 0] def complete (s : State) := ((postings s intent).any (·.usage.isSome)).toNat

@[coder_level 0] def billingRow (s : State) := common s ++
  [s.summaryCalls, (s.uncertain.lookup intent.hash == some intent.id).toNat,
   s.submission.isSome.toNat, s.outbox.isSome.toNat, (original.isPrefixOf s.history).toNat, complete s]

@[coder_level 0] def replacementRow (s : State) := common s ++
  [s.archives.length, s.checkpoint.isSome.toNat, (compacted.isPrefixOf s.history).toNat,
   (s.archives == [original]).toNat, complete s]

end Coder.SigilPersistence

open Coder.SigilPersistence in
def Coder.sigilBilling := ([.held, .blocked, .appended] : List Cut).flatMap (observations · billingRow)

open Coder.SigilPersistence in
def Coder.sigilReplacement := observations (.lastGood compacted) replacementRow
