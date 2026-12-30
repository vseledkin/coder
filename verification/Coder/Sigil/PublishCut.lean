import Coder.System.Levels
import Coder.Sigil.Lease

/-! 07.25.2: direct text answers with successful writes, for both native Full
and Sigil loopback. The interruption is at entry to `Session::result`, not a
failed result-file write. Each invocation starts with a fresh lease. -/
namespace Coder.SigilPublishCut
open SigilLease

-- Successful usage events. The fixture reports no price; a measured zero
-- cache read is distinct from missing telemetry. No rates are inferred.
@[coder_level 0] structure Receipt where
  id : Nat
  input : Nat
  cached : Option Nat
  output : Nat
  cost : Option Nat

@[coder_level 0] structure Turn where
  prompt : Nat
  answer : Nat
  receipt : Receipt

@[coder_level 1] structure Task where
  key : Nat
  disk : Disk := {}
  usage : List Receipt := []
  -- Tag publications by originating turn, even for identical answer text.
  results : List (Nat × Nat) := []
  -- Only the external observer retains the physical requests.
  wire : List (Nat × History) := []

@[coder_level 0] inductive Boundary | interrupt | publish

def invoke (s : Task) (t : Turn) (boundary : Boundary) : Nat × Task :=
  let owner := (start {disk := s.disk} t.prompt).2
  let saved := finish owner t.answer
  let committed := {s with
    disk := saved.disk, usage := s.usage ++ [t.receipt],
    wire := s.wire ++ saved.requests.map (s.key, ·)}
  match boundary with
  | .interrupt => (86, committed)
  | .publish => (0, {committed with results := committed.results ++ [(t.receipt.id, t.answer)]})

-- Across any number of fresh processes, only turns reaching publication
-- contribute results, in order. Reopening never fills a gap in the log.
@[coder_level 2] theorem no_fabricated_publications (s : Task) (runs : List (Turn × Boundary)) :
    (runs.foldl (fun task r => (invoke task r.1 r.2).2) s).results =
      s.results ++ runs.filterMap (fun (t, b) => match b with
        | .interrupt => none
        | .publish => some (t.receipt.id, t.answer)) := by
  induction runs generalizing s with
  | nil => simp
  | cons r rest ih =>
    rw [List.foldl_cons, ih]
    rcases r with ⟨t, b⟩
    cases b <;> simp [invoke]

@[coder_level 0] def postings (s : Task) (id : Nat) := (s.usage.map (·.id)).count id

@[coder_level 4] theorem resumed_transaction (s : Task) (first next : Turn)
    (fresh : postings s first.receipt.id = 0) (distinct : first.receipt.id ≠ next.receipt.id) :
    let cut := invoke s first .interrupt
    let resumed := invoke cut.2 next .publish
    let input := s.disk.transcript ++ [.user first.prompt]
    let saved := input ++ [.assistant first.answer]
    let followup := saved ++ [.user next.prompt]
    cut.1 = 86 ∧ cut.2.disk.modelCalls = s.disk.modelCalls + 1 ∧
    cut.2.wire = s.wire ++ [(s.key, input)] ∧ cut.2.disk.transcript = saved ∧
    cut.2.disk.journal = s.disk.journal ++ [s.disk.modelCalls + 1] ∧
    cut.2.usage = s.usage ++ [first.receipt] ∧ postings cut.2 first.receipt.id = 1 ∧
    cut.2.results = s.results ∧ resumed.1 = 0 ∧
    resumed.2.wire = s.wire ++ [(s.key, input), (s.key, followup)] ∧
    resumed.2.disk.transcript = followup ++ [.assistant next.answer] ∧
    resumed.2.disk.modelCalls = s.disk.modelCalls + 2 ∧
    resumed.2.disk.journal = s.disk.journal ++ [s.disk.modelCalls + 1, s.disk.modelCalls + 2] ∧
    resumed.2.usage = s.usage ++ [first.receipt, next.receipt] ∧
    postings resumed.2 first.receipt.id = 1 ∧
    resumed.2.results = s.results ++ [(next.receipt.id, next.answer)] := by
  unfold postings at fresh
  simp [invoke, start, Startup.openTask, finish, postings, fresh, Ne.symm distinct]

-- Exit, calls/items/results at the cut, total sends, resumed input length,
-- original ID postings, all usage events, all results and final item count.
@[coder_level 4] def row (key : Nat) (first next : Turn) : List Nat :=
  let (exit, cut) := invoke {key} first .interrupt
  let done := (invoke cut next .publish).2
  [exit, cut.disk.modelCalls, cut.disk.transcript.length, cut.results.length,
   done.wire.length, (done.wire.getLast?.map Prod.snd |>.getD []).length,
   postings done first.receipt.id, done.usage.length, done.results.length,
   done.disk.transcript.length]

end Coder.SigilPublishCut

-- One contract shared by both controls; identities are synthetic.
@[coder_level 4] def Coder.sigilPublishCut : List (List Nat) :=
  [SigilPublishCut.row 7 ⟨10, 20, ⟨1, 40, some 8, 2, none⟩⟩ ⟨30, 40, ⟨2, 40, some 0, 2, none⟩⟩]
