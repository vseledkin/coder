import Coder.System.Levels
import Init

/-! One valid summary, unchanged source transcript and enough budget for main.
The temporary fixture blocks archive creation before the summary reply by
replacing log/outputs with a regular file. The usage journal still works.
This models failure before replacement, not rollback of a later write. -/
namespace Coder.SigilStorage

@[coder_level 0] inductive Trigger | automatic | forced
@[coder_level 0] inductive Write | blocked | saved
@[coder_level 0] inductive Exit | answered | storageError deriving DecidableEq

-- Message identities distinguish the original request from the candidate.
@[coder_level 0] inductive Event
  | main (messages : List Nat)
  | overflow
  | summary
  | summaryUsage
  | ordinaryUsage
  | compactionFailed
  | compaction
  deriving DecidableEq

@[coder_level 1] structure State where
  history : List Nat
  archives : List (List Nat) := []
  events : List Event := []

@[coder_level 1] def compact (s : State) (candidate : List Nat) (write : Write) : Except State State :=
  let settled := s.events ++ [.summary, .summaryUsage]
  match write with
  | .blocked => .error {s with events := settled ++ [.compactionFailed]}
  | .saved => .ok {history := candidate, archives := s.archives ++ [s.history],
                   events := settled ++ [.compaction]}

@[coder_level 1] def answer (s : State) (reply : Nat) : Exit × State :=
  (.answered, {s with history := s.history ++ [reply],
                      events := s.events ++ [.main s.history, .ordinaryUsage]})

-- An overflow is a physical request but not a settled ordinary turn.
def run (why : Trigger) (write : Write) (original candidate : List Nat) (reply : Nat) : Exit × State :=
  let initial : State := {history := original, events := match why with
    | .automatic => []
    | .forced => [.main original, .overflow]}
  match compact initial candidate write with
  | .ok saved => answer saved reply
  | .error failed => match why with
    | .automatic => answer failed reply
    | .forced => (.storageError, failed)

theorem preserve_history (why : Trigger) (original candidate : List Nat) (reply : Nat) :
    let s := (run why .blocked original candidate reply).2
    original.isPrefixOf s.history = true ∧ s.archives = [] := by
  cases why
  · exact ⟨List.isPrefixOf_iff_prefix.mpr ⟨[reply], rfl⟩, rfl⟩
  · exact ⟨List.isPrefixOf_iff_prefix.mpr ⟨[], List.append_nil original⟩, rfl⟩

theorem prior_receipt (why : Trigger) (write : Write) (original candidate : List Nat) (reply : Nat) :
    let outcome := match write with
      | .blocked => Event.compactionFailed
      | .saved => Event.compaction
    ∃ before after, (run why write original candidate reply).2.events =
      before ++ [.summary, .summaryUsage, outcome] ++ after := by
  cases why <;> cases write
  · exact ⟨[], [.main original, .ordinaryUsage], rfl⟩
  · exact ⟨[], [.main candidate, .ordinaryUsage], rfl⟩
  · exact ⟨[.main original, .overflow], [], rfl⟩
  · exact ⟨[.main original, .overflow], [.main candidate, .ordinaryUsage], rfl⟩

theorem automatic_original (original candidate : List Nat) (reply : Nat) :
    let t := run .automatic .blocked original candidate reply
    t.1 = .answered ∧ t.2.events =
      [.summary, .summaryUsage, .compactionFailed, .main original, .ordinaryUsage] := by
  exact ⟨rfl, rfl⟩

theorem forced_no_retry (original candidate : List Nat) (reply : Nat) :
    let t := run .forced .blocked original candidate reply
    t.1 = .storageError ∧ t.2.events =
      [.main original, .overflow, .summary, .summaryUsage, .compactionFailed] := by
  exact ⟨rfl, rfl⟩

theorem saved_replaces (why : Trigger) (original candidate : List Nat) (reply : Nat) :
    let s := (run why .saved original candidate reply).2
    s.archives = [original] ∧ s.history = candidate ++ [reply] := by
  cases why <;> exact ⟨rfl, rfl⟩

-- Count physical sends and durable events separately. Receipt metrics are
-- checked outside this projection; the counts imply no price.
def row (why : Trigger) : List Nat :=
  let original := [1,2,3]
  let (exit, s) := run why .blocked original [4,3] 5
  let es := s.events
  [(exit == .storageError).toNat, es.countP (fun | .main _ => true | _ => false),
   es.count .summary, es.count .summaryUsage, es.count .ordinaryUsage, s.archives.length,
   es.count .compactionFailed, es.count .compaction, (original.isPrefixOf s.history).toNat]

end Coder.SigilStorage

def Coder.sigilStorage := [SigilStorage.row .automatic, SigilStorage.row .forced]
