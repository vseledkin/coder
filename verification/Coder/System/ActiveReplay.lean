import Coder.System.SummaryGuard
import Coder.Pricing

/-! Automatic Full compaction after a finalized answer and reminder, but
before a fresh goal dispatch. Keep preparation, actual transport and
failure observations separate. Rates and quotes in microdollars. -/
namespace Coder.System.ActiveReplay
open MultiWindow SummarySequence
open AccountedGoal (Joint)
open Session (Receipt)

@[coder_level 0] def tariff : List Int := [100,10,200,400,300]

@[coder_level 0] def reading (input reads writes out quote : Nat) : Receipt :=
  let counts := some (Pricing.Counts.mk input reads writes 0)
  let price := Pricing.call counts out tariff (some quote)
  ⟨counts,some out,price.charge,.progress,some price.quote,true⟩

@[coder_level 0] def first := reading 1000 980 5 7 20000
@[coder_level 0] def summary := reading 200 120 10 16 30000
@[coder_level 0] def last := reading 321 300 3 13 40000

@[coder_level 1] def main (s : Joint) (p : Exchanges.Packet) : Job :=
  let l := s.localState
  ⟨⟨l.owner,l.revision,l.run,l.issued + 1⟩,[],p,none,true⟩

@[coder_level 0] def snapshot (s : Joint) (contextInput : Nat) (rs : List Receipt) : List Nat :=
  let b := s.meter.bill
  let writes := (rs.map fun r => (r.sample.map (·.written)).getD 0).sum
  [s.localState.issued,b.calls,contextInput,b.input,b.cached,writes,b.output,
   Lifecycle.used s.localState,b.cost / 1000,b.extra / 1000]

-- Reducing String.length on the entire prompt in the kernel is expensive.
-- Count short fragments, then round only after combining the character counts.
@[coder_level 0] def chars (parts : List String) : Nat :=
  (parts.map String.length).sum

@[coder_level 0] theorem chars_join (parts : List String) :
    chars parts = (String.join parts).length := String.length_join.symm

-- Count string values, excluding JSON syntax. Reuse the first main request's
-- measured context and subtract only the removed item tokens.
@[coder_level 0] def context (budget room : Nat) : Nat × Nat :=
  let allowance := fun n => s!"Token budget: {budget}; remaining: {n}."
  let prompt := chars [
    "Pursue this session goal: verify the ledger\n\n",
    "Keep the full objective intact. Verify each requirement against ",
    "current evidence before calling update_goal with status complete. ",
    "Report concrete progress; unfinished work continues automatically. ",
    "Use get_goal after compaction. Only use blocked after the same ",
    "unavoidable blocker persists for three consecutive goal turns. ",
    "Explain the outcome before updating status. ", allowance budget]
  let note := chars [
    "[harness] Goal turn 2. Continue the user's active goal. ",
    "Recover the objective with get_goal if needed. ",
    "Take the next concrete step, verify results and use update_goal ",
    "when complete or genuinely blocked. ", allowance room]
  let replacement := chars [
    "The conversation history before this point was compacted ",
    "into the following summary:\n\n<summary>\n",
    "## Current Task (Early Messages)\nledger checkpoint\n</summary>"]
  let tokens := fun n : Nat => (n + 3) / 4
  let tail := "messageassistantoutput_textfirst section checkedmessagedeveloperinput_text".length + note
  let base := "messageuserinput_text".length + tail
  let before := first.call.input + tokens tail
  let removed := tokens (base + prompt) - tokens (base + replacement)
  (before,before - removed)

@[coder_level 0] def prices (r : Receipt) := [r.call.quote / 1000,r.charge.getD 0 / 1000]

@[coder_level 3] def beginState (budget : Nat) :=
  let s := step (AccountedGoal.start 17) (.boundary
    (.command (.replace ⟨9,17⟩ (some budget) .plain) {}) none)
  step s (.turn (main s ⟨first,[]⟩))

@[coder_level 3] def parts (s : Joint) :=
  SummaryBatch.plan s [(⟨none,true⟩,.response summary true)]

@[coder_level 4] def row (graph : Bool) (budget : Nat) : List Nat :=
  let s := beginState budget
  let room := budget - Lifecycle.used s.localState
  let (before,after) := context budget room
  let blocks := parts s
  let u := blocks.foldl next s
  let mid := [first] ++ blocks.flatMap Block.billed
  let job := main u ⟨last,[.update .complete]⟩
  let t := step u (.turn job)
  let wire := mid ++ receipts u (.turn job)
  let guard := SummaryGuard.check graph s u job
  let sent := guard.dispatched
  let active := Lifecycle.active u.localState
  let fault := guard.changed
  let prepared := guard.prepared
  let limited := t.localState.goal.any fun g => g.status == .budgetLimited
  let lastInput := if sent then last.call.input else first.call.input
  [graph.toNat,budget,wire.length,t.localState.issued,1 + prepared.toNat,1,t.meter.bill.calls,
   u.localState.issued,blocks.length,blocks.length,before,after,room,active.toNat,limited.toNat,
   (!sent).toNat,graph.toNat + fault.toNat,fault.toNat,3 + 2 * sent.toNat] ++
    (wire.flatMap prices).rightpad 6 0 ++ snapshot u first.call.input mid ++ snapshot t lastInput wire

end Coder.System.ActiveReplay

@[coder_level 4] def Coder.goalSummaryActive := [false,true].flatMap fun graph =>
  [123,124,300].map (System.ActiveReplay.row graph)

namespace Coder.System.ActiveReplay.Witness
open SummarySequence SettledTurns
open AccountedGoal (Joint)

@[coder_level 1] def fresh := AccountedGoal.start 17
@[coder_level 1] def launch (budget : Nat) := Cut.command
  (.command (.replace ⟨9,17⟩ (some budget) .plain) {}) none
@[coder_level 3] def start (budget : Nat) := MultiWindow.execute fresh (launch budget).actions
@[coder_level 3] def segment (budget : Nat) : Segment :=
  let h := AccountedGoal.advance (start budget) ⟨none,.dispatch true⟩
  let u := Posting.beginTurn h ⟨9,.active,some budget,0,1⟩ false
  ⟨none,true,[(.ask true,.send (Physical.stamp u))],{u with phase := .owed},⟨first,[]⟩⟩

@[coder_level 3] def path (budget : Nat) := [Block.span [launch budget,.delivered (segment budget)]]
@[coder_level 0] def q : Request := ⟨none,true⟩
@[coder_level 3] def halted := path 123 ++ parts (beginState 123) ++ [.refused q,.span [.denied none true]]

@[coder_level 3] theorem witness :
    let t := halted.foldl next fresh
    Run fresh halted ∧ MultiWindow.Ready 17 t ∧ halted.flatMap Block.billed = [first,summary] ∧
    t.localState.goal = some ⟨9,.budgetLimited,some 123,123,1⟩ ∧
    t.meter.bill.calls = 2 ∧ (∀ j, MultiWindow.admit t j = none) ∧
    Run fresh (path 124 ++ parts (beginState 124)) ∧
    (MultiWindow.admit ((path 124 ++ parts (beginState 124)).foldl next fresh)
      (main ((path 124 ++ parts (beginState 124)).foldl next fresh) ⟨last,[.update .complete]⟩)).isSome := by
  intro t
  have pre : ∀ n, n = 123 ∨ n = 124 → Run fresh (path n) := by
    intro n which
    let h := AccountedGoal.advance (start n) ⟨none,.dispatch true⟩
    let u := Posting.beginTurn h ⟨9,.active,some n,0,1⟩ false
    have delivery : Delivered (start n) (segment n) ⟨9,.active,some n,0,1⟩ := by
      refine ⟨?_,?_,⟨false,?_⟩,rfl,rfl⟩
      · rcases which with rfl|rfl <;> rfl
      · rcases which with rfl|rfl <;> rfl
      · exact .cons (e := (Physical.Event.ask true,Physical.Effect.send (Physical.stamp u))) rfl .nil
    exact ⟨⟨trivial,⟨_,delivery⟩,trivial⟩,trivial⟩
  have run : Run fresh halted := by
    rw [halted,SummarySequence.split,SummarySequence.split]
    exact ⟨⟨pre _ (by decide),SummaryBatch.run (beginState 123) _⟩,rfl,⟨(by intro impossible; cases impossible),trivial⟩,trivial⟩
  have off : Lifecycle.active t.localState = false := rfl
  refine ⟨run,(SummarySequence.history (MultiWindow.initial 17) run).1,rfl,rfl,rfl,
    fun j => (MultiWindow.stopped off j).2,?_,rfl⟩
  rw [SummarySequence.split]
  exact ⟨pre _ (by decide),SummaryBatch.run (beginState 124) _⟩

end Coder.System.ActiveReplay.Witness
