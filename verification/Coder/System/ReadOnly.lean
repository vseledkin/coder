import Coder.System.Observe
import Coder.System.GoalResume
import Coder.Sigil.Provider

/-! Projection of a Full goal, limited to entry and Send starts, successful
local persistence and a measured second envelope. No queued input, repair,
retry, or summary. The sampled point precedes console parking on refusal. -/
namespace Coder.System.ReadOnly
open Session Observe

@[coder_level 0] inductive Watch | off | live | late | lost
  deriving DecidableEq

-- The second response contains a completion call. A refusal suppresses
-- both the call and its result but not the independently reported usage.
@[coder_level 1] def calls (refusal : Bool) :=
  let reply : SigilProvider.Reply := if refusal then .refusal "update_goal" else .answer "update_goal"
  reply.visible

@[coder_level 3] def work (refusal : Bool) :=
  let cfg := {fixture 100 with limit := 2}
  let first := advance cfg true {state := Session.initial cfg} (GoalResume.billed .progress 1)
  let update := if (calls refusal).isEmpty then Goal.Update.progress else .complete
  advance cfg true first (GoalResume.billed update 1)

@[coder_level 3] theorem settled (refusal : Bool) :
    let t := work refusal
    Reachable (machine {fixture 100 with limit := 2}) t.state ∧
    t.journal = [10,20,30,20] ∧ t.state.goal.used = 54 ∧
    t.state.goal.status = (if refusal then .active else .complete) ∧
    (calls refusal).length = (!refusal).toNat := by
  refine ⟨advance_reachable _ _ _ _ (advance_reachable _ _ _ _ (.start ⟨rfl,by simp [Admissible,fixture]⟩)),?_⟩
  cases refusal <;> decide

-- Densely renumber just the selected flat roots. Late opt-in occurs
-- inside the last Send; dropping the reader leaves one observed Send start.
@[coder_level 3] def seen (watch : Watch) (sends : Nat) : List Nat :=
  let g : ScopeAttach.Guard := ⟨true,true,true,true,true,true,true,true⟩
  let t := Observe.initial 1
  let t := if watch = .live ∨ watch = .lost then attach t g else t
  let enter := capture (capture t ⟨1,1,1,0⟩ false) ⟨2,1,1,0⟩ false
  let entries := enter.feed.source.largest
  let done := (List.range sends).foldl (fun u i =>
    let v : ScopeAttach.Visit := ⟨12,i+2,0⟩
    let opened := capture u ⟨1,v⟩ false
    let observed := if watch = .late ∧ i+1 = sends then attach opened g else opened
    capture observed ⟨2,v⟩ (decide (watch = .lost))) enter
  let live := decide (done.link = .live)
  [entries,done.feed.source.largest - entries,live.toNat,if live then sends else 0,live.toNat]

@[coder_level 4] def row (refusal : Bool) (watch : Watch) :=
  let t := work refusal
  let tools := (calls refusal).length
  let n := t.offers.length
  let reminders := t.journal.count 30
  let items := 1 + 1 + reminders + 2 * tools
  [watch.ctorIdx,refusal.toNat,n,reminders,tools,t.journal.count 20,t.state.goal.used,
    (t.state.goal.status == .complete).toNat,items] ++ seen watch n

end Coder.System.ReadOnly

@[coder_level 4] def Coder.scopeReadOnly := [false,true].flatMap fun refusal =>
  [.off,.live,.late,.lost].map (System.ReadOnly.row refusal)
