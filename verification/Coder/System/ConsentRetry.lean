import Coder.System.DialogTrail
import Coder.System.PinRenew

/-! Direct switch to an explicit plan, then one logical invocation on the
converted chat. No other chat edits. Account actions can interleave at every
cut, including inside the first credential check. No physical send claim. -/
namespace Coder.System.ConsentRetry
open KeyHistory SplitLogin SubjectTrail DialogTrail
open PendingDestination (Context Pending beginDialog finish carries)
open PinRenew (Call Session Mint)

@[coder_level 3] structure Cut where
  initial : Store
  chat : Connection.State
  context : Context
  pre : List Action
  pending : Pending
  label : List Action
  wait : List Action
  answer : PendingDestination.Answer

@[coder_level 3] def chatAt (x : Cut) :=
  (finish (screen x.initial x.pending x.pre x.label x.wait) x.answer).chat

-- Keep pending slots from the original execution, not just its store.
@[coder_level 3] def openRequest (x : Cut) : Option Session := do
  if (chatAt x).route.identity ≠ plan.identity then none else
    some {world := run (init x.initial) (x.pre ++ x.label ++ x.wait)}

@[coder_level 3] theorem consent (x : Cut) (s : Session)
    (began : beginDialog x.context ⟨read x.initial x.pre,x.chat⟩ = some x.pending)
    (started : openRequest x = some s) :
    x.answer = .switch ∧ carries x.chat ∧ chatAt x = converted x.chat ∧
    s = {world := run (init x.initial) (x.pre ++ x.label ++ x.wait)} := by
  obtain ⟨_,other,_,same,_⟩ := (PendingDestination.begin_iff _ _ _).mp began
  change x.chat.route.identity ≠ plan.identity at other
  change x.pending.chat = x.chat at same
  have h : x.answer = .switch ∧ carries x.chat := by
    cases a : x.answer <;> cases c : carries x.chat <;>
      simp [openRequest,chatAt,finish,screen,PendingDestination.outcome,same,a,c,other] at started ⊢
  have eq : chatAt x = converted x.chat := by
    unfold chatAt; rw [h.1]; exact carry _ _ _ _ _ _ _ began h.2
  exact ⟨h.1,h.2,eq,by simpa [openRequest,eq,converted,eq_comm] using started⟩

-- The destination is fixed by consent; the subject is fixed by the first
-- successful request check, not by the dialog or by the ready check.
@[coder_level 4] theorem isolation (x : Cut) (s : Session)
    (began : beginDialog x.context ⟨read x.initial x.pre,x.chat⟩ = some x.pending)
    (off : select x.initial = none) (started : openRequest x = some s)
    (before gap : List Action) (m : Mint) (i k : Nat)
    (sent : (PinRenew.step s (.outer before gap m)).2 = some (.dispatch (.plan i) (some k))) :
    let t := (PinRenew.step s (.outer before gap m)).1
    let past := x.pre ++ x.label ++ x.wait ++ before
    x.answer = .switch ∧ chatAt x = converted x.chat ∧
    Authorized x.initial x.pre x.pending.sampled ∧ Authorized x.initial past i ∧
    Authorized x.initial (past ++ gap) i ∧
    t.world.slot = (run (init x.initial) (past ++ gap)).slot ∧
    t.ticket = some (i,k) ∧
    (∀ (es : List Call) e source bearer,
      (PinRenew.step (PinRenew.walk t es) e).2 = some (.dispatch source bearer) →
      source = .plan i) := by
  obtain ⟨yes,_,convertedChat,rfl⟩ := consent x s began started
  intro t past
  have origin (xs : List Action) (j : Nat) (hit : select (read x.initial xs) = some j) :
      Authorized x.initial xs j := by
    rcases lineage _ _ _ hit with live | ok
    · have bad : select x.initial = some j := first live; rw [off] at bad; contradiction
    · exact ok
  obtain ⟨sel,live,_,ticket,slots,_⟩ := PinRenew.outerCut sent
  refine ⟨yes,convertedChat,origin _ _ ((PendingDestination.begin_iff _ _ _).mp began).1,
    origin _ _ ?_,origin _ _ ?_,?_,ticket,fun es e source bearer later =>
      (PinRenew.same es sent later).symm⟩
  · simpa only [DialogTrail.read,past,run,List.foldl_append] using sel
  · simpa only [DialogTrail.read,past,run,List.foldl_append] using live
  · simpa only [t,past,run,List.foldl_append] using slots

namespace Controls
open KeyHistory.Controls (start)
open DialogTrail.Controls (past pending)
open SplitLogin.Controls (returning)
open PinRenew.Controls (deny refresh)

@[coder_level 3] def shown : Cut := ⟨start.auth,start.chat,{},past,pending,[],[],.switch⟩
@[coder_level 2] def late : List Action := [.finish 7 returning]

-- Slide the same completion across selection, mint, and the first 401.
-- Waiting until the second check cannot transfer the original pin to A.
@[coder_level 4] theorem windows :
    let s : Session := {world := run (init start.auth) past}
    let first := PinRenew.step s (.outer [] [] deny)
    let again := PinRenew.step first.1 (.inner [] refresh)
    let second := PinRenew.step first.1 (.inner late refresh)
    beginDialog shown.context ⟨read shown.initial shown.pre,shown.chat⟩ = some shown.pending ∧
    openRequest shown = some s ∧ openRequest {shown with answer := .keep} = none ∧
    (PinRenew.step s (.outer late [] deny)).2 = some (.dispatch (.plan 1) (some 30)) ∧
    (PinRenew.step s (.outer [] late deny)).2 = some (.refuse .unavailable) ∧
    first.2 = some (.dispatch (.plan 2) (some 20)) ∧ first.1.ticket = some (2,20) ∧
    again.2 = some (.dispatch (.plan 2) (some 12)) ∧ again.1.ticket = none ∧
    second.2 = some (.refuse .unavailable) ∧ second.1.gate = ⟨some (.plan 2),true⟩ ∧
    select second.1.world.store = some 1 ∧
    (PinRenew.step second.1 (.outer [] [] deny)).2 = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Controls
end Coder.System.ConsentRetry
