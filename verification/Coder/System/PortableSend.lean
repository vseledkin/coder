import Coder.System.ConsentRetry

/-! One explicit prompt on a converted chat. Compare normalized dispatch
intents, not byte encodings, timing, automatic submissions or peer delivery.
An empty portable projection can itself affect the preservation guard. -/
namespace Coder.System.PortableSend
open ConsentRetry KeyHistory DialogTrail
open PendingDestination (beginDialog carries)
open PinRenew (Call)

-- Include the recipient and sensitive content in the observation. In
-- particular, take items from the actual post-dialog state, not `convert`.
@[coder_level 3] def envelope (x : Cut) (text : Nat) (es : List Call) (e : Call) :
    Option (Nat × Nat × List Connection.Item) :=
  match openRequest x with
  | none => none
  | some s => match (PinRenew.step (PinRenew.walk s es) e).2 with
    | some (.dispatch (.plan i) (some k)) => some (i,k,(chatAt x).items ++ [.user text])
    | _ => none

@[coder_level 4] theorem exact_items (x : Cut) (text : Nat) (es : List Call) (e : Call)
    (began : beginDialog x.context ⟨read x.initial x.pre,x.chat⟩ = some x.pending)
    {i k items} (sent : envelope x text es e = some (i,k,items)) :
    x.answer = .switch ∧ items = Connection.convert x.chat.items ++ [.user text] ∧
    Connection.Item.privateReasoning ∉ items ∧ Connection.Item.opaqueState ∉ items := by
  cases h : openRequest x with
  | none => simp [envelope,h] at sent
  | some s =>
    obtain ⟨yes,_,changed,_⟩ := consent x s began h
    have eq : items = Connection.convert x.chat.items ++ [.user text] := by
      simp only [envelope,h,changed,converted] at sent
      split at sent <;> cases sent; rfl
    exact ⟨yes,eq,by simp [eq,(Connection.portable _).1],by simp [eq,Connection.no_opaque]⟩

@[coder_level 3] theorem opening (x : Cut)
    (began : beginDialog x.context ⟨read x.initial x.pre,x.chat⟩ = some x.pending)
    (valid : carries x.chat) :
    openRequest x = if x.answer = .switch then
        some {world := SplitLogin.run (SplitLogin.init x.initial) (x.pre ++ x.label ++ x.wait)}
      else none := by
  by_cases yes : x.answer = .switch
  · have eq : chatAt x = converted x.chat := by
      unfold chatAt; rw [yes]; exact carry _ _ _ _ _ _ _ began valid
    simp [openRequest,eq,converted,yes]
  · rw [ite_eq_right yes]; cases h : openRequest x with
    | none => rfl
    | some s => exact (yes (consent x s began h).1).elim

-- Both chats passed the opening guard, not necessarily with the same
-- retained history, age, draft or origin. Require the same preservation
-- decision; otherwise an empty and a private-only chat can differ.
@[coder_level 4] theorem independent (x y : Cut)
    (hx : beginDialog x.context ⟨read x.initial x.pre,x.chat⟩ = some x.pending)
    (hy : beginDialog y.context ⟨read y.initial y.pre,y.chat⟩ = some y.pending)
    (vx : carries x.chat) (vy : carries y.chat)
    (publicItems : Connection.convert x.chat.items = Connection.convert y.chat.items)
    (store : x.initial = y.initial) (choice : x.answer = y.answer)
    (schedule : x.pre ++ x.label ++ x.wait = y.pre ++ y.label ++ y.wait)
    (text : Nat) (es : List Call) (e : Call) :
    envelope x text es e = envelope y text es e := by
  have same : openRequest x = openRequest y := by
    rw [opening x hx vx,opening y hy vy,choice,store,schedule]
  cases h : openRequest y with
  | none => simp [envelope,same,h]
  | some s =>
    have ax := (consent x s hx (same.trans h)).2.2.1
    have ay := (consent y s hy h).2.2.1
    simp [envelope,same,h,ax,ay,converted,publicItems]

namespace Controls
open ConsentRetry.Controls (shown)
open PinRenew.Controls (deny refresh)

@[coder_level 3] def vary (items : List Connection.Item) (draft : Nat) : Cut :=
  let c := {shown.chat with items, draft := some draft}
  {shown with chat := c,context := {resumed := true},pending := {shown.pending with chat := c}}

@[coder_level 3] theorem reachable (items : List Connection.Item) (draft : Nat) :
    let x := vary items draft
    beginDialog x.context ⟨read x.initial x.pre,x.chat⟩ = some x.pending := by rfl

@[coder_level 4] theorem contrast :
    let x := vary [] 5
    let y := vary [.privateReasoning] 6
    let z := vary [.user 9,.opaqueState,.privateReasoning] 7
    let e : Call := .outer [] [] deny
    Connection.convert x.chat.items = Connection.convert y.chat.items ∧
    envelope x 3 [] e = some (2,20,[.user 3]) ∧ envelope y 3 [] e = none ∧
    envelope z 3 [e] (.inner [] refresh) = some (2,12,[.user 9,.user 3]) ∧
    envelope {z with answer := .keep} 3 [] e = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end Controls
end Coder.System.PortableSend
