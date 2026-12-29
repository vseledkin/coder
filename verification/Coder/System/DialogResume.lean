import Coder.System.DialogReplay

/-! The retained prompt belongs to the conversation, not to a credential.
Fresh invocation after logout and a later sign-in. The live request fails
before mint; account edits during reopen use fresh browser attempts. -/
namespace Coder.System.DialogReplay
open KeyHistory SplitLogin SubjectTrail DialogTrail
open PendingDestination (beginDialog Context Pending carries finish)

@[coder_level 3] theorem refused (s : State) (planOnly : s.chat.route = plan)
    (gone : select s.auth = none) :
    wire s = none ∧ submit s = {s.chat with items := s.chat.items ++ [.user 3]} := by
  have stop : wire s = none := by
    simp [wire,route,planOnly,request,source,gone,RequestPin.step,RequestPin.check]
  exact ⟨stop,by simp [submit,stop]⟩

@[coder_level 3] theorem selected (s : State) (planOnly : s.chat.route = plan)
    (i : Nat) (sent : wire s = some i) : select s.auth = some i := by
  simp only [wire,route,planOnly,↓reduceIte,show (2 : Nat) ≠ 1 by decide] at sent
  split at sent
  · rename_i g j k checked
    cases sent
    obtain ⟨id,_,_,sel,_,_,eq,_⟩ := dispatch _ _ _ _ _ _ _ checked
    cases eq; exact sel
  · contradiction

-- No private records and no invented answer from the failed prompt.
-- The replacement cannot be a bare refresh or a still-set plan bit.
@[coder_level 4] theorem reopened (s : Store) (chat : Connection.State) (m : Context)
    (pre label wait : List Action) (p : Pending)
    (started : beginDialog m ⟨read s pre,chat⟩ = some p) (ok : carries chat)
    (xs : List Action) (i : Nat) :
    let live := finish (screen s p pre label (wait ++ [.logout])) .switch
    let next : State := ⟨read live.auth xs,submit live⟩
    wire live = none ∧ next.chat.route = plan ∧ next.chat.epoch = chat.epoch + 1 ∧
    next.chat.calls = chat.calls ∧ next.chat.items = Connection.convert chat.items ++ [.user 3] ∧
    Connection.Item.privateReasoning ∉ next.chat.items ∧ Connection.Item.opaqueState ∉ next.chat.items ∧
    (wire next = some i → Authorized live.auth xs i) := by
  intro live next
  have moved : live.chat = converted chat := carry _ _ _ _ _ _ _ started ok
  have gone : select live.auth = none := by
    simp only [live,finish,screen,DialogTrail.read,run,List.foldl_append,List.foldl_cons,List.foldl_nil,step]
    exact (cleared _).2.1
  obtain ⟨no,kept⟩ := refused live (by rw [moved]; rfl) gone
  have saved : next.chat = {converted chat with items := Connection.convert chat.items ++ [.user 3]} := by
    change submit live = _
    rw [kept,moved]; rfl
  have planOnly : next.chat.route = plan := by rw [saved]; rfl
  refine ⟨no,planOnly,by rw [saved];rfl,by rw [saved];rfl,by rw [saved],?_,?_,?_⟩
  · simp [saved,(Connection.portable chat.items).1]
  · simp [saved,Connection.no_opaque]
  · intro hit
    rcases lineage live.auth xs i (selected next planOnly i hit) with old | current
    · have bad : select live.auth = some i := SubjectTrail.first (s := init live.auth) old
      rw [gone] at bad; contradiction
    · exact current

@[coder_level 3] theorem contrast :
    let x := dialog .logout
    let d := screen x.initial x.pending x.pre x.label x.wait
    let a := finish d .switch
    let b := finish d .keep
    let store := read a.auth replacement
    beginDialog x.context ⟨x.initial,x.chat⟩ = some x.pending ∧
    d.label = .planMethod ∧ b.auth = a.auth ∧ wire a = none ∧ wire b = some 0 ∧
    (submit a).items = [.user 1,.answer 2,.user 3] ∧
    (submit b).items = original.items ++ [.user 3,.answer 4] ∧
    wire ⟨store,submit a⟩ = some 2 ∧ wire ⟨store,submit b⟩ = some 0 ∧
    (submit a).calls = 1 ∧ (submit b).calls = 2 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Coder.System.DialogReplay
