import Coder.System.WireTrail

/-! Trace positions, not just counts. Every posting must be preceded by a
matching paid response, itself preceded by a permitted physical launch. -/
namespace Coder.System.OwnerTrail
open Ownership

@[coder_level 3] theorem locate {α : Type} (f : State → Action → List α)
    {z : α} {s : State} {xs : List Action} (found : z ∈ collect f s xs) :
    ∃ pre a rest t, xs = pre ++ a :: rest ∧
      attempt (pre.foldl Ownership.next s) a = some t ∧ z ∈ f (pre.foldl Ownership.next s) a := by
  induction xs generalizing s with
  | nil => simp [collect] at found
  | cons a xs ih =>
    rw [collect,List.mem_append] at found
    rcases found with here | later
    · cases h : attempt s a with
      | none => simp [h] at here
      | some t => exact ⟨[],a,xs,t,rfl,h,by simpa [h] using here⟩
    · obtain ⟨pre,b,rest,t,eq,hit,mem⟩ := ih later
      exact ⟨a :: pre,b,rest,t,by rw [eq]; rfl,hit,mem⟩

@[coder_level 3] def atCut (sel : Selection) (xs : List Action) := xs.foldl Ownership.next (initial sel)

@[coder_level 3] theorem payment (sel : Selection) (xs : List Action) (r : Answer)
    (due : r ∈ debt (atCut sel xs)) :
    ∃ pre mid t, xs = pre ++ .response r.source (.paid r) :: mid ∧
      observe (atCut sel pre) r.source (.paid r) = some t := by
  have paidMem : r ∈ collect (fun _ => paid) (initial sel) xs := by
    rw [(ordered sel xs).1]
    exact List.mem_append.mpr (.inr due)
  obtain ⟨pre,a,mid,t,eq,hit,mem⟩ := locate _ paidMem
  cases a <;> simp [paid] at mem
  rename_i x outcome
  cases outcome <;> simp at mem
  subst r
  obtain ⟨p,q,_,_,upd,_⟩ := observed hit
  simp [update] at upd
  rw [← upd.1.1] at eq hit
  exact ⟨pre,mid,t,eq,hit⟩

@[coder_level 3] theorem provenance (sel : Selection) (xs : List Action) (r : Answer)
    (entry : r ∈ (atCut sel xs).journal) :
    ∃ pre mid gap rest u v t,
      let reply := pre ++ .send r.source :: mid
      let book := reply ++ .response r.source (.paid r) :: gap
      xs = book ++ .settle :: rest ∧
      launch (atCut sel pre) r.source = some u ∧ Permit (atCut sel pre) (.send r.source) ∧
      observe (atCut sel reply) r.source (.paid r) = some v ∧
      post (atCut sel book) = some t ∧ t.journal = (atCut sel book).journal ++ [r] := by
  have mem : r ∈ collect booked (initial sel) xs := by rw [← (ordered sel xs).2.2.1]; exact entry
  obtain ⟨book,a,rest,t,allEq,postHit,debit⟩ := locate _ mem
  cases a <;> simp [booked] at debit
  obtain ⟨reply,gap,v,eq,replyHit⟩ := payment sel book r debit
  have wireMem : r.source ∈ collect sends (initial sel) reply := by
    rw [prior sel reply _ _ replyHit]; simp
  obtain ⟨pre,a,mid,u,wireEq,sendHit,src⟩ := locate _ wireMem
  cases a <;> simp [sends] at src
  subst_vars
  have valid := (history (start sel) pre).1
  refine ⟨pre,mid,gap,rest,u,v,t,rfl,sendHit,(accepted valid sendHit).1,replyHit,postHit,?_⟩
  obtain ⟨_,_,_,p,x,e,c,_,_,j,_⟩ := posted (history (start sel) _).1 postHit
  simp only [debt,e,Option.map_some,c,List.mem_singleton] at debit
  subst x; exact j

end Coder.System.OwnerTrail
