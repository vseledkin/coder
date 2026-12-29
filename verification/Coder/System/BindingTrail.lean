import Coder.System.OwnerChallenge

/-! Monitor a single branch lineage. No claim that the Rust allocator implements
this monitor. Repeated local opens are not allocations. Only a successful fork
extends the list of bindings, and rejected proposals remain visible stutters. -/
namespace Coder.System.BindingTrail
open Ownership OwnerChallenge

@[coder_level 2] structure Path where
  live : State
  used : List Binding

@[coder_level 2] def startAt (sel : Selection) : Path := ⟨initial sel,[sel.binding]⟩

@[coder_level 1] def destination : Action → List Binding
  | .branch b _ => [b]
  | _ => []

@[coder_level 2] def fresh (p : Path) : Action → Bool
  | .branch b _ => !(p.used.contains b)
  | _ => true

@[coder_level 3] def allow (p : Path) (a : Action) : Option State :=
  if fresh p a then attempt p.live a else none

@[coder_level 3] def advance (p : Path) (a : Action) : Path :=
  match allow p a with
  | none => p
  | some s => ⟨s,destination a ++ p.used⟩

-- Each accepted event projects to the original implementation of attempt.
@[coder_level 3] def projected (p : Path) : List Action → List Action
  | [] => []
  | a :: xs => (if (allow p a).isSome then [a] else []) ++ projected (advance p a) xs

@[coder_invariant, coder_level 3] def Valid (p : Path) : Prop :=
  Coherent p.live ∧ p.live.selection.binding ∈ p.used ∧ p.used.Nodup

@[coder_level 3] theorem initial_valid (sel : Selection) : Valid (startAt sel) :=
  ⟨start sel,by simp [startAt,initial],by simp [startAt]⟩

variable {p : Path} {a : Action} {t : State}

@[coder_level 3] theorem base (hit : allow p a = some t) :
    fresh p a = true ∧ attempt p.live a = some t := by simpa [allow] using hit

@[coder_level 3] theorem move (hit : attempt p.live a = some t) :
    t.selection.binding ∈ destination a ++ [p.live.selection.binding] := by
  cases a with
  | edit i | rotate i => simp only [attempt,Option.some.injEq] at hit; subst t; exact .head _
  | reserve cap q =>
    simp only [attempt,issue] at hit; split at hit <;> cases hit; exact .head _
  | send x => obtain ⟨_,_,_,_,_,rfl⟩ := launched hit; exact .head _
  | response x o => obtain ⟨_,_,_,_,_,rfl⟩ := observed hit; exact .head _
  | settle =>
    cases e : p.live.outstanding with
    | none => simp [attempt,post,e] at hit
    | some slot =>
      cases c : slot.channel <;> simp [attempt,post,e,c] at hit
      subst t; exact .head _
  | branch b g => simp [attempt,install] at hit; obtain ⟨_,rfl⟩ := hit; exact .head _

@[coder_level 3] theorem preserve (ok : Valid p) (a : Action) : Valid (advance p a) := by
  cases h : allow p a with
  | none => simpa [advance,h] using ok
  | some t =>
    obtain ⟨new,hit⟩ := base h
    simp only [advance,h,Valid]
    refine ⟨(accepted ok.1 hit).2,?_,?_⟩
    · rcases List.mem_append.mp (move hit) with inside | same
      · exact List.mem_append.mpr (.inl inside)
      · rw [List.mem_singleton.mp same]; exact List.mem_append.mpr (.inr ok.2.1)
    · cases a <;> simp_all [destination,fresh,ok.2.2]

@[coder_level 3] theorem project (ok : Valid p) (xs : List Action) :
    let endPath := xs.foldl advance p
    let ys := projected p xs
    Valid endPath ∧ endPath.live = ys.foldl Ownership.next p.live ∧
      taken p.live ys = ys ∧ ∀ b ∈ p.used, ∀ k, Action.branch b k ∉ ys := by
  induction xs generalizing p with
  | nil => simp [projected,taken,ok]
  | cons a xs ih =>
    cases h : allow p a with
    | none => simpa [projected,h,advance] using ih ok
    | some t =>
      obtain ⟨new,hit⟩ := base h
      obtain ⟨valid,sim,took,old⟩ := ih (preserve ok a)
      have live : (advance p a).live = t := by simp [advance,h]
      rw [live] at sim took
      simp only [projected,h,Option.isSome_some,ite_true,List.singleton_append,List.foldl_cons]
      refine ⟨valid,by simpa [Ownership.next,hit] using sim,by simp [taken,hit,Ownership.next,took],?_⟩
      intro b seen k mem
      rcases List.mem_cons.mp mem with eq | later
      · subst a; simp [fresh,seen] at new
      · exact old b (by simp [advance,h,seen]) k later

@[coder_level 3] theorem no_revival {g : Grant} (ok : Valid p) (old : expired p.live g)
    (seen : g.binding ∈ p.used) (xs : List Action) :
    expired (xs.foldl advance p).live g ∧ g ∉ (projected p xs).filterMap newWork := by
  obtain ⟨_,sim,took,never⟩ := project ok xs
  have step := expired_suffix ok.1 old (projected p xs) (by rw [took]; exact never _ seen)
  rw [sim]; rwa [took] at step

open OwnerChallenge.Checks in
@[coder_level 4] theorem witness :
    let p := startAt sel
    let startChild := paidOnce ++ [.rotate none,.branch other 11]
    let child := startChild.foldl advance p
    projected p startChild = startChild ∧ child.live.selection.binding = other ∧
    child.live.journal = [r 0] ∧ allow child (.branch home 9) = none ∧
    (again.foldl advance p).live.selection.binding = other ∧
    (again.foldl advance p).live.outstanding = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Coder.System.BindingTrail
