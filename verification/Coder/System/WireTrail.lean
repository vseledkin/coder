import Coder.System.OwnerTrail

/-! A response is consumed at most once by the exact outstanding exchange.
Unknown outcomes end the wait but do not authorize a fresh attempt. -/
namespace Coder.System.OwnerTrail
open Ownership

@[coder_level 1] def flight (s : State) : List Exchange :=
  match s.outstanding.map Open.channel with
  | some (.waiting x) => [x]
  | _ => []

@[coder_level 1] def sends (_ : State) : Action → List Exchange
  | .send x => [x]
  | _ => []

-- Use the answer's own source, not the enclosing callback label.
@[coder_level 2] def returns (_ : State) : Action → List Exchange
  | .response _ (.paid r) => [r.source]
  | .response x .declined | .response x .unknown => [x]
  | _ => []

@[coder_level 3] theorem transport {s t : State} (ok : Coherent s) {a : Action}
    (h : attempt s a = some t) :
    flight s ++ sends s a = returns s a ++ flight t := by
  cases a with
  | edit i =>
    simp only [attempt,Option.some.injEq] at h; subst t
    simp [flight,command,sends,returns]
  | rotate policy =>
    simp only [attempt,Option.some.injEq] at h; subst t
    simp [flight,change,sends,returns]
  | reserve cap q =>
    obtain ⟨_,idle,_,_,out,_⟩ := issued ok h
    simp [sends,returns,flight,idle,out]
  | send x =>
    obtain ⟨p,e,c,_,_,rfl⟩ := launched h
    simp [sends,returns,flight,e,c]
  | response x outcome =>
    obtain ⟨p,q,e,c,u,rfl⟩ := observed h
    cases outcome <;> simp [update] at u
    · subst q; simp [sends,returns,flight,e,c]
    · subst q; simp [sends,returns,flight,e,c]
    · obtain ⟨⟨rfl,_⟩,rfl⟩ := u; simp [sends,returns,flight,e,c]
  | settle =>
    obtain ⟨_,idle,_,p,r,e,c,_⟩ := posted ok h
    simp [sends,returns,flight,idle,e,c]
  | branch b g =>
    obtain ⟨_,_,idle,none,_⟩ := child ok h
    simp [sends,returns,flight,idle,none]

@[coder_level 3] theorem wire {s : State} (ok : Coherent s) (xs : List Action) :
    flight s ++ collect sends s xs = collect returns s xs ++ flight (xs.foldl Ownership.next s) := by
  induction xs generalizing s with
  | nil => simp [collect]
  | cons a xs ih =>
    cases h : attempt s a with
    | none => simpa [collect,Ownership.next,h] using ih ok
    | some u =>
      have balance := ih (accepted ok h).2
      simp only [List.foldl_cons,collect,Ownership.next,h,Option.isSome_some,ite_true,Option.getD_some]
      rw [← List.append_assoc,transport ok h,List.append_assoc,balance,List.append_assoc]

@[coder_level 3] theorem prior (sel : Selection) (xs : List Action) (x : Exchange) (a : Outcome)
    {t : State} (hit : observe (xs.foldl Ownership.next (initial sel)) x a = some t) :
    let s := initial sel
    collect sends s xs = collect returns s xs ++ [x] := by
  intro s
  have ok := wire (start sel) xs
  obtain ⟨p,_,e,c,_⟩ := observed hit
  have waiting : flight (xs.foldl Ownership.next (initial sel)) = [x] := by
    simp [flight,e,c]
  rw [waiting] at ok
  exact ok

end Coder.System.OwnerTrail
