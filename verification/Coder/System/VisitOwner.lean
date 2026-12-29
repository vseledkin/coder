import Coder.System.RetryChain

/-! One reviewed synchronous invocation. Keep visit admission distinct from
logical reservation and physical sends. The host may poll policy while the
request is live. No graph callback advances past an unanswered request. -/
namespace Coder.System.VisitOwner
open Ownership BindingTrail
open VisitTrail (Visit Key Event)
open OwnerChallenge (asks ask books)

@[coder_level 2] structure Joint where
  host : Path
  vm : VisitTrail.State

@[coder_level 2] inductive Input where
  | graph (e : Event)
  | writer (a : Action)

@[coder_level 2] def init (sel : Selection) : Joint := ⟨startAt sel,{}⟩

@[coder_level 2] def ids (s : State) := ((asks s).filterMap Question.visit).map Visit.id

@[coder_level 2] def Active (vm : VisitTrail.State) (q : Question) : Prop :=
  ∃ v, vm.stack = [v] ∧ v.agent = "Coder" ∧ v.site = "ask" ∧ q.visit = some v

@[coder_level 2] def enabled (j : Joint) : Action → Bool
  | .reserve _ q => match j.vm.stack with
    | [v] => v.agent == "Coder" && v.site == "ask" && q.visit == some v &&
        !((ids j.host.live).contains v.id)
    | _ => false
  | .branch .. => false
  | _ => true

@[coder_level 3] def apply (k : Key) (j : Joint) : Input → Option Joint
  | .graph e => if j.host.live.outstanding.isNone then
      (VisitTrail.step k j.vm e).map fun vm => {j with vm} else none
  | .writer a => if enabled j a then some {j with host := advance j.host a} else none

@[coder_invariant, coder_level 3] def Aligned (k : Key) (j : Joint) : Prop :=
  Valid j.host ∧ VisitTrail.Valid k j.vm ∧ (ids j.host.live).Nodup ∧
    (∀ q ∈ asks j.host.live, ∃ v ∈ j.vm.started, q.visit = some v) ∧
    (∀ p, j.host.live.outstanding = some p → Active j.vm p.question)

variable {k : Key} {j u : Joint} {a : Action} {e : Input}

@[coder_level 3] theorem start (sel : Selection) (k : Key) : Aligned k (init sel) := by
  exact ⟨initial_valid sel,VisitTrail.initial k,List.nodup_nil,by simp [asks,init,startAt,initial],
    by simp [init,startAt,initial]⟩

@[coder_level 2] theorem guard {q : Question} {cap : Option Nat}
    (go : enabled j (.reserve cap q) = true) :
    Active j.vm q ∧ ∃ v, j.vm.stack = [v] ∧ q.visit = some v ∧ v.id ∉ ids j.host.live := by
  simp only [enabled] at go
  split at go
  · rename_i v eq
    simp at go
    exact ⟨⟨v,eq,go.1.1.1,go.1.1.2,go.1.2⟩,v,eq,go.1.2,go.2⟩
  · contradiction

@[coder_level 3] theorem committed (ok : Aligned k j) (go : enabled j a = true)
    {t : State} (hit : attempt j.host.live a = some t) :
    (ids t).Nodup ∧ (∀ q ∈ asks t, ∃ v ∈ j.vm.started, q.visit = some v) ∧
    (∀ p, t.outstanding = some p → Active j.vm p.question) := by
  obtain ⟨host,valid,unique,admitted,held⟩ := ok
  have log := (books host.1 hit).1
  by_cases new : ask a = none
  · have eq : asks t = asks j.host.live := by simpa [new] using log
    refine ⟨by simpa [ids,eq] using unique,by rw [eq]; exact admitted,?_⟩
    intro p slot
    cases a with
    | edit i | rotate i => simp only [attempt,Option.some.injEq] at hit; subst t; exact held _ slot
    | reserve _ _ => cases new
    | send x => obtain ⟨o,h,_,_,_,rfl⟩ := launched hit; cases slot; exact held o h
    | response x outcome =>
      obtain ⟨o,v,h,_,upd,rfl⟩ := observed hit
      cases slot; cases outcome <;> simp [update] at upd
      all_goals first | subst p | obtain ⟨_,rfl⟩ := upd
      all_goals exact held o h
    | settle => rw [(posted host.1 hit).2.1] at slot; contradiction
    | branch _ _ => cases go
  · cases a <;> try exact absurd rfl new
    rename_i cap q
    obtain ⟨active,v,top,label,unused⟩ := guard go
    have mem : v ∈ j.vm.started := valid.2.2.2.mem_iff.mp (by simp [top])
    have add : asks t = asks j.host.live ++ [q] := log
    refine ⟨?_,?_,?_⟩
    · have eq : ids t = ids j.host.live ++ [v.id] := by simp [ids,add,label]
      rw [eq,List.nodup_append]
      refine ⟨unique,by simp,?_⟩
      intro i hi other mem eq
      exact unused (by rw [←List.mem_singleton.mp mem,←eq]; exact hi)
    · intro r h
      rw [add,List.mem_append,List.mem_singleton] at h
      rcases h with old | rfl
      · exact admitted _ old
      · exact ⟨v,mem,label⟩
    · intro p slot; rw [(issued host.1 hit).2.2.2.2.1] at slot; cases slot; exact active

@[coder_level 3] theorem preserve (ok : Aligned k j) (hit : apply k j e = some u) : Aligned k u := by
  cases e with
  | graph v =>
    simp [apply] at hit
    obtain ⟨idle,t,vm,rfl⟩ := hit
    obtain ⟨well,starts,_⟩ := VisitTrail.one ok.2.1 vm
    refine ⟨ok.1,well,ok.2.2.1,?_,by simp [idle]⟩
    intro q mem
    obtain ⟨x,m,h⟩ := ok.2.2.2.1 _ mem
    exact ⟨x,by simp [starts,m],h⟩
  | writer a =>
    simp [apply] at hit
    obtain ⟨go,rfl⟩ := hit
    refine ⟨BindingTrail.preserve ok.1 a,ok.2.1,?_⟩
    cases h : allow j.host a with
    | none => simpa [advance,h] using ok.2.2
    | some t => simpa [advance,h] using committed ok go (base h).2

end Coder.System.VisitOwner
