import Coder.System.PeerReplay

/-! Close the replay over arbitrary serialized sequences. A selection may be a
fresh open (thus overwriting that alias) or a compatible idle refresh. We use
one writer name per successful request and do not model failed publication. -/
namespace Coder.System.Authority.PeerReplay
open PeerSessions

@[coder_invariant, coder_level 3] def Consistent (s : Book) (rs : List Request) : Prop :=
  s.lock.core.held = none ∧ s.lock.evidence = none ∧ s.lock.core.epoch = rs.length ∧
  s.chats = pool Cases.ctx.owner.root.record Cases.start.env.route.route.identity rs ∧
  s.opens = (rs.filter (fun r => r.opening.isSome)).length ∧
  s.stamps = List.range' 1 rs.length ∧ s.prompts = s.stamps ∧ s.answers = s.stamps ∧
  s.bill.calls = rs.length

variable {s : Book} {rs : List Request}

@[coder_level 3] theorem initial : Consistent start [] :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

@[coder_level 3] theorem acquired (ok : Consistent s rs) (r : Request) :
    (takeLock s r).evidence = some (key s r,Cases.ctx.owner.descriptor) ∧
    (takeLock s r).core.held = some ⟨key s r,s.lock.core.disk⟩ ∧
    (record s r).lock = ⟨{s.lock.core with epoch := (key s r).epoch},none⟩ := by
  simp [record,takeLock,LockIdentity.next,context,
    LockIdentity.apply,LockIdentity.finish,Lease.apply,ok.1,key,Lease.next]

@[coder_level 3] theorem preserve (ok : Consistent s rs) (r : Request) :
    Consistent (record s r) (rs ++ [r]) := by
  have released := (acquired ok r).2.2
  obtain ⟨idle,_,epoch,chat,opens,stamps,users,answers,calls⟩ := ok
  have ord : (key s r).epoch = 1 + rs.length := by simp [key,epoch,Nat.add_comm]
  unfold Consistent
  rw [released]
  refine ⟨idle,rfl,by simp [key,epoch],?_,?_,?_,?_,?_,?_⟩
  · simp [record,context,chat,pool]
  · cases h : r.opening <;> simp [record,opens,h]
  · simp [record,stamps,ord]; exact List.range'_append_1 (s := 1) (m := rs.length) (n := 1)
  · simp [record,users,stamps,ord,Nat.add_comm]
  · simp [record,users,answers,stamps,ord,Nat.add_comm]
  · simp [record,Accounting.record,calls]

@[coder_level 3] theorem history (rs : List Request) : Consistent (rs.foldl record start) rs := by
  suffices go : ∀ s pre, Consistent s pre → Consistent (rs.foldl record s) (pre ++ rs) by
    exact go start [] initial
  induction rs with
  | nil => intro s pre ok; simpa
  | cons r rs ih =>
    intro s pre ok
    simpa using ih (record s r) (pre ++ [r]) (preserve ok r)

-- Although the terminal can still use a pre-existing consent, it cannot
-- reuse any earlier lease. A fresh open can only inherit the current store.
@[coder_level 3] theorem offer (ok : Consistent s rs) (r : Request)
    (tools : ((policy (context s r) (view s r)).any Prod.snd) = true) :
    (∃ e ∈ rs ++ [r], Allowed e) ∧
    (∀ old : Lease.Key, old.epoch ≤ rs.length →
      (takeLock s r).evidence ≠ some (old,Cases.ctx.owner.descriptor)) ∧
    (r.opening = none → s.chats.live r.alias = some true) ∧
    (r.opening = some .inheritGrant → s.chats.saved Cases.ctx.owner.root.record =
      some Cases.start.env.route.route.identity) ∧
    visible {context s r with projectPayload := true} (view s r) = false := by
  have live : (update Cases.ctx.owner.root.record Cases.start.env.route.route.identity s.chats r).live
      r.alias = some true := by
    simp [policy,held,visible,view,context,(acquired ok r).1] at tools
    cases h : (update Cases.ctx.owner.root.record Cases.start.env.route.route.identity s.chats r).live r.alias <;>
      simp_all
  refine ⟨PeerSessions.origin Cases.ctx.owner.root.record Cases.start.env.route.route.identity _ r.alias (.inl ?_),?_,?_,?_,rfl⟩
  · rw [← (preserve ok r).2.2.2.1]; exact live
  · intro old past eq
    rw [(acquired ok r).1] at eq
    have same := (Prod.mk.inj (Option.some.inj eq)).1
    have epoch := ok.2.2.1
    simp [← same,key,epoch] at past
    omega
  · intro idle; simpa [update,idle] using live
  · intro inherited; simpa [update,inherited,BashGrants.enabled] using live

end Coder.System.Authority.PeerReplay
