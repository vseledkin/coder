import Coder.System.Issue

/-! Only an explicit refusal can return to the launchable state. A timeout
is not evidence of refusal. A matching answer can be charged after a policy
change; this creates no new right to use the provider or execute tools. -/
namespace Coder.System.Ownership

@[coder_level 1] inductive Outcome where
  | declined
  | unknown
  | paid (r : Answer)

@[coder_level 2] def update (s : State) (p : Open) (x : Exchange) : Outcome → Option Open
  | .declined => some {p with refused := p.refused ++ [x], channel := .ready}
  | .unknown => some {p with channel := .uncertain x}
  | .paid r => if r.source = x ∧ r.stamp ∉ s.journal.map Answer.stamp then
      some {p with channel := .due r} else none

@[coder_level 2] def observe (s : State) (x : Exchange) (a : Outcome) : Option State := do
  let p ← s.outstanding
  match p.channel with
  | .waiting y =>
    if y = x then
      let q ← update s p x a
      some {s with outstanding := some q}
    else none
  | _ => none

variable {s t : State} {x : Exchange} {p q : Open} {a : Outcome}

@[coder_level 2] theorem observed (h : observe s x a = some t) :
    ∃ p q, s.outstanding = some p ∧ p.channel = .waiting x ∧ update s p x a = some q ∧
      t = {s with outstanding := some q} := by
  cases e : s.outstanding with
  | none => simp [observe,e] at h
  | some p =>
    cases c : p.channel <;> simp [observe,e,c] at h
    obtain ⟨rfl,h⟩ := h
    rename_i y
    cases u : update s p y a <;> simp [u] at h
    subst t; exact ⟨p,_,rfl,c,u,rfl⟩

@[coder_level 2] theorem retained (l : Linked s p) (w : p.channel = .waiting x)
    (h : update s p x a = some q) : Linked {s with outstanding := some q} q := by
  obtain ⟨b,busy,len,seq,requests,cur⟩ := l
  rw [w] at cur
  have now : Current p x := cur
  cases a with
  | declined =>
    simp only [update,Option.some.injEq] at h; subst q
    refine ⟨b,busy,len,?_,?_,trivial⟩
    · simp [seq,now.2,List.range_succ]
    · intro y hy; simp only [List.mem_append,List.mem_singleton] at hy
      rcases hy with prior | rfl
      · exact requests _ prior
      · exact now.1
  | unknown =>
    simp only [update,Option.some.injEq] at h; subst q
    exact ⟨b,busy,len,seq,requests,now⟩
  | paid r =>
    simp [update] at h
    obtain ⟨⟨rfl,fresh⟩,rfl⟩ := h
    exact ⟨b,busy,len,seq,requests,now,by simpa using fresh⟩

@[coder_level 3] theorem recorded (ok : Coherent s) (h : observe s x a = some t) :
    Coherent t ∧ t.goal = s.goal ∧ t.journal = s.journal ∧
    ∀ y u, launch t y = some u → a = .declined ∧ y.request = x.request ∧ y.ordinal = x.ordinal + 1 := by
  obtain ⟨p,q,e,w,upd,rfl⟩ := observed h
  have l := linked ok e
  refine ⟨⟨ok.1,ok.2.1,ok.2.2.1,retained l w upd⟩,rfl,rfl,?_⟩
  intro y u hy
  obtain ⟨p',eq,ready,_,n,_⟩ := launched hy
  cases eq
  have cur := l.2.2.2.2.2
  rw [w] at cur
  have now : Current p x := cur
  cases a <;> simp [update] at upd
  · subst q; exact ⟨rfl,n.1.trans now.1.symm,by simp [n.2,now.2]⟩
  · subst q; cases ready
  · obtain ⟨_,rfl⟩ := upd; cases ready

@[coder_level 2] def entry (r : Answer) : AccountedGoal.Proposal :=
  ⟨none,.reply ⟨r.source.request.turn,r.payload⟩⟩

-- No externally supplied charge at settlement: consume the retained answer.
@[coder_level 3] def post (s : State) : Option State := do
  let p ← s.outstanding
  match p.channel with
  | .due r => some {s with goal := AccountedGoal.advance s.goal (entry r),
                           journal := s.journal ++ [r], outstanding := none}
  | _ => none

@[coder_level 3] theorem posted (ok : Coherent s) (h : post s = some t) :
    Coherent t ∧ t.outstanding = none ∧ post t = none ∧
    ∃ p r, s.outstanding = some p ∧ p.channel = .due r ∧
      r.source.request = p.question ∧ r.stamp ∉ s.journal.map Answer.stamp ∧
      t.journal = s.journal ++ [r] ∧
      t.goal.meter.bill = Accounting.record s.goal.meter.bill r.payload.call ∧
      Lifecycle.used t.goal.localState = Lifecycle.used s.goal.localState + r.payload.amount.getD 0 := by
  cases e : s.outstanding with
  | none => simp [post,e] at h
  | some p =>
    cases c : p.channel <;> simp [post,e,c] at h
    rename_i r
    subst t
    obtain ⟨b,busy,_,_,_,cur⟩ := linked ok e
    rw [c] at cur
    have pair : Current p r.source ∧ r.stamp ∉ s.journal.map Answer.stamp := cur
    have turn : r.source.request.turn = Lifecycle.key s.goal.localState := by rw [pair.1.1,b.2.2.1]
    have hit : AccountedGoal.impact s.goal.localState
        (AccountedGoal.authorize s.goal.meter (entry r)) = .goal r.payload := by
      simp [AccountedGoal.impact,AccountedGoal.authorize,entry,busy,turn]
    have bill : (AccountedGoal.advance s.goal (entry r)).meter.bill =
        Accounting.record s.goal.meter.bill r.payload.call := by rw [AccountedGoal.advance]; simp only [hit]; rfl
    refine ⟨⟨AccountedGoal.preserve ok.1 _,?_,?_,?_⟩,rfl,rfl,p,r,rfl,c,pair.1.1,pair.2,rfl,bill,?_⟩
    · simp only [bill,ok.2.1,bills,List.foldl_append,List.foldl_cons,List.foldl_nil]
    · simpa [List.nodup_append,ok.2.2.1] using pair.2
    · simp [AccountedGoal.advance,AccountedGoal.authorize,entry,Lifecycle.next,Lifecycle.apply,
        Lifecycle.receive,busy,turn]
    · simp only [AccountedGoal.advance,AccountedGoal.local_use _ _ _ ok.1.1,hit,Lifetime.current]

@[coder_level 2] theorem channel_mismatch {y : Exchange} (e : s.outstanding = some p)
    (w : p.channel = .waiting x) (bad : y.channel ≠ x.channel) (outcome : Outcome) :
    observe s y outcome = none := by
  have different : x ≠ y := fun h => bad (congrArg Exchange.channel h.symm)
  simp [observe,e,w,different]

@[coder_level 3] theorem current_policy (ok : Coherent s) (e : s.outstanding = some p)
    (same : p.question.grant.epoch = s.selection.epoch) :
    authority s.selection = some p.question.grant := (linked ok e).1.2.2.2.2 same

end Coder.System.Ownership
