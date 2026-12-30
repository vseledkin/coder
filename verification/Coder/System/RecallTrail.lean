import Coder.System.RecallWindow

/-! Arbitrarily interleaved late callbacks, premature replies and repeated
preparations in one recall window. A second charge requires an admitted
send and the actual later receipt, not just a matching total. -/
namespace Coder.System.RecallWindow

@[coder_level 2] def Accepted (b : Book) (g : Gate) : Prop :=
  g.live ∧ 0 < g.turns ∧ (∀ n ∈ g.limit, g.size ≤ n) ∧
    ∀ n ∈ g.cap, b.ledger.priced ∧ b.ledger.cost + b.ledger.extra < n

@[coder_level 2] theorem authorized {b : Book} {g : Gate} (funds : allowed b g) (fit : fits g) :
    Accepted b g := by
  simp [allowed] at funds
  have spend := funds.2
  generalize h : Spending.policy _ _ = decision at spend
  have permit : decision = .allow := by cases decision <;> first | rfl | contradiction
  rw [permit,Spending.allowed_iff] at h
  refine ⟨funds.1.1,funds.1.2,?_,?_⟩
  · cases h : g.limit <;> simp [fits,h,Option.mem_def] at fit ⊢ <;> assumption
  · intro n cap
    have h := h n cap
    cases price : b.ledger.priced <;> simp [price,Accounting.publish,Option.mem_def] at h ⊢
    exact h

@[coder_level 2] def Flight (b : Book) (source : List Nat) (xs : List Action) : Prop :=
  ∃ left g right, xs = left ++ .prepare g :: right ∧ Accepted b g ∧
    ∀ s : State, s.book = b → s.source = source → s.phase = .pending →
      (step s (.prepare g)).wire = some source

@[coder_invariant, coder_level 2] def Trace (b : Book) (source : List Nat) (xs : List Action) (s : State) : Prop :=
  s.source = source ∧
  (s.wire = none ∨ s.wire = some source ∧ Flight b source xs) ∧
  (s.phase = .pending → s.book = b ∧ s.wire = none) ∧
  (s.phase = .waiting → s.book = b ∧ s.wire = some source) ∧
  (s.book = b ∨ ∃ left r ok right, xs = left ++ .report r ok :: right ∧ Flight b source left ∧
      s.book = post b r ∧ s.phase = (if ok then .decoded else .paidFailure))

variable {b : Book} {source : List Nat} {xs : List Action} {s : State}

@[coder_level 2] theorem Flight.later (h : Flight b source xs) (a : Action) :
    Flight b source (xs ++ [a]) := by
  obtain ⟨l,g,r,rfl,ok,wire⟩ := h
  exact ⟨l,g,r ++ [a],by simp,ok,wire⟩

@[coder_level 2] theorem Trace.later (h : Trace b source xs s) (a : Action) :
    Trace b source (xs ++ [a]) s := by
  refine ⟨h.1, h.2.1.imp_right (fun p => ⟨p.1,p.2.later a⟩),h.2.2.1,h.2.2.2.1,?_⟩
  rcases h.2.2.2.2 with eq | ⟨l,r,k,t,rfl,path,paid,closed⟩
  · exact .inl eq
  · exact .inr ⟨l,r,k,t ++ [a],by simp,path,paid,closed⟩

@[coder_level 3] theorem Trace.next (h : Trace b source xs s) (a : Action) :
    Trace b source (xs ++ [a]) (step s a) := by
  have ext := h.later a
  cases a with
  | prepare g =>
    by_cases ready : s.phase = .pending
    · obtain ⟨eq,fresh⟩ := h.2.2.1 ready
      simp only [step,ready,bne_self_eq_false,Bool.false_eq_true,↓reduceIte]
      split
      · exact ⟨h.1,.inl fresh,by simp,by simp,.inl eq⟩
      · rename_i budget
        split
        · exact ⟨h.1,.inl fresh,by simp,by simp,.inl eq⟩
        · rename_i size
          simp [eq] at budget size
          have path : Flight b source (xs ++ [.prepare g]) := by
            refine ⟨xs,g,[],rfl,authorized budget size,?_⟩
            intro t book src phase
            simp [step,book,src,phase,budget,size]
          exact ⟨h.1,.inr ⟨congrArg some h.1,path⟩,by simp,by simp [eq,h.1],.inl eq⟩
    · simpa [step,ready] using ext
  | bareOverflow =>
    by_cases w : s.phase = .waiting
    · simp only [step,w,beq_self_eq_true,↓reduceIte]
      exact ⟨h.1,ext.2.1,by simp,by simp,.inl (h.2.2.2.1 w).1⟩
    · simpa [step,w] using ext
  | report r ok =>
    by_cases w : s.phase = .waiting
    · obtain ⟨eq,wire⟩ := h.2.2.2.1 w
      have path := (h.2.1.resolve_left (by simp [wire])).2
      simp only [step,w,beq_self_eq_true,↓reduceIte]
      exact ⟨h.1,ext.2.1,by cases ok <;> simp,by cases ok <;> simp,
        .inr ⟨xs,r,ok,[],rfl,path,by simp [eq],rfl⟩⟩
    · simpa [step,w] using ext

@[coder_level 3] theorem history {id : Nat} {r : Session.Receipt} {used marker : Bool}
    {entries : List ContextPolicies.Entry} (hit : openWindow b source id r used marker entries = some s)
    (events : List Action) : Trace (post b r) (source ++ [id]) events (events.foldl step s) := by
  obtain ⟨_,_,_,rfl,_⟩ := recognized hit
  suffices ∀ (ys : List Action) (t : State), Trace (post b r) (source ++ [id]) ys t →
      Trace (post b r) (source ++ [id]) (ys ++ events) (events.foldl step t) by
    exact this [] _ ⟨rfl,.inl rfl,fun _ => ⟨rfl,rfl⟩,by simp,.inl rfl⟩
  induction events with
  | nil => simp
  | cons a es ih =>
    intro ys t trace
    simpa using ih (ys ++ [a]) (step t a) (trace.next a)

@[coder_level 3] theorem numbered {id : Nat} {r : Session.Receipt} {used marker : Bool}
    {entries : List ContextPolicies.Entry} (hit : openWindow b source id r used marker entries = some s)
    (events : List Action) :
    let after := (events.foldl step s).book
    let n := b.ledger.calls + 1
    after.journal = b.journal ++ [(n,r)] ∧ after.ledger = Accounting.record b.ledger r.call ∨
      ∃ left reply ok right, events = left ++ .report reply ok :: right ∧
        Flight (post b r) (source ++ [id]) left ∧ after.journal = b.journal ++ [(n,r),(n+1,reply)] ∧
        after.ledger = Accounting.record (Accounting.record b.ledger r.call) reply.call := by
  rcases (history hit events).2.2.2.2 with eq | ⟨left,reply,ok,right,cut,auth,eq,_⟩
  · exact .inl (by rw [eq]; exact ⟨rfl,rfl⟩)
  · exact .inr ⟨left,reply,ok,right,cut,auth,by rw [eq]; simp [post,Accounting.record],by rw [eq]; rfl⟩
end Coder.System.RecallWindow
