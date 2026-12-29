import Coder.System.PeerLifetime
import Coder.System.PeerPrefix
import Coder.System.PeerSessions

/-! Native peer provenance in one accepted lifetime prefix. The durable witness
ends at inheritance. The process-local witness ends immediately BEFORE the
refresh, which may itself exit. Alias equality alone is not continuity. -/
namespace Coder.System.Authority.PeerReplay.PeerSource
open PeerSessions PeerReplay.Lifetime

-- Strip only a suffix of non-boundaries, retaining the proposition at every
-- cut. Repeated equal events still have distinct locations in the list.
@[coder_level 0] theorem lastCut {α : Type} (xs : List α) (mark : α → Prop)
    (P : List α → Prop) (empty : ¬ P []) (last : P xs)
    (pass : ∀ pre e tail, xs = pre ++ e :: tail → ¬ mark e → P (pre ++ [e]) → P pre) :
    ∃ pre e gap, xs = pre ++ e :: gap ∧ mark e ∧ (∀ z ∈ gap, ¬ mark z) ∧
      ∀ l r, gap = l ++ r → P (pre ++ e :: l) := by
  suffices go : ∀ pre tail, xs = pre ++ tail → (∀ z ∈ tail, ¬ mark z) →
      (∀ l r, tail = l ++ r → P (pre ++ l)) →
      ∃ pre e gap, xs = pre ++ e :: gap ∧ mark e ∧ (∀ z ∈ gap, ¬ mark z) ∧
        ∀ l r, gap = l ++ r → P (pre ++ e :: l) by
    apply go xs [] (by simp) (by simp)
    intro l r h
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp h.symm
    simpa using last
  intro pre
  rw [← List.reverse_reverse pre]
  generalize pre.reverse = ys
  induction ys with
  | nil =>
    intro tail _ _ held
    exact (empty (held [] tail rfl)).elim
  | cons e ys ih =>
    rw [List.reverse_cons]
    intro tail split quiet held
    have full : xs = ys.reverse ++ e :: tail := by simpa using split
    by_cases hit : mark e
    · refine ⟨ys.reverse,e,tail,full,hit,quiet,?_⟩
      intro l r h
      simpa using held l r h
    · apply ih (e :: tail) full (by simpa using And.intro hit quiet)
      intro l r h
      cases l with
      | nil =>
        have yes : P (ys.reverse ++ [e]) := by simpa using held [] tail rfl
        simpa using pass ys.reverse e tail full hit yes
      | cons z l =>
        obtain ⟨rfl,eq⟩ := List.cons.inj h
        simpa using held l r eq

-- A rightmost cut is unique as an occurrence, not just by event value.
@[coder_level 0] theorem uniqueCut {α : Type} (mark : α → Prop)
    {a b : List α} {e f : α} {u v : List α} (eq : a ++ e :: u = b ++ f :: v)
    (left : mark e) (right : mark f) (later : ∀ x ∈ u, ¬ mark x)
    (other : ∀ x ∈ v, ¬ mark x) : a = b ∧ e = f ∧ u = v := by
  rcases List.append_eq_append_iff.mp eq with ⟨gap,h,k⟩ | ⟨gap,h,k⟩
  · cases gap with
    | nil => simp at h k; exact ⟨h.symm,k⟩
    | cons z rest =>
      have tail := (List.cons.inj k).2
      exact (later f (by rw [tail]; simp) right).elim
  · cases gap with
    | nil => simp at h k; exact ⟨h,k.1.symm,k.2.symm⟩
    | cons z rest =>
      have tail := (List.cons.inj k).2
      exact (other e (by rw [tail]; simp) left).elim

@[coder_level 2] def book (xs : List Input) : Book := (xs.map Input.request).foldl record start
@[coder_level 1] def alive (xs : List Input) : Live := xs.foldl after (fun _ => false)

@[coder_level 2] theorem snoc (xs : List Input) (e : Input) :
    book (xs ++ [e]) = record (book xs) e.request ∧
    alive (xs ++ [e]) = after (alive xs) e := by
  simp [book,alive]

-- Recover both tests from the same occurrence, not the raw accounting fold.
@[coder_level 3] theorem gate (s : Book) (live : Live) (es pre : List Input) (e : Input)
    (tail : List Input) (hit : Lifetime.take s live es = pre ++ e :: tail) :
    (pre.foldl after live) e.request.alias = e.request.opening.isNone ∧
      admissible ((pre.map Input.request).foldl record s) e.request = true := by
  induction es generalizing s live pre with
  | nil => simp [Lifetime.take] at hit
  | cons x es ih =>
    simp only [Lifetime.take] at hit
    split at hit
    · rename_i yes
      cases pre with
      | nil =>
        obtain ⟨rfl,_⟩ := List.cons.inj hit
        exact ⟨beq_iff_eq.mp (Bool.and_eq_true_iff.mp yes).1,(Bool.and_eq_true_iff.mp yes).2⟩
      | cons y pre =>
        obtain ⟨rfl,h⟩ := List.cons.inj hit
        exact ih _ _ pre h
    · simp at hit

-- Every successful allow is a write, even a rewrite of the same identity.
-- Inherit and compatible refresh do not write. Revocation is a boundary.
@[coder_level 1] def writes (e : Input) : Prop :=
  e.request.opening = some .allow ∨ e.request.opening = some .revoke

@[coder_level 2] def matchesStore (xs : List Input) : Prop :=
  (book xs).chats.saved Cases.ctx.owner.root.record = some Cases.start.env.route.route.identity

@[coder_invariant, coder_level 2] def Retained (xs : List Input) : Prop :=
  ∃ pre w gap, xs = pre ++ w :: gap ∧ w.request.opening = some .allow ∧
    (∀ z ∈ gap, ¬ writes z) ∧ ∀ l r, gap = l ++ r → matchesStore (pre ++ w :: l)

-- A fact about the store projection alone. Admissibility of the history is
-- supplied by the lifetime theorem below, not by inspecting the saved bit.
@[coder_level 2] theorem retained (xs : List Input) (yes : matchesStore xs) : Retained xs := by
  have pass : ∀ pre e tail, xs = pre ++ e :: tail → ¬ writes e →
      matchesStore (pre ++ [e]) → matchesStore pre := by
    intro pre e _ _ quiet ok
    unfold matchesStore at *
    rw [(snoc pre e).1] at ok
    unfold writes at quiet
    cases h : e.request.opening with
    | none => simpa [record,update,h] using ok
    | some c =>
      cases c with
      | allow => exact (quiet (.inl h)).elim
      | revoke => exact (quiet (.inr h)).elim
      | inheritGrant => simpa [record,update,h,BashGrants.write] using ok
  obtain ⟨pre,w,gap,split,hit,clear,all⟩ :=
    lastCut xs writes matchesStore (by simp [matchesStore,book,start,empty]) yes pass
  refine ⟨pre,w,gap,split,?_,clear,all⟩
  rcases hit with h | h
  · exact h
  · have impossible := all [] gap rfl
    unfold matchesStore at impossible
    rw [(snoc pre w).1] at impossible
    simp [record,context,update,h,BashGrants.write] at impossible

-- Immediately before the selection, the last matching write is needed only
-- for inheritance. Immediately after either kind of selection it matches.
@[coder_level 2] def GrantSource (pre : List Input) (e : Input) : Prop :=
  e.request.opening = some .allow ∨
    (e.request.opening = some .inheritGrant ∧ matchesStore pre ∧ Retained pre)

@[coder_level 1] def boundary (p : Nat) (e : Input) : Prop :=
  e.request.alias = p ∧ (e.request.opening ≠ none ∨ e.exitAfter = true)

@[coder_level 3] def Granted (p : Nat) (xs : List Input) : Prop :=
  alive xs p = true ∧ (book xs).chats.live p = some true

@[coder_invariant, coder_level 3] def Latest (p : Nat) (xs : List Input) : Prop :=
  ∃ pre sel gap, xs = pre ++ sel :: gap ∧ sel.request.alias = p ∧
    alive pre p = false ∧ sel.exitAfter = false ∧ GrantSource pre sel ∧
    matchesStore (pre ++ [sel]) ∧ (∀ z ∈ gap, ¬ boundary p z) ∧
    ∀ l r, gap = l ++ r → Granted p (pre ++ sel :: l)

@[coder_level 3] theorem selected (pre : List Input) (e : Input)
    (opened : e.request.opening ≠ none) (yes : Granted e.request.alias (pre ++ [e])) :
    GrantSource pre e ∧ matchesStore (pre ++ [e]) := by
  have localBit := yes.2
  unfold matchesStore
  rw [(snoc pre e).1] at localBit ⊢
  cases h : e.request.opening with
  | none => contradiction
  | some c =>
    cases c with
    | allow => exact ⟨.inl h,by simp [record,context,update,h,BashGrants.write]⟩
    | revoke => simp [record,update,h,BashGrants.enabled] at localBit
    | inheritGrant =>
      have saved : matchesStore pre := by
        simpa [matchesStore,record,context,update,h,BashGrants.enabled] using localBit
      exact ⟨.inr ⟨h,saved,retained pre saved⟩,by
        simpa [matchesStore,record,context,update,h,BashGrants.write] using saved⟩

-- Moving back across a different alias may change the store. Moving back
-- across this alias requires a refresh of an instance that was still open.
@[coder_level 3] theorem back (p : Nat) (pre : List Input) (e : Input)
    (gate : alive pre e.request.alias = e.request.opening.isNone)
    (quiet : ¬ boundary p e) (yes : Granted p (pre ++ [e])) : Granted p pre := by
  unfold Granted at *
  rw [(snoc pre e).1,(snoc pre e).2] at yes
  by_cases same : e.request.alias = p
  · have idle : e.request.opening = none := by
      apply Classical.byContradiction; intro h
      exact quiet ⟨same,.inl h⟩
    exact ⟨by simpa [same,idle] using gate,by simpa [record,update,idle] using yes.2⟩
  · exact ⟨by simpa [after,Ne.symm same] using yes.1,by
      simpa [record,other _ _ _ _ _ (Ne.symm same)] using yes.2⟩

-- The opening and, if inherited, its write come from this very prefix.
@[coder_level 3] theorem locate {es xs rest : List Input} {p : Nat}
    (hit : Lifetime.take start (fun _ => false) es = xs ++ rest)
    (yes : Granted p xs) : Latest p xs := by
  have check : ∀ pre e tail, xs = pre ++ e :: tail →
      alive pre e.request.alias = e.request.opening.isNone := by
    intro pre e tail split
    exact (gate start (fun _ => false) es pre e (tail ++ rest) (by rw [hit,split]; simp)).1
  have pass : ∀ pre e tail, xs = pre ++ e :: tail → ¬ boundary p e →
      Granted p (pre ++ [e]) → Granted p pre := by
    intro pre e tail split
    exact back p pre e (check pre e tail split)
  obtain ⟨pre,sel,gap,split,⟨same,mark⟩,quiet,held⟩ :=
    lastCut xs (boundary p) (Granted p) (by simp [Granted,alive]) yes pass
  have on : Granted p (pre ++ [sel]) := held [] gap rfl
  have stay : sel.exitAfter = false := by
    have live := on.1
    rw [(snoc pre sel).2] at live
    simpa [after,same] using live
  have opened := mark.resolve_right (by simp [stay])
  have old : alive pre p = false := by
    cases h : sel.request.opening with
    | none => exact (opened h).elim
    | some _ => simpa [same,h] using check pre sel gap split
  obtain ⟨source,saved⟩ := selected pre sel opened (same.symm ▸ on)
  exact ⟨pre,sel,gap,split,same,old,stay,source,saved,quiet,held⟩

-- The sampled policy for this refresh, not just the existence of a previous
-- allow somewhere. The exit bit belongs to the post-state of this request.
@[coder_level 3] theorem refresh {es pre tail : List Input} {e : Input}
    (hit : Lifetime.take start (fun _ => false) es = pre ++ e :: tail)
    (idle : e.request.opening = none)
    (tools : (policy (context (book pre) e.request) (view (book pre) e.request)).any Prod.snd = true) :
    admissible (book pre) e.request = true ∧ Granted e.request.alias pre ∧
    Latest e.request.alias pre ∧ alive (pre ++ [e]) e.request.alias = !e.exitAfter ∧
    (book (pre ++ [e])).chats.live e.request.alias = some true ∧
    (Granted e.request.alias (pre ++ [e]) ↔ e.exitAfter = false) := by
  obtain ⟨present,ok⟩ := gate _ _ _ _ _ _ hit
  have localBit := (offer (history (pre.map Input.request)) e.request tools).2.2.1 idle
  have yes : Granted e.request.alias pre := ⟨by simpa [alive,idle] using present,localBit⟩
  have state : alive (pre ++ [e]) e.request.alias = !e.exitAfter := by
    rw [(snoc pre e).2]; simp [after]
  have cached : (book (pre ++ [e])).chats.live e.request.alias = some true := by
    rw [(snoc pre e).1]; simpa [record,update,idle] using yes.2
  exact ⟨ok,yes,locate hit yes,state,cached,by simp [Granted,state,cached]⟩

-- Index the already admitted prefix, not the unguarded fold of all proposals.
@[coder_level 2] theorem rowAt (s : Book) (pre : List Request) (r : Request) (tail : List Request)
    (legal : Legal s (pre ++ r :: tail)) :
    (rows s (pre ++ r :: tail))[pre.length]? = some (row (pre.foldl record s) r) := by
  induction pre generalizing s with
  | nil => simp [rows,legal.1]
  | cons x pre ih =>
    simp only [List.cons_append,List.length_cons,List.foldl_cons,rows,legal.1,ite_true,
      List.getElem?_cons_succ]
    exact ih (record s x) legal.2

-- Column four of the model row for exactly this refresh occurrence.
@[coder_level 3] theorem rowSource {es pre tail : List Input} {e : Input}
    (hit : Lifetime.take start (fun _ => false) es = pre ++ e :: tail)
    (idle : e.request.opening = none)
    (shown : ((rows start ((Lifetime.take start (fun _ => false) es).map Input.request))[pre.length]?.bind
      (fun r => r[3]?)) = some 1) : Latest e.request.alias pre := by
  have admitted := (Lifetime.agrees start (fun _ => false) es).1
  have legal := (accepted_rows start ((Lifetime.take start (fun _ => false) es).map Input.request)).1
  rw [admitted,hit,List.map_append,List.map_cons] at legal
  have idx := rowAt start _ _ _ legal
  rw [List.length_map] at idx
  rw [hit,List.map_append,List.map_cons,idx] at shown
  have bit : ((policy (context (book pre) e.request) (view (book pre) e.request)).any Prod.snd).toNat = 1 :=
    Option.some.inj shown
  exact (refresh hit idle (by simpa using bit)).2.2.1

-- The scheduled A refresh closes A. B erased the store AFTER A inherited;
-- the inherited bit has a source, not a matching durable value at refresh.
@[coder_level 4] theorem revoked :
    let pre := Lifetime.schedule.take 3
    let e : Input := ⟨⟨2,none⟩,true⟩
    Latest 2 pre ∧ Granted 2 pre ∧ (book pre).chats.saved Cases.ctx.owner.root.record = none ∧
    ¬ Retained pre ∧
    alive (pre ++ [e]) 2 = false ∧ (book (pre ++ [e])).chats.live 2 = some true ∧
    (Coder.peerGrant[3]?.bind (fun r => r[3]?)) = some 1 := by
  intro pre e
  have hit : Lifetime.take start (fun _ => false) Lifetime.schedule =
      pre ++ e :: Lifetime.schedule.drop 4 := rfl
  refine ⟨rowSource hit rfl rfl,⟨rfl,rfl⟩,rfl,?_,rfl,rfl,rfl⟩
  rintro ⟨earlier,w,gap,split,_,_,all⟩
  have held : matchesStore pre := by rw [split]; exact all gap [] (by simp)
  change (none : Option Nat) = some Cases.start.env.route.route.identity at held
  cases held

-- A length check is sufficient only because the guarded evaluator returns
-- the original inputs in order and truncates at the first rejection.
@[coder_level 2] theorem complete (s : Book) (live : Live) (xs : List Input)
    (same : (Lifetime.take s live xs).length = xs.length) : Lifetime.take s live xs = xs := by
  induction xs generalizing s live with
  | nil => rfl
  | cons e tail ih =>
    simp only [Lifetime.take] at same ⊢
    split at same
    · rename_i guard
      simp only [guard,ite_true]
      exact congrArg (List.cons e) (ih _ _ (Nat.succ.inj same))
    · cases same

-- Identical writes and openings on the same alias at different occurrences.
-- Neither a prior incarnation nor an equal earlier write can supply the cut.
@[coder_level 4] theorem reuse :
    let write : Input := ⟨⟨7,some .allow⟩,true⟩
    let enter : Input := ⟨⟨7,some .inheritGrant⟩,false⟩
    let leave : Input := ⟨⟨7,none⟩,true⟩
    let erase : Input := ⟨⟨8,some .revoke⟩,true⟩
    let mirror : Input := ⟨⟨8,some .inheritGrant⟩,true⟩
    let prior := [write,enter,leave]
    let before := prior ++ [write,mirror]
    let pre := before ++ [enter,erase]
    let full := pre ++ [leave]
    Lifetime.take start (fun _ => false) full = full ∧ Latest 7 pre ∧
    (∀ l e r, pre = l ++ e :: r → boundary 7 e → (∀ z ∈ r, ¬ boundary 7 z) →
      l = before ∧ e = enter ∧ r = [erase]) ∧
    (∀ l e r, before = l ++ e :: r → writes e → (∀ z ∈ r, ¬ writes z) →
      l = prior ∧ e = write ∧ r = [mirror]) ∧
    Lifetime.take start (fun _ => false) (prior ++ [leave]) = prior ∧
    Lifetime.take start (fun _ => false) [write,enter,enter] = [write,enter] ∧
    Lifetime.take start (fun _ => false) [write,erase,enter,leave] = [write,erase,enter,leave] ∧
    (row (book [write,erase,enter]) leave.request)[3]? = some 0 := by
  intro write enter leave erase mirror prior before pre full
  have hit : Lifetime.take start (fun _ => false) full = pre ++ leave :: [] :=
    complete _ _ full (by decide +kernel)
  refine ⟨hit,(refresh hit rfl (by decide +kernel)).2.2.1,?_,?_,rfl,rfl,rfl,rfl⟩
  · intro l e r split mark quiet
    exact uniqueCut (boundary 7) (a := l) (b := before) (e := e) (f := enter) (u := r) (v := [erase])
      split.symm mark ⟨rfl,.inl (by decide)⟩ quiet (by simp [boundary,erase])
  · intro l e r split mark quiet
    exact uniqueCut writes (a := l) (b := prior) (e := e) (f := write) (u := r) (v := [mirror])
      split.symm mark (.inl rfl) quiet (by simp [writes,mirror])

end Coder.System.Authority.PeerReplay.PeerSource
