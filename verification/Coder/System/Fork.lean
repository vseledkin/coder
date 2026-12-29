import Coder.System.Stale
import Coder.Billing
import Coder.BashGrants

/-! Successful fork from a quiescent saved parent. The record allocator
provides a new local id and provider UUID, and no remembered consent for the
new key. The histories share a prefix, never the authority of that prefix.
No writable workspace effects or claim about a partially copied directory. -/
namespace Coder.System.Fork
open AccountedGoal Lifecycle

@[coder_level 1] structure Pair where
  parent : Stale.Identity
  child : Stale.Identity
  sameRoot : parent.cwd = child.cwd
  fresh : parent.id ≠ child.id
  oldProvider : Nat
  newProvider : Nat
  separate : oldProvider ≠ newProvider

-- A fresh child has no current goal. The history's goal debit moves to the
-- lifetime meter's retired partition, not out of the cost ledger.
@[coder_level 3] def branch (i : Nat) (s : Joint) : Joint :=
  {localState := {owner := i},meter := Lifetime.step s.meter (used s.localState) .retire}

@[coder_level 3] theorem inherits {i : Nat} {s : Joint} (ok : Valid i s) (j : Nat) :
    let t := branch j s
    Valid j t ∧ t.localState.goal = none ∧ t.localState.pending = false ∧
    t.meter.bill = s.meter.bill ∧ t.meter.retired = s.meter.retired + used s.localState ∧
    ∀ cap, allowed t.meter cap = allowed s.meter cap := by
  intro t
  have bal := Lifetime.preserve s.meter (used s.localState) .retire ok.2
  exact ⟨⟨Lifecycle.initial j,bal⟩,rfl,rfl,rfl,rfl,fun _ => rfl⟩

@[coder_level 3] theorem independent (p : Pair) (g : BashGrants.Grants)
    (noneYet : g p.child.id = none) (identity : Nat) (eligible : Bool) :
    BashGrants.enabled g ⟨p.child.id,identity,eligible,.inheritGrant⟩ = false ∧
    ∀ choices : List BashGrants.Selection, (∀ c ∈ choices, c.key = p.child.id) →
      choices.foldl BashGrants.write g p.parent.id = g p.parent.id := by
  refine ⟨by simp [BashGrants.enabled,noneYet],?_⟩
  intro choices h
  apply BashGrants.isolation
  intro c hc
  rw [h c hc];exact Ne.symm p.fresh

@[coder_level 0] inductive Side | parent | child deriving DecidableEq

@[coder_level 0] def owner (p : Pair) : Side → Nat
  | .parent => p.parent.id | .child => p.child.id

@[coder_level 1] abbrev Family := Side → Joint
@[coder_level 0] abbrev Input := Side × Proposal

@[coder_level 1] def split (p : Pair) (s : Joint) : Family
  | .parent => s | .child => branch p.child.id s

@[coder_level 1] def next (f : Family) (a : Input) : Family := fun b =>
  if a.1 = b then advance (f b) a.2 else f b

@[coder_level 1] def localize (b : Side) (xs : List Input) :=
  xs.filterMap fun a => if a.1 = b then some a.2 else none

@[coder_level 2] theorem isolate (f : Family) (b : Side) (xs : List Input) :
    xs.foldl next f b = (localize b xs).foldl advance (f b) := by
  induction xs generalizing f with
  | nil => rfl
  | cons a xs ih =>
    rw [List.foldl_cons,ih];by_cases eq : a.1 = b <;> simp [localize,next,eq]

@[coder_level 3, coder_invariant] def Sound (p : Pair) (f : Family) :=
  ∀ b, Valid (owner p b) (f b)

variable {p : Pair} {s : Joint}

@[coder_level 3] theorem installed (p : Pair) (ok : Valid p.parent.id s) : Sound p (split p s) := by
  intro b;cases b
  · exact ok
  · exact (inherits ok _).1

@[coder_level 3] theorem preserved {f : Family} (ok : Sound p f) (xs : List Input) :
    Sound p (xs.foldl next f) := by
  intro b;rw [isolate];exact (history (ok b) _).1

@[coder_level 3] theorem no_transfer {f : Family} (ok : Sound p f) (xs : List Input)
    (b : Side) (r : Reply Session.Receipt) (foreign : r.key.owner ≠ owner p b) (cap : Option Nat) :
    let t := xs.foldl next f
    let a : Proposal := ⟨cap,.reply r⟩
    result (t b) a = .stale ∧ next t (b,a) = t := by
  intro t a
  have dead : Retired (f b).localState r.key := Or.inl (by rw [(ok b).1.1];exact foreign)
  have kill := AccountedGoal.stale (ok b) r dead (localize b xs) cap
  rw [← isolate] at kill
  refine ⟨kill.1,?_⟩
  funext c; by_cases eq : b = c
  · subst c; simpa [next] using kill.2
  · simp [next,eq]

@[coder_level 3] theorem floor (p : Pair) (ok : Valid p.parent.id s) (xs : List Input)
    (b : Side) (a : Proposal) (n : Nat) (cap : a.cap = some n)
    (short : s.meter.bill.priced = false ∨ n ≤ s.meter.bill.cost + s.meter.bill.extra) :
    let t := xs.foldl next (split p s) b
    result t a ≠ .started ∧ result t a ≠ .sent := by
  rw [isolate];apply capped ((installed p ok) b) _ _ n cap
  cases b <;> exact short

@[coder_level 1] def posted (f : Family) (b : Side) (xs : List Input) :=
  replies AccountedGoal.decode (f b).localState (events (f b) (localize b xs))

@[coder_level 3] theorem receipts (p : Pair) (ok : Valid p.parent.id s) (xs : List Input) :
    let f := split p s
    let t := xs.foldl next f
    let rs := posted f .parent xs ++ posted f .child xs
    (rs.map Reply.key).Nodup ∧ ∀ b, (t b).meter.bill =
      ((posted f b xs).map fun r => r.payload.call).foldl Accounting.record s.meter.bill := by
  intro f t rs
  have valid : Sound p f := installed p ok
  have h (b : Side) := history (valid b) (localize b xs)
  constructor
  · rw [List.map_append,List.nodup_append]
    refine ⟨(h .parent).2.2.1,(h .child).2.2.1,?_⟩
    intro k hk l hn eq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hk
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hn
    apply p.fresh
    exact ((h .parent).2.2.2.1 r hr).symm.trans
      ((congrArg Key.owner eq).trans ((h .child).2.2.2.1 u hu))
  · intro b
    unfold t;rw [isolate]
    have bill : (f b).meter.bill = s.meter.bill := by cases b <;> rfl
    rw [← bill];exact (h b).2.2.2.2.1

-- One normalized journal event: a usage row or the fork_origin barrier.
-- This is deliberately local; a copied row must not enter the global seen set.
@[coder_level 1] def collect (buf : List Billing.Receipt) : Option Billing.Receipt → List Billing.Receipt
  | none => []
  | some r => buf ++ [r]

@[coder_level 1] theorem ordinary (buf rs : List Billing.Receipt) :
    (rs.map some).foldl collect buf = buf ++ rs := by
  induction rs generalizing buf with
  | nil => simp
  | cons r rs ih => simp [collect,ih]

@[coder_level 2] theorem barrier (old : List (Option Billing.Receipt)) (rs : List Billing.Receipt) :
    (old ++ none :: rs.map some).foldl collect [] = rs := by
  rw [List.foldl_append,List.foldl_cons,ordinary]; rfl

-- Full time range on normalized one-call rows, before any display rounding.
@[coder_level 2] theorem total (rs : List Billing.Receipt) (a : Billing.Report)
    (ok : ((rs.map Billing.Receipt.id) ++ a.seen).Nodup) :
    let t := rs.foldl (Billing.add 0) a
    t.calls = a.calls + rs.length ∧ t.cost = a.cost + (rs.map Billing.Receipt.amount).sum := by
  induction rs generalizing a with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons,List.cons_append,List.nodup_cons,List.mem_append,not_or] at ok
    let b : Billing.Report := ⟨r.id :: a.seen,a.calls + 1,a.cost + r.amount⟩
    have h : ((rs.map Billing.Receipt.id) ++ b.seen).Nodup := by
      obtain ⟨⟨fresh,old⟩,valid⟩ := ok
      obtain ⟨left,right,sep⟩ := List.nodup_append.mp valid
      refine List.nodup_append.mpr ⟨left,List.nodup_cons.mpr ⟨old,right⟩,?_⟩
      intro i hi j hj
      rcases List.mem_cons.mp hj with rfl | hj
      · exact fun e => fresh (e ▸ hi)
      · exact sep i hi j hj
    have one : Billing.add 0 a r = b := by simp [Billing.add,b,ok.1.2]
    simp only [List.foldl_cons,one,List.map_cons,List.length_cons,List.sum_cons]
    have done := ih b h
    dsimp only [b] at done ⊢
    omega

@[coder_level 1] def stamped (stamp : Key → Nat) (r : Reply Session.Receipt) : Billing.Receipt :=
  ⟨stamp r.key,0,r.payload.charge.getD 0⟩

@[coder_level 2] theorem calls (l : Accounting.Ledger) (rs : List Accounting.Call) :
    (rs.foldl Accounting.record l).calls = l.calls + rs.length := by
  induction rs generalizing l with
  | nil => rfl
  | cons r rs ih => rw [List.foldl_cons,ih];simp only [Accounting.record,List.length_cons];omega

-- The allocator assumption is about stamps, not visit uniqueness. That
-- second property comes from the two actual histories (including stale posts).
@[coder_level 3] theorem statistics (p : Pair) (ok : Valid p.parent.id s) (xs : List Input)
    (stamp : Key → Nat) (distinct : ∀ a b, stamp a = stamp b → a = b)
    (base : List Billing.Receipt) (count : base.length = s.meter.bill.calls)
    (unique : (base.map Billing.Receipt.id).Nodup)
    (fresh : ∀ k, stamp k ∉ base.map Billing.Receipt.id) :
    let f := split p s
    let t := xs.foldl next f
    let left := (posted f .parent xs).map (stamped stamp)
    let right := (posted f .child xs).map (stamped stamp)
    let child := (base.map some ++ none :: right.map some).foldl collect []
    let report := (base ++ left ++ child).foldl (Billing.add 0) {}
    report.calls + s.meter.bill.calls = (t .parent).meter.bill.calls + (t .child).meter.bill.calls ∧
    report.cost = ((base ++ left ++ right).map Billing.Receipt.amount).sum := by
  intro f t left right child report
  obtain ⟨keys,bill⟩ := receipts p ok xs
  have ids : ((left ++ right).map Billing.Receipt.id).Nodup := by
    unfold left right
    rw [← List.map_append,List.map_map]
    exact List.pairwise_map.mpr ((List.pairwise_map.mp keys).imp fun {a b} neq eq =>
      neq (distinct a.key b.key eq))
  have all : ((base ++ left ++ right).map Billing.Receipt.id).Nodup := by
    rw [List.append_assoc,List.map_append]
    refine List.nodup_append.mpr ⟨unique,ids,?_⟩
    intro i hi j hj eq
    unfold left right at hj
    rw [← List.map_append,List.map_map] at hj
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hj
    change i = stamp r.key at eq
    exact fresh r.key (eq ▸ hi)
  have cc (b : Side) : (t b).meter.bill.calls = s.meter.bill.calls + (posted f b xs).length := by
    unfold t;rw [bill b,calls,List.length_map]
  have h := total (base ++ left ++ right) {} (by simpa using all)
  have childEq : child = right := barrier _ _
  unfold report;rw [childEq,cc,cc]
  refine ⟨?_,by simpa using h.2⟩
  rw [h.1]; simp only [List.length_append,left,right,List.length_map,count];omega

end Coder.System.Fork
