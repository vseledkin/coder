import Coder.System.RestorePrefix

/-! A matching, completed tool pair is waiting when a new, well-formed
external edit appears. The provider saw the old prefix, not the new file.
No concurrent edits during recovery. Lists stand for exact images here;
we assume the comparison separates these two files. Debit, journal, and
receipt cleanup may each be followed by another interrupted open. -/
namespace Coder.System.EditDebit
open Recovery

@[coder_level 1] structure Store where
  ledger : Disk
  recorded : List Nat
  backup : List Nat
  raw : List Nat
  edits : Nat

@[coder_level 1] inductive Point | debit | log | clear

variable (j : Job)

-- The first writer stopped before accounting. Only progress, never an
-- uncommitted goal update, is used when replay itself does the posting.
@[coder_level 2] def bill (d : Disk) (atCut : Point) : Disk :=
  let a := commit j (repair d) false
  match atCut with
  | .debit => a
  | .log => {a with billing := Billing.append a.billing}
  | .clear => repair a

@[coder_level 2] def retry (preserve : Bool) (s : Store) (p : Point) : Store :=
  {s with ledger := bill j s.ledger p, recorded := if preserve then s.recorded else s.raw}

@[coder_level 1] structure Opened where
  ledger : Disk
  items : List Nat
  good : List Nat
  rollback : Option (List Nat)
  edits : Nat

@[coder_level 2] def finish (s : Store) (pair : List Nat) : Opened :=
  let current := s.raw ++ pair
  let saved := s.backup ++ pair
  let changed := s.recorded != s.raw
  ⟨reopen j s.ledger, current, if changed then saved else current,
   if changed then some saved else none, s.edits + changed.toNat⟩

@[coder_level 2] def reject (t : Opened) (notice : Nat) : Option Opened :=
  t.rollback.map fun r => {t with items := r ++ [notice],good := r ++ [notice],rollback := none}

-- Exactly the states encountered before merging, including an interruption
-- after a repeated receipt repair. A log cut still has the receipt.
@[coder_level 2] def Before (d : Disk) : Prop :=
  d = interrupt j .recorded ∨ ∃ p, d = bill j (interrupt j .recorded) p

@[coder_level 2] theorem closed (d : Disk) (h : Before j d) (p : Point) :
    Before j (bill j d p) := by
  right
  rcases h with rfl | ⟨q,rfl⟩
  · exact ⟨p,rfl⟩
  · exact ⟨.clear,by cases q <;> cases p <;> simp [bill,interrupt,repair,commit,Billing.clear,Billing.append,Billing.debitCall]⟩

@[coder_level 3] theorem converge (d : Disk) (h : Before j d) :
    reopen j d = settled j .recorded := by
  rcases h with rfl | ⟨p,rfl⟩
  · exact normalize _ _
  · rw [← normalize]
    cases p <;> simp [bill,interrupt,repair,commit,Billing.clear,Billing.append,Billing.debitCall,reopen]

@[coder_level 3] theorem frame (s : Store) (h : Before j s.ledger) (cuts : List Point) :
    let t := cuts.foldl (retry j true) s
    Before j t.ledger ∧ t.recorded = s.recorded ∧ t.raw = s.raw ∧
      t.backup = s.backup ∧ t.edits = s.edits := by
  induction cuts generalizing s with
  | nil => exact ⟨h,rfl,rfl,rfl,rfl⟩
  | cons a xs ih => exact ih (retry j true s a) (closed j _ h a)

@[coder_level 3] theorem restore (s : Store) (h : Before j s.ledger)
    (late : s.recorded ≠ s.raw) (auth : DeferredGoal.Pending j)
    (pair : List Nat) (cuts : List Point) (notice : Nat) :
    let t := finish j (cuts.foldl (retry j true) s) pair
    t = finish j s pair ∧ t.items = s.raw ++ pair ∧ t.good = s.backup ++ pair ∧
    t.edits = s.edits + 1 ∧ Durable j t.ledger ∧ Session.Balanced t.ledger.session ∧
    reopen j t.ledger = t.ledger ∧
    reject t notice = some ⟨t.ledger,s.backup ++ pair ++ [notice],
      s.backup ++ pair ++ [notice],none,s.edits + 1⟩ := by
  obtain ⟨hd,hr,hx,hb,he⟩ := frame j s h cuts
  have dh := durable j .recorded auth.reach auth.owed
  have bh := balanced j .recorded auth.reach auth.owed
  rw [normalize] at dh bh
  simp only [finish,converge j _ hd,converge j _ h,hr,hx,hb,he]
  simp [late,dh,bh,idempotent,reject]

-- Publishing the edit's identity together with the debit permits equal
-- bills and equal visible transcripts but no provider rejection recovery.
@[coder_level 3] theorem premature (s : Store) (h : Before j s.ledger)
    (late : s.recorded ≠ s.raw) (pair : List Nat) (notice : Nat) :
    let wrong := finish j (retry j false s .debit) pair
    let right := finish j s pair
    wrong.ledger = right.ledger ∧ wrong.items = right.items ∧
    wrong.edits + 1 = right.edits ∧ reject wrong notice = none ∧
    right.rollback = some (s.backup ++ pair) := by
  have ne : (s.recorded != s.raw) = true := by simp [late]
  simp [finish,retry,ne,reject,converge j _ (closed j _ h .debit),converge j _ h]

end Coder.System.EditDebit
