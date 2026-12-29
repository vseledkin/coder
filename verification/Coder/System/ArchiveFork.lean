import Coder.System.PendingRekey
import Coder.System.Fork

/-! One inherited priced stamp. Project only this stamp, not unrelated
archive history. The original timestamp is supplied once: it is not a
field of Image.Pending. No subsequent successful reply in either root. -/
namespace Coder.System.ArchiveFork
open Recovery (Job Cut interrupt)
open Billing (Receipt Report)

-- Read the scoped, one-stamp meter; an unknown amount is not a free row.
@[coder_level 1] def row (time : Nat) (b : Billing.Pending) : Option Receipt := do
  let id ← b.last
  let amount ← b.meter.spent
  return ⟨id,time,amount⟩

@[coder_level 1] def journal (time : Nat) (b : Billing.Pending) : List Receipt :=
  match row time b with
  | none => []
  | some r => List.replicate b.entries r

-- A committed but uncleared receipt may coexist with its journal row.
@[coder_level 1] def visible (time : Nat) (b : Billing.Pending) : List Receipt :=
  journal time b ++ if b.receipt then (row time b).toList else []

@[coder_level 2] def inherited (j : Job) (k : Cut) (g : Nat) :=
  (PendingRekey.fork (interrupt j k) (Image.capture j) g).2

-- Model the copied journal and the actual recovery extension. The prefix
-- equation below checks that dropping the copied rows really is a split.
@[coder_level 1] def marked (old complete : List Receipt) : List (Option Receipt) :=
  old.map some ++ none :: (complete.drop old.length).map some

@[coder_level 2] def branchRows (j : Job) (k : Cut) (g time : Nat) :=
  let old := journal time (interrupt j k).billing
  let done := inherited j k g
  (marked old (journal time done.billing)).foldl Fork.collect []

@[coder_level 1] def count (since : Nat) (base : Report) (xs : List Receipt) :=
  xs.foldl (Billing.add since) base

-- Any copied prefix disappears before reporting. Even when both archives
-- repair the stamp, the second encounter adds no calls, cost or identity.
@[coder_level 2] theorem barrier (old : List Receipt) (r : Receipt) (since : Nat) (base : Report) :
    let xs := (marked old (old ++ [r])).foldl Fork.collect []
    xs = [r] ∧ count since base (r :: xs) = Billing.add since base r ∧
    count since base (xs ++ [r]) = Billing.add since base r := by
  intro xs
  have one : xs = [r] := by simp only [xs,marked,List.drop_left,Fork.barrier]
  have twice : Billing.add since (Billing.add since base r) r = Billing.add since base r :=
    Billing.fork_once base since r []
  rw [one]; exact ⟨rfl,twice,twice⟩

variable {j : Job} {amount : Nat}

-- The three early cuts have no durable journal entry. In particular
-- debited and logged share an outstanding receipt, not an archive prefix.
@[coder_level 0] def missing : Cut → Bool
  | .reserved | .recorded | .debited => true
  | .logged | .cleared | .merged => false

@[coder_level 3] theorem source (priced : j.receipt.charge = some amount) (k : Cut) (time : Nat) :
    let b := (interrupt j k).billing
    let r : Receipt := ⟨j.stamp,time,amount⟩
    journal time b = (if missing k then [] else [r]) ∧
    visible time b = match k with
      | .reserved | .recorded => []
      | .logged => [r,r]
      | _ => [r] := by
  cases k <;> simp [journal,visible,row,missing,interrupt,Recovery.commit,Recovery.reply,
    Recovery.repair,Recovery.merge,Billing.debitCall,Billing.append,Billing.clear,
    Compaction.account,Compaction.Meter.spent,priced]

@[coder_level 3] theorem recovered (priced : j.receipt.charge = some amount) (k : Cut) (g time : Nat) :
    let h := inherited j k g
    let r : Receipt := ⟨j.stamp,time,amount⟩
    journal time h.billing = [r] ∧ visible time h.billing = [r] ∧
    h.bill = Accounting.record j.source.bill j.receipt.call ∧ h.bill.calls = j.source.bill.calls + 1 := by
  intro h r
  obtain ⟨_,bill,num,last,clear,entries,_,meter,_⟩ := PendingRekey.accounting j k g
  have one : journal time h.billing = [r] := by
    unfold h inherited
    simp [journal,row,last,entries,meter,Compaction.account,Compaction.Meter.spent,priced,r]
  have off : h.billing.receipt = false := clear
  exact ⟨one,by simp [visible,one,off],bill,num⟩

-- The complete normalized journal is NOT the suffix after fork_origin.
-- It splits into the copied original rows followed by just the repair.
@[coder_level 3] theorem partition (priced : j.receipt.charge = some amount) (k : Cut) (g time : Nat) :
    let old := journal time (interrupt j k).billing
    let fresh := branchRows j k g time
    let done := journal time (inherited j k g).billing
    old ++ fresh = done ∧ done = [⟨j.stamp,time,amount⟩] ∧
    fresh = if missing k then [⟨j.stamp,time,amount⟩] else [] := by
  intro old fresh done
  have before := (source priced k time).1
  have after := (recovered priced k g time).1
  simp only [old,fresh,done,branchRows,marked,Fork.barrier,before,after]
  cases missing k <;> simp

-- Existing seen identities and time filters apply to *one* original row.
-- The parent may be scanned either as its bare journal or with a committed
-- receipt still present. Do not add a copied prefix to the seen set.
@[coder_level 3] theorem archives (priced : j.receipt.charge = some amount) (k : Cut)
    (g time since : Nat) (base : Report) :
    let child := branchRows j k g time
    let parent := visible time (interrupt j k).billing
    let bare := journal time (interrupt j k).billing
    let one := Billing.add since base ⟨j.stamp,time,amount⟩
    count since base child = (if missing k then one else base) ∧
    count since base (bare ++ child) = one ∧
    count since base (parent ++ child) = one ∧ count since base (child ++ parent) = one := by
  intro child parent bare one
  have parts := partition priced k g time
  have together : bare ++ child = [⟨j.stamp,time,amount⟩] := parts.1.trans parts.2.1
  have tail : child = _ := parts.2.2
  have before : parent = _ := (source priced k time).2
  have twice (r : Receipt) : count since base [r,r] = Billing.add since base r :=
    Billing.fork_once base since r []
  rw [together,tail,before]
  cases k <;> simp only [missing,Bool.false_eq_true,ite_false,ite_true,List.nil_append,List.append_nil,
    List.cons_append,twice] <;> exact ⟨rfl,rfl,rfl,rfl⟩

-- Independent later recovery of the parent is a comparison, not part of
-- the fork. It can produce two visible rows with a single inherited id.
@[coder_level 3] theorem reopened (priced : j.receipt.charge = some amount) (k : Cut)
    (g time since : Nat) (base : Report) :
    let parent := Image.load j.config (interrupt j k) (Image.capture j)
    let child := inherited j k g
    let rows := visible time parent.billing
    let localRows := branchRows j k g time
    let r : Receipt := ⟨j.stamp,time,amount⟩
    parent.session.bill = child.bill ∧ rows = [r] ∧
    rows ++ localRows = (if missing k then [r,r] else [r]) ∧
    count since base (rows ++ localRows) = Billing.add since base r := by
  intro parent child rows localRows r
  have eq : parent = Recovery.settled j k := Image.sufficient j k
  have same : child = PendingRekey.atGeneration (PendingRekey.project parent)
      (g + (k != .merged).toNat) := by
    unfold child inherited; rw [PendingRekey.normalize,eq]
  have old : rows = [r] := by
    have h : visible time child.billing = [r] := (recovered priced k g time).2.1
    rw [same] at h; exact h
  have fresh : localRows = if missing k then [r] else [] := (partition priced k g time).2.2
  refine ⟨by rw [same]; rfl,old,?_⟩
  rw [old,fresh]
  cases missing k with
  | false => exact ⟨rfl,rfl⟩
  | true => exact ⟨rfl,Billing.fork_once base since r []⟩

-- In-range, not previously counted: full report including the seen key.
@[coder_level 3] theorem inRange (priced : j.receipt.charge = some amount) (k : Cut)
    (g time since : Nat) (ok : since ≤ time) :
    let xs := branchRows j k g time
    let ys := visible time (interrupt j k).billing
    let one : Report := ⟨[j.stamp],1,amount⟩
    count since {} xs = (if missing k then one else {}) ∧
    count since {} (ys ++ xs) = one := by
  obtain ⟨child,_,both,_⟩ := archives priced k g time since {}
  have eq : Billing.add since {} ⟨j.stamp,time,amount⟩ = ⟨[j.stamp],1,amount⟩ := by
    simp [Billing.add,Nat.not_lt.mpr ok]
  rw [eq] at child both
  exact ⟨child,both⟩

@[coder_level 3] theorem excluded (priced : j.receipt.charge = some amount) (k : Cut)
    (g time since : Nat) (base : Report) (skip : time < since ∨ j.stamp ∈ base.seen) :
    let xs := branchRows j k g time
    let ys := visible time (interrupt j k).billing
    count since base xs = base ∧ count since base (ys ++ xs) = base := by
  obtain ⟨child,_,both,_⟩ := archives priced k g time since base
  have eq : Billing.add since base ⟨j.stamp,time,amount⟩ = base := ite_eq_left skip
  rw [eq] at child both
  exact ⟨by simpa using child,both⟩

-- Locate which recovery phase writes the post-marker row. A committed
-- but unlogged receipt is cleared during staging. Earlier cuts instead
-- debit during finish. Neither is a new successful provider call.
@[coder_level 3] theorem repairPhases (priced : j.receipt.charge = some amount) (k : Cut) (g time : Nat) :
    let raw := interrupt j k
    let copy := PendingRekey.stage (PendingRekey.project raw) (Image.capture j) g
    let before := journal time raw.billing
    let repaired := journal time copy.1.billing
    let complete := journal time (PendingRekey.finish copy.1 copy.2).billing
    let r : Receipt := ⟨j.stamp,time,amount⟩
    let clear := if k = .debited then [r] else []
    let settle := if k = .reserved ∨ k = .recorded then [r] else []
    repaired = before ++ clear ∧ complete = repaired ++ settle ∧
    branchRows j k g time = clear ++ settle := by
  intro raw copy before repaired complete r clear settle
  have original : before = if missing k then [] else [r] := (source priced k time).1
  have done : complete = [r] := (recovered priced k g time).1
  have branch := (partition priced k g time).2.2
  have mid : repaired = if Recovery.committed k then [r] else [] := by
    have fixed : copy.1.billing = Billing.clear raw.billing :=
      (PendingRekey.staged (PendingRekey.project raw) (Image.capture j) g).2.2.1
    unfold repaired
    rw [fixed]
    cases k <;> simp [raw,r,journal,row,interrupt,Recovery.commit,Recovery.committed,Recovery.reply,
      Recovery.repair,Recovery.merge,Billing.debitCall,Billing.append,Billing.clear,
      Compaction.account,Compaction.Meter.spent,priced]
  rw [original,done,mid,branch]
  cases k <;> simp [missing,Recovery.committed,clear,settle,r]

-- A comparison family from the normalized parent book, not a live parent
-- write. Any later command history with no accepted replies preserves it.
@[coder_level 3] theorem lifetime (priced : j.receipt.charge = some amount)
    (p : Fork.Pair) (s : AccountedGoal.Joint) (ok : AccountedGoal.Valid p.parent.id s)
    (book : s.meter.bill = Accounting.record j.source.bill j.receipt.call)
    (xs : List Fork.Input) (quiet : ∀ b, Fork.posted (Fork.split p s) b xs = [])
    (k : Cut) (g time since : Nat) :
    let f := Fork.split p s
    let t := xs.foldl Fork.next f
    let h := inherited j k g
    let rows := branchRows j k g time
    (f .child).localState.goal = none ∧ (f .child).localState.pending = false ∧
    (∀ b, (t b).meter.bill = h.bill) ∧ h.bill = s.meter.bill ∧
    count since {} rows = (if missing k then Billing.add since {} ⟨j.stamp,time,amount⟩ else {}) := by
  intro f t h rows
  have equal : h.bill = s.meter.bill := (recovered priced k g time).2.2.1.trans book.symm
  have histories := (Fork.receipts p ok xs).2
  refine ⟨rfl,rfl,?_,equal,(archives priced k g time since {}).1⟩
  intro b
  rw [equal]
  simpa only [quiet b,List.map_nil,List.foldl_nil] using histories b

-- Synthetic canonical historical book for one reply and no prior bill.
-- Retire usage rather than transferring a live controller to the child.
@[coder_level 2] def book (owner : Nat) (r : Session.Receipt) : AccountedGoal.Joint :=
  let paid := Lifetime.step {} 0 (.goal r)
  ⟨{owner},Lifetime.step paid (Lifetime.current 0 (.goal r)) .retire⟩

@[coder_level 3] theorem sound (owner : Nat) (r : Session.Receipt) :
    AccountedGoal.Valid owner (book owner r) ∧
      (book owner r).meter.bill = Accounting.record {} r.call := by
  have paid := Lifetime.preserve _ _ (.goal r) Lifetime.initial
  have retired := Lifetime.preserve _ _ .retire paid
  exact ⟨⟨Lifecycle.initial _,retired⟩,rfl⟩

-- Negative control: equal *entire* child images and equal scoped calls
-- need not give the same child-only archive. The marker is indispensable.
@[coder_level 3] theorem indistinguishable (priced : j.receipt.charge = some amount) (g time : Nat) :
    let a := inherited j .debited g
    let b := inherited j .logged g
    let xs := branchRows j .debited g time
    let ys := branchRows j .logged g time
    let r : Receipt := ⟨j.stamp,time,amount⟩
    a = b ∧ a.bill = b.bill ∧ xs = [r] ∧ ys = [] ∧
    ((journal time b.billing).map some).foldl Fork.collect [] = [r] := by
  intro a b xs ys r
  have same : a = b := by
    unfold a b inherited; rw [PendingRekey.normalize,PendingRekey.normalize]; rfl
  have raw : journal time b.billing = [r] := (recovered priced .logged g time).1
  refine ⟨same,congrArg PendingRekey.History.bill same,(partition priced .debited g time).2.2,
    (partition priced .logged g time).2.2,?_⟩
  rw [raw]; rfl

-- An incorrect child-local replacement id causes double counting despite
-- equal time and amount. The untouched parent has a committed receipt;
-- the child has its repaired row after the marker.
@[coder_level 3] theorem relabel (priced : j.receipt.charge = some amount) (g time id : Nat)
    (different : id ≠ j.stamp) :
    let parent := visible time (interrupt j .debited).billing
    let child := branchRows j .debited g time
    let bad := child.map fun r => {r with id}
    parent = child ∧ count 0 {} (parent ++ child) = ⟨[j.stamp],1,amount⟩ ∧
    count 0 {} (parent ++ bad) = ⟨[id,j.stamp],2,amount + amount⟩ := by
  intro parent child bad
  let r : Receipt := ⟨j.stamp,time,amount⟩
  have before : parent = [r] := (source priced .debited time).2
  have after : child = [r] := (partition priced .debited g time).2.2
  refine ⟨before.trans after.symm,(inRange priced .debited g time 0 (Nat.zero_le _)).2,?_⟩
  unfold bad
  rw [before,after]
  simp [count,r,Billing.add,different]

namespace Controls

-- A billed variant of the existing reachable reservation, with no change
-- to its admission or visit. The amount is supplied, not priced here.
@[coder_level 0] def job : Job :=
  {Recovery.fixture with receipt := {Recovery.fixture.receipt with charge := some 2000,quote := some 2000}}

@[coder_level 0] def pair : Fork.Pair :=
  ⟨⟨17,1⟩,⟨18,1⟩,rfl,by decide,21,22,by decide⟩

@[coder_level 4] theorem witness (k : Cut) :
    let h := inherited job k 9
    let f := Fork.split pair (book pair.parent.id job.receipt)
    let xs := branchRows job k 9 5
    let ys := visible 5 (interrupt job k).billing
    let one : Report := ⟨[job.stamp],1,2000⟩
    Reachable (Session.machine job.config) job.source ∧ job.source.pending = true ∧
    job.config.owner = pair.parent.id ∧ Fork.Sound pair f ∧
    (∀ b, (f b).meter.bill = h.bill) ∧ h.bill.calls = 1 ∧ h.bill.cost = 2000 ∧
    (f .child).localState.goal = none ∧
    count 0 {} xs = (if missing k then one else {}) ∧ count 0 {} (ys ++ xs) = one ∧
    count 6 {} (ys ++ xs) = {} := by
  intro h f xs ys one
  have price : job.receipt.charge = some 2000 := rfl
  obtain ⟨valid,bill⟩ := sound pair.parent.id job.receipt
  have linked : (book pair.parent.id job.receipt).meter.bill =
      Accounting.record job.source.bill job.receipt.call := bill
  obtain ⟨none,_,same,hist,_⟩ := lifetime price pair _ valid linked [] (fun _ => rfl) k 9 5 0
  obtain ⟨branch,both⟩ := inRange price k 9 5 0 (Nat.zero_le _)
  have record : h.bill = Accounting.record {} job.receipt.call := hist.trans bill
  refine ⟨Recovery.witnesses.1,Recovery.witnesses.2.1,rfl,Fork.installed pair valid,same,
    by rw [record]; rfl,?_,none,branch,both,(excluded price k 9 5 6 {} (.inl (by decide))).2⟩
  rw [record]
  simp [Accounting.record,Session.Receipt.call,job,Accounting.rounded]

@[coder_level 4] theorem challenge :
    let a := branchRows job .debited 9 5
    let b := branchRows job .logged 9 5
    let parent := visible 5 (interrupt job .debited).billing
    let wrong := a.map fun r => {r with id := 72}
    inherited job .debited 9 = inherited job .logged 9 ∧
    (count 0 {} a).calls = 1 ∧ (count 0 {} b).calls = 0 ∧
    (count 0 {} (parent ++ a)).cost = 2000 ∧ (count 0 {} (parent ++ wrong)).cost = 4000 := by
  intro a b parent wrong
  have price : job.receipt.charge = some 2000 := rfl
  obtain ⟨same,_,left,right,_⟩ := indistinguishable price 9 5
  obtain ⟨_,good,bad⟩ := relabel price 9 5 72 (by decide)
  exact ⟨same,by unfold a; rw [left]; rfl,by unfold b; rw [right]; rfl,
    congrArg Billing.Report.cost good,congrArg Billing.Report.cost bad⟩

end Controls
end Coder.System.ArchiveFork
