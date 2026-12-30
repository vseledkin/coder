import Coder.System.LaunchWindow
import Coder.System.Session
import Coder.Billing
import Coder.Pricing

/-! Successful publication, one already reserved measured reply. Neither a
missing exit nor an unstarted command makes the reply free. An adapter
failure at Perform leaves the actual image for the next open. No active
goal is required. Stamp freshness and unchanged generation are inputs. -/
namespace Coder.System.LaunchWindow
open SigilHosts (Mode)
open SigilTerminalGuard (Identity)

@[coder_level 1] structure Reservation where
  stamp : Nat
  receipt : Session.Receipt
  calls : List Sample

@[coder_level 1] structure Disk where
  tail : List Entry := []
  audit : List Mark := []
  ledger : Accounting.Ledger := {}
  bill : Billing.Pending := {}
  pending : Option Reservation := none
  repairs : Nat := 0

@[coder_level 1] def hold (r : Reservation) (base : Accounting.Ledger) : Disk :=
  {pending := some r, ledger := base}

-- Only the ledger is session-wide; bill covers the one fresh stamp.
@[coder_level 3] def merge (d : Disk) : Disk :=
  match d.pending with
  | none => d
  | some r =>
    let p := Billing.clear (Billing.debitCall d.bill r.stamp r.receipt.charge
      (r.receipt.counts.map (·.input)))
    {d with
      ledger := Accounting.record d.ledger r.receipt.call
      pending := none
      bill := {p with merged := p.merged + 1}}

@[coder_level 3] def finish (m : Mode) (on : Bool) (held perform : Identity)
    (r : Reservation) (base : Accounting.Ledger) : Disk :=
  let entries := run m on held perform r.calls
  let d := {hold r base with tail := entries, audit := entries.flatMap audit ++ [.turn]}
  if check m on held perform then merge d else d

@[coder_level 3] def reopen (d : Disk) : Disk :=
  if d.pending.isSome then merge {d with repairs := d.repairs + 1} else d

@[coder_level 2] theorem passive (d : Disk) :
    (reopen d).tail = d.tail ∧ (reopen d).audit = d.audit ∧
    (reopen d).pending = none ∧ reopen (reopen d) = reopen d := by
  cases h : d.pending <;> simp [reopen,h,merge]

@[coder_invariant, coder_level 3] def Balanced (base : Accounting.Ledger) (r : Reservation) (d : Disk) : Prop :=
  d.bill.entries + d.pending.toList.length = 1 ∧ d.bill.entries = d.bill.meter.calls ∧
  d.bill.merged = d.bill.entries ∧ d.ledger.calls = base.calls + d.bill.entries ∧
  (d.pending = some r ∧ d.tail = [] ∧ d.bill.last = none ∧ d.ledger = base ∨
   d.pending = none ∧ d.bill.last = some r.stamp ∧ d.ledger = Accounting.record base r.receipt.call)

variable (m : Mode) (on : Bool) (h k : Identity) (r : Reservation) (b : Accounting.Ledger)

@[coder_level 3] theorem debt :
    let d := finish m on h k r b
    Balanced b r d ∧ (d.pending = some r ↔ check m on h k = false) ∧
    (d.bill.entries = 1 ↔ check m on h k = true) ∧
    (d.pending.isSome → d.audit = [.turn]) := by
  intro d
  cases ok : check m on h k
  · exact by simp [d,finish,ok,hold,run,Balanced]
  · simp [d,finish,ok,hold,merge,Balanced,Billing.clear,Billing.append,Billing.debitCall,
      Compaction.account,Accounting.record]

@[coder_level 3] theorem paid :
    let d := finish m on h k r b
    let t := reopen d
    Balanced b r t ∧ t.ledger = Accounting.record b r.receipt.call ∧
    t.bill.entries = 1 ∧ t.bill.last = some r.stamp ∧ t.bill.receipt = false ∧
    t.bill.meter.known = r.receipt.charge.isSome ∧ t.repairs = d.pending.isSome.toNat ∧
    t.audit = d.audit ∧ t.tail = d.tail ∧ reopen t = t := by
  intro d t
  obtain ⟨tailEq,auditEq,_,closed⟩ := passive d
  refine ⟨?_,?_,?_,?_,?_,?_,?_,auditEq,tailEq,closed⟩ <;>
    cases ok : check m on h k <;>
    simp [t,d,reopen,finish,ok,hold,merge,Balanced,Billing.clear,Billing.append,Billing.debitCall,
      Compaction.account,Accounting.record]

-- Discharge an effect claim from the reopened audit. Recovery itself has
-- no launch rule; the source is an authorized position in the live batch.
@[coder_level 3] theorem source (id : Nat)
    (ran : Mark.effect id ∈ (reopen (finish m on h k r b)).audit) :
    ∃ ys zs a, (finish m on h k r b).tail = ys ++ ⟨id,.ran⟩ :: zs ∧
      (∀ y ∈ ys, y.outcome ≠ .killed) ∧ r.calls[ys.length]? = some a ∧
      a.command = id ∧ ¬a.escape ∧ on ∧
      (m = .graph → h = k ∧ h = a.before ∧ h = a.final) := by
  let d := finish m on h k r b
  have path : d.tail = run m on h k r.calls ∧ d.audit = d.tail.flatMap audit ++ [.turn] := by
    unfold d finish; split <;> exact ⟨rfl,rfl⟩
  rw [(passive d).2.1,path.2,effects] at ran
  obtain ⟨ys,zs,split⟩ := List.append_of_mem ran
  obtain ⟨yes,prior,a,which,cmd,no,matched⟩ := authorized m on h k r.calls ys zs id
    (path.1.symm.trans split)
  exact ⟨ys,zs,a,split,prior,which,cmd,no,yes,matched⟩

end Coder.System.LaunchWindow
