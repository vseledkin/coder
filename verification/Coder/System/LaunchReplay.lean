import Coder.System.LaunchPayment

/-! Two logged Bash commands in a single turn with a local unpriced
Responses peer. Gate completion, successful writes, child cleanup and
stable selection between the supplied edits are profile assumptions. -/
namespace Coder.System.LaunchWindow.Replay
open SigilHosts (Mode)
open SigilTerminalGuard (Identity)

@[coder_level 0] inductive Cut | unchanged | checkpoint | hook | escape
  deriving DecidableEq

@[coder_level 0] def original : Identity := ⟨1,2,3,0⟩
@[coder_level 0] def alternate : Identity := {original with connection := 1}
@[coder_level 0] def checkpoint (c : Cut) := if c = .checkpoint then alternate else original
@[coder_level 0] def joined (c : Cut) := if c = .hook then alternate else checkpoint c

@[coder_level 2] def answer : Session.Receipt :=
  let input : Pricing.Counts := ⟨40,8,0,0⟩
  let price := Pricing.call (some input) 2 [] none
  ⟨some input,some 2,price.charge,.progress,none,true⟩

@[coder_level 2] def reserve (c : Cut) : Reservation :=
  ⟨7,answer,[⟨0,checkpoint c,joined c,c == .escape⟩,⟨1,joined c,joined c,false⟩]⟩

@[coder_level 2] def enabled (m : Mode) :=
  (SigilTerminalAgent.fresh m original.session (fun _ => none)).active &&
    match m with
    | .native => true
    | .graph => SigilTerminalGuard.admit {SigilTerminalGuard.valid with limit := 1}

@[coder_level 3] def primary (m : Mode) (c : Cut) :=
  finish m (enabled m) original (checkpoint c) (reserve c) {}

@[coder_level 0] def file : Option Outcome → Nat
  | some .ran => 2
  | some .late => 1
  | _ => 0

@[coder_level 0] def slot : Option Outcome → Nat
  | none => 0
  | some .ran => 1
  | some .early | some .late => 2
  | some .killed => 3

@[coder_level 0] def order : List Mark → Nat
  | [.pre,.returned,.effect 0,.post,.pre,.returned,.effect 1,.post,.turn] => 1
  | [.turn] => 2
  | [.pre,.returned,.turn] => 3
  | [.pre,.turn] => 4
  | _ => 0

@[coder_level 1] def status (d : Disk) : Nat :=
  if d.pending.isSome then 2 else if d.tail.any (·.outcome == .killed) then 3 else 1

@[coder_level 1] def marker (m : Mode) (d : Disk) : Nat :=
  match m with
  | .native => 0
  | .graph => if status d = 1 then 1 else 2

@[coder_level 3] def row (m : Mode) (c : Cut) : List Nat :=
  let r := reserve c
  let wire := if enabled m then [r] else []
  let h := hold r {}
  let d := primary m c
  let t := reopen d
  let seen := c != .checkpoint && d.audit.head? == some Mark.pre
  let first := d.tail[0]?.map Entry.outcome
  let second := d.tail[1]?.map Entry.outcome
  let exits := (d.tail.filter (·.outcome == .ran)).length
  let killed := d.tail.countP (·.outcome == .killed)
  let selection := fun (k : Identity) => k.connection + 1
  let stamp := fun (s : Disk) => (s.bill.last == some r.stamp).toNat
  [(match m with | .native => 0 | .graph => 1),c.ctorIdx,wire.length,(enabled m).toNat,
    selection original,selection (checkpoint c),if seen then selection (joined c) else 0,
    selection (joined c),1,h.pending.isSome.toNat,h.tail.length,h.bill.entries,
    seen.toNat,(seen && h.pending.isSome).toNat,seen.toNat,
    d.audit.count .pre,d.audit.count .returned,d.audit.count (.effect 0),d.audit.count (.effect 1),
    d.audit.count .post,d.audit.count .turn,order d.audit,file first,file second,slot first,slot second,
    d.tail.length,d.tail.length,exits,d.tail.length,exits,wire.length,d.ledger.calls,d.bill.entries,
    stamp d,d.pending.isSome.toNat,killed,status d,marker m d,t.repairs,t.bill.entries - d.bill.entries,
    t.bill.entries,stamp t,t.ledger.input,t.ledger.cached,(r.receipt.counts.map (·.written)).getD 0,
    t.ledger.output,r.receipt.cacheMeasured.toNat,t.ledger.complete.toNat,t.ledger.priced.toNat,
    t.pending.isSome.toNat,(t.tail == d.tail && t.audit == d.audit).toNat]

@[coder_level 4] theorem paired (m : Mode) (c : Cut) :
    let d := primary m c
    let t := reopen d
    (row m c).length = 52 ∧ order d.audit ≠ 0 ∧ t.ledger.complete ∧ ¬t.ledger.priced ∧
    t.ledger.calls = 1 ∧ t.ledger.cached = 8 ∧ t.bill.last = some (reserve c).stamp ∧
    t.pending = none ∧ t.audit = d.audit ∧ t.tail = d.tail := by
  cases m <;> cases c <;> exact ⟨rfl,by decide,rfl,by decide,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- Identical final usage is insufficient. Only a refusal at Perform
-- moves payment to recovery; an in-hook mismatch leaves a header.
@[coder_level 4] theorem contrast :
    let p := primary .graph .checkpoint
    let h := primary .graph .hook
    let e := primary .graph .escape
    p.bill.entries = 0 ∧ (reopen p).repairs = 1 ∧ p.tail = [] ∧ p.audit = [.turn] ∧
    h.bill.entries = 1 ∧ (reopen h).repairs = 0 ∧ h.tail = [⟨0,.late⟩,⟨1,.early⟩] ∧
    h.audit = [.pre,.returned,.turn] ∧ e.tail = [⟨0,.killed⟩] ∧ e.audit = [.pre,.turn] ∧
    (reopen p).ledger = h.ledger ∧ h.ledger = e.ledger ∧
    (primary .native .checkpoint).audit = (primary .graph .unchanged).audit ∧
    (primary .native .hook).tail = [⟨0,.ran⟩,⟨1,.ran⟩] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Coder.System.LaunchWindow.Replay
namespace Coder
open System.LaunchWindow.Replay
@[coder_level 3] def ttyLaunch := [Cut.unchanged,.checkpoint,.hook,.escape].flatMap fun c =>
  [row .native c,row .graph c]
end Coder
