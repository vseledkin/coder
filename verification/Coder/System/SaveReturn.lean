import Coder.System.SaveExample

/-! Synchronous return from finish_turn, held across one contending open.
The actual result is not a packet. Its logical projection deliberately maps
all persist errors to uncertainty, even when this test can inspect more.
A completed transcript replacement with an outstanding checkpoint is not
visible in the old metadata until checkpoint replay. -/
namespace Coder.System.SaveReturn
open Recovery Bridge.Example SavePort.Example

@[coder_level 0] inductive Stop | ok | metadata | checkpoint | backup deriving DecidableEq

@[coder_level 1] def installed : Stop → Cut
  | .metadata => .recorded
  | .checkpoint | .backup => .logged
  | .ok => .merged

@[coder_level 1] def recovered : Stop → Cut
  | .backup => .merged
  | x => installed x

@[coder_level 1] def result (b : Reservation.Binding) : Stop → Bridge.Ack
  | .ok => .saved b
  | _ => .uncertain

@[coder_level 2] theorem normalize_return (j : Job) (x : Stop) :
    let raw := interrupt j (installed x)
    let readback := if x == .backup then merge j (repair raw) else raw
    readback = interrupt j (recovered x) ∧
    reopen j readback = settled j (recovered x) ∧
    reopen j (reopen j readback) = reopen j readback := by
  intro raw readback
  have eq : readback = interrupt j (recovered x) := by cases x <;> rfl
  rw [eq,normalize,idempotent]
  exact ⟨rfl,rfl,rfl⟩

@[coder_level 0] def code : Stop → Nat
  | .ok => 0 | .metadata => 1 | .checkpoint => 2 | .backup => 3

@[coder_level 3] def row (x : Stop) : List Nat :=
  let p := exampleProfile false
  let dst : Fence.Address := ⟨3,7⟩
  let l : Sigil.Ledger := ⟨63,[visit p]⟩
  let r := GoalResume.billed .complete 3
  let k := job p dst l r 0
  let q := queued p dst l r 0 (result k.binding x)
  let j := k.binding.job p.cfg (Bridge.flight p l false)
  let owner := q.host.desk.lock
  let peer := LockIdentity.apply p.fd p.cfg owner (.reclaim 8 .missing)
  let busy := peer.1 == .lease .busy
  let unchanged := peer.2.core.held.map Lease.Writer.key == owner.core.held.map Lease.Writer.key
  let disk := interrupt j (installed x)
  let tx := x == .backup
  let readback := if tx then merge j (repair disk) else disk
  let live := interrupt j (if x == .metadata then .debited else .merged)
  let once := reopen j readback
  let twice := reopen j once
  let gen := fun (s : Disk) => s.transcript.generation - j.base.generation
  let stable := gen twice == gen once && twice.session.bill.calls == once.session.bill.calls &&
    twice.billing.entries == once.billing.entries && twice.session.goal.used == once.session.goal.used
  let error := match q.channel.queue with | some (_,.saved _) => false | _ => true
  [code x,(!error).toNat,code x,busy.toNat,unchanged.toNat,gen live,live.session.goal.used,
    live.billing.receipt.toNat,(x != .ok).toNat,(disk.pending && error).toNat,tx.toNat,
    1 + 2 * gen readback,gen disk,disk.session.bill.calls,disk.billing.receipt.toNat,
    disk.billing.entries,gen once,once.session.bill.calls,once.billing.entries,once.repairs,
    (once.session.goal.status == .complete).toNat,once.session.goal.used,twice.billing.entries,stable.toNat]

@[coder_level 4] theorem returned (x : Stop) :
    let p := exampleProfile false
    let dst : Fence.Address := ⟨3,7⟩
    let l : Sigil.Ledger := ⟨63,[visit p]⟩
    let r := GoalResume.billed .complete 3
    let k := job p dst l r 0
    let a := result k.binding x
    let q := queued p dst l r 0 a
    Reachable (SavePort.system p dst) q ∧
    (∀ d, Refresh.Trace p.fd p.cfg (Bridge.seed p) q.host.desk [WriterStop.busy 8] d ↔ d = q.host.desk) ∧
    (∃ t, (SavePort.system p dst).step q (.operation (.consume k a)) t) ∧
    (x ≠ .ok → ∀ t, ¬ (SavePort.system p dst).step q (.operation (.consume k .failed)) t) := by
  intro p dst l r k a q
  have init := (start p dst (l := l) (r := r) rfl rfl).reachable (.start ⟨rfl,rfl⟩)
  have ok : SavePort.fits k a := by cases x <;> first | rfl | trivial
  have reach := (answer p dst l r 0 a ok).reachable init
  have ev := SavePort.evidence p dst reach (k := k) (r := a) rfl
  have owns := (SavePort.active p dst ((SavePort.safe p dst).reachable reach).1 ev.2.1).1
  refine ⟨reach,WriterStop.contend p owns [8],(SavePort.enabled p dst reach k a).mpr rfl,?_⟩
  intro err
  apply (SavePort.substitute p dst reach (k := k) (r := a) rfl k .failed _).2.1
  cases x <;> simp [a,result] at err ⊢
end Coder.System.SaveReturn

open Coder.System.SaveReturn in
@[coder_level 3] def Coder.saveReturn := [Stop.ok,.metadata,.checkpoint,.backup].map row
