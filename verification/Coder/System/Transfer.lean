import Coder.System.Lease
import Coder.System.Reservation

/-! From one reachable reservation to arbitrary writer contention. Load only
from the captured pending image. Do not retain a writer's stale private copy. -/
namespace Coder.System.Transfer
open Session GoalResume

variable (c : Config)

@[coder_level 0] def saved (d : Recovery.Disk) (prior : List Nat) (model : Nat) : Saved :=
  ⟨d.session,0,prior ++ [model]⟩

@[coder_level 3] theorem transfer {s b p} (reach : Reachable (Reservation.system c) (.held s b p))
    (k : Recovery.Cut) (prior : List Nat) (model : Nat) (matched : prior.length = s.bill.calls)
    (xs : List Lease.Action) :
    let d := Image.load c (Recovery.interrupt (b.job c s) k) p
    let first := saved d prior model
    let t := (xs.foldl (Lease.next c) {disk := first}).disk
    Consistent c t ∧ prior ++ [model] <+: t.models ∧
    (posted c s b.receipt).goal.used ≤ t.state.goal.used ∧
    (posted c s b.receipt).bill.cost + (posted c s b.receipt).bill.extra ≤
      t.state.bill.cost + t.state.bill.extra ∧
    (b.receipt.charge = none → t.state.bill.priced = false) := by
  intro d first t
  have valid : Reservation.Valid c (.held s b p) := (Reservation.safe c).reachable reach
  have active : Slice.Active c s := valid.1.1
  have permit : Permit c s b.post := valid.1.2 b rfl
  have disk : d = Recovery.settled (b.job c s) k := (Reservation.recovery c reach k).2.1
  have eq : first = recovered (b.job c s) k prior model := by
    unfold first saved recovered; rw [disk,Recovery.normalize]
  have start : Consistent c first := eq.symm ▸ handoff (b.job c s) k prior model active.1 permit.1 matched
  have lease : Lease.Valid c {disk := first} := ⟨start,by simp⟩
  have order := (Lease.serial c lease xs).1
  let events := Lease.commits c {disk := first} xs
  have path := history c first events start
  obtain ⟨bill,units,_⟩ := Reservation.same_debit c reach k
  change d.session.bill = _ at bill
  change d.session.goal.used = _ at units
  unfold t; rw [order]
  refine ⟨path.1,path.2.1,units ▸ path.2.2.1,?_,?_⟩
  · rw [← bill]; exact path.2.2.2
  · intro unpriced
    apply unpriced_history
    change d.session.bill.priced = false
    simp [bill,posted,Accounting.record,Receipt.call,unpriced]

-- Once the protected total already reaches a cap, no later transfer can
-- restore room under that cap. The quote and charge are alternatives.
@[coder_level 3] theorem capped {s b p} (reach : Reachable (Reservation.system c) (.held s b p))
    (k : Recovery.Cut) (prior : List Nat) (model : Nat) (matched : prior.length = s.bill.calls)
    (xs : List Lease.Action) (attempt : Restart) (limit : Nat) (cap : attempt.cap = some limit)
    (barrier : b.receipt.charge = none ∨ limit ≤ s.bill.cost + s.bill.extra +
      max (b.receipt.charge.getD 0) (b.receipt.quote.getD 0)) :
    let d := Image.load c (Recovery.interrupt (b.job c s) k) p
    let first := saved d prior model
    let t := (xs.foldl (Lease.next c) {disk := first}).disk
    let cfg := {c with run := attempt.run,cap := attempt.cap}
    ticket cfg (reset cfg t) = none ∧ nativeTicket cfg (reset cfg t) = none ∧
    restart c t attempt = t := by
  intro d first t cfg
  obtain ⟨_,_,_,floor,unknown⟩ := transfer c reach k prior model matched xs
  have deny : Spending.policy cfg.cap (spent t.state) ≠ .allow := by
    intro allowed
    obtain ⟨total,price,below⟩ := (Spending.allowed_iff _ _).mp allowed limit cap
    change spent t.state = some total at price
    rcases barrier with missing | reached
    · have absent : t.state.bill.priced = false := unknown missing
      simp [spent,Accounting.publish,absent] at price
    · have bound : limit ≤ t.state.bill.cost + t.state.bill.extra :=
        Nat.le_trans (Nat.le_trans reached (protected_floor c s b.receipt)) floor
      simp only [spent,Accounting.publish] at price
      split at price <;> simp_all only [Option.some.injEq,reduceCtorEq]
      omega
  have stop : Spending.policy cfg.cap (spent (reset cfg t)) ≠ .allow := by
    rw [(retained cfg t).2.2.2.2.1]; exact deny
  exact ⟨blocked cfg _ (.inr (.inr (.inr (.inr (.inr stop))))),
    by simp [nativeTicket,SigilGoal.allowed,gate,stop],denied cfg _ _ _ _ deny⟩

@[coder_level 1] theorem post_cost (cfg : Config) (state : State) (l : Sigil.Ledger)
    (r : Receipt) (n : Nat) (amount : r.charge = some n) (zero : state.bill.cost = 0) :
    (posted cfg (dispatched state l) r).bill.cost = Accounting.rounded n := by
  simp [posted,dispatched,Accounting.record,Receipt.call,amount,zero]

-- An actual uncapped posting survives contention; it cannot retroactively
-- price the original interrupted visit. Test the two controllers separately.
@[coder_level 4] theorem witnesses (graph : Bool) :
    let j := Recovery.fixture
    let cfg := j.config
    let b := Reservation.sample
    let p := Image.capture j
    let d := Image.load cfg (Recovery.interrupt j .recorded) p
    let start := saved d [] 0
    let pay := Restart.mk graph 1 44 none (billed .pause 2)
    let probe := Restart.mk graph 2 45 (some 1000000000) (billed .complete 1)
    let xs := [Lease.Action.acquire 1 true,.acquire 2 true,.commit ⟨1,1⟩ pay,.acquire 2 true]
    let t := (xs.foldl (Lease.next cfg) {disk := start}).disk
    Reachable (Reservation.system cfg) (.held j.source b p) ∧
      calls t = 2 ∧ t.state.goal.used = 54 ∧ t.models = [0,1] ∧
      t.state.bill.cost = 20000000 ∧ spent t.state = none ∧ restart cfg t probe = t := by
  intro j cfg b p d start pay probe xs t
  have reach : Reachable (Reservation.system cfg) (.held j.source b p) := Reservation.witnesses.2.1
  have stop := capped cfg reach .recorded [] 0 rfl xs probe 1000000000 rfl (.inl rfl)
  have payment : t = restart cfg start pay := by
    simp [t,xs,Lease.next,Lease.apply]
  have disk : d = Recovery.settled j .recorded := Image.sufficient j .recorded
  have values : calls t = 2 ∧ t.state.goal.used = 54 ∧ t.models = [0,1] ∧
      t.state.bill.cost = 20000000 ∧ spent t.state = none := by
    let route := {cfg with run := pay.run, cap := pay.cap}
    let u := reset route start
    have grant : ticket route u = some ⟨route.limit - 1,[fresh route u]⟩ := by
      unfold u start
      rw [disk]
      rfl
    have cost : u.bill.cost = 0 := by unfold u start; rw [disk]; rfl
    rw [payment,restart,submit_eq]
    rw [grant]
    refine ⟨rfl,rfl,rfl,?_,rfl⟩
    exact (post_cost route u ⟨route.limit - 1,[fresh route u]⟩ pay.reply 20000000 rfl cost).trans
      (by decide)
  exact ⟨reach,values.1,values.2.1,values.2.2.1,values.2.2.2.1,values.2.2.2.2,stop.2.2⟩

end Coder.System.Transfer
