import Coder.System.SaveDelivery
import Coder.System.Reconcile
import Coder.System.WriterStop

/-! Both outcomes of the same delayed save and an attempted substitution.
These are model schedules, not extra Rust observations. -/
namespace Coder.System.SavePort.Example
open Bridge.Example
open Bridge (Ack)
variable (p : Bridge.Profile) (dst : Fence.Address)

@[coder_level 1] def job (l : Sigil.Ledger) (r : Session.Receipt) (a : Nat) : Key :=
  ⟨dst,key,a,frozen p l r false⟩

@[coder_level 1] def writing (l : Sigil.Ledger) (r : Session.Receipt) (a : Nat) : State :=
  ⟨{waiting p l r false with window := .owed key (.writing a)},
   {slot := some (job p dst l r a,.issued),issued := a+1,retired := a}⟩

@[coder_level 1] def queued (l : Sigil.Ledger) (r : Session.Receipt) (a : Nat) (out : Ack) : State :=
  let s := writing p dst l r a
  let k := job p dst l r a
  {s with channel := {s.channel with slot := some (k,.answered out), queue := some (k,out)}}

@[coder_level 1] def setup (l : Sigil.Ledger) (r : Session.Receipt) : List Event :=
  [.localStep (.manage (.reclaim 7 (.path p.fd) (.lease (.acquired other)))),
   .localStep (.manage (.refresh other {} .current)),.localStep (.manage (.release other)),
   .localStep (.manage (.reclaim 7 (.path p.fd) (.lease (.acquired key)))),
   .localStep (.manage (.refresh key {} .current)),.localStep (.send key (visit p)),
   .localStep (.reserve key (frozen p l r false)),.localStep (.stale other),
   .operation (.issue (job p dst l r 0))]

@[coder_level 3] theorem start {l r} (grant : Session.ticket p.cfg (Session.initial p.cfg) = some l)
    (tool : Session.Receipt.update r = .complete) :
    Trace p dst ⟨Bridge.initial p,{}⟩ (setup p dst l r) (writing p dst l r 0) := by
  have old : Refresh.Step p.fd p.cfg (Refresh.initial (Bridge.seed p))
      (.reclaim 7 (.path p.fd) (.lease (.acquired other))) (first p) := .take 7 rfl
  have once : Refresh.Step p.fd p.cfg (first p) (.refresh other {} .current) (prior p) :=
    .refresh (k := other) {} rfl (fun _ => rfl)
  have give : Refresh.Step p.fd p.cfg (prior p) (.release other) (released p) :=
    .release ⟨other,Bridge.seed p⟩ rfl
  have take : Refresh.Step p.fd p.cfg (released p)
      (.reclaim 7 (.path p.fd) (.lease (.acquired key))) (acquired p) := .take 7 rfl
  have ready : Refresh.Step p.fd p.cfg (acquired p) (.refresh key {} .current) (checked p) :=
    .refresh (k := key) {} rfl (fun _ => rfl)
  have send : Session.step p.cfg (Session.initial p.cfg) (.send (visit p)) =
      some (Session.dispatched (Session.initial p.cfg) l) := by simp [Session.step,visit,grant]
  have offer : Selective.Offer p.cfg p.origin.supply (Bridge.flight p l false)
      Selective.singleton (frozen p l r false) := ⟨⟨rfl,tool⟩,⟨rfl,rfl⟩,rfl,rfl⟩
  have reject : (checked p).gate ≠ .ready other := by change Refresh.Gate.ready key ≠ .ready other; decide
  refine .cons (t := Coupled.State.mk _ ({} : Port.State Key Ack)) ⟨trivial,Bridge.Step.manage (by trivial) old,rfl⟩ ?_
  refine .cons (t := Coupled.State.mk _ ({} : Port.State Key Ack)) ⟨trivial,Bridge.Step.manage (by trivial) once,rfl⟩ ?_
  refine .cons (t := Coupled.State.mk _ ({} : Port.State Key Ack)) ⟨trivial,Bridge.Step.manage (by trivial) give,rfl⟩ ?_
  refine .cons (t := Coupled.State.mk _ ({} : Port.State Key Ack)) ⟨trivial,Bridge.Step.manage (by trivial) take,rfl⟩ ?_
  refine .cons (t := Coupled.State.mk _ ({} : Port.State Key Ack)) ⟨trivial,Bridge.Step.manage (by trivial) ready,rfl⟩ ?_
  refine .cons (t := Coupled.State.mk _ ({} : Port.State Key Ack)) ⟨trivial,Bridge.Step.send rfl send,rfl⟩ ?_
  refine .cons (t := Coupled.State.mk _ ({} : Port.State Key Ack)) ⟨trivial,Bridge.Step.reserve offer,rfl⟩ ?_
  refine .cons (t := Coupled.State.mk _ ({} : Port.State Key Ack)) ⟨trivial,Bridge.Step.stale reject,rfl⟩ ?_
  exact .cons (t := writing p dst l r 0) ⟨rfl,Bridge.Step.write,Port.Step.issue rfl⟩ .nil

@[coder_level 3] theorem answer (l r a out) (ok : fits (job p dst l r a) out) :
    let k := job p dst l r a
    Trace p dst (writing p dst l r a) [.operation (.launch k),.operation (.produce k out),
      .operation (.enqueue k out)] (queued p dst l r a out) := by
  intro k
  let s := writing p dst l r a
  refine .cons (t := (⟨s.host,{s.channel with slot := some (k,.working)}⟩ : State))
    ⟨trivial,rfl,Port.Step.launch rfl⟩ ?_
  refine .cons (t := (⟨s.host,{s.channel with slot := some (k,.answered out)}⟩ : State))
    ⟨ok,rfl,Port.Step.produce rfl⟩ ?_
  exact .cons (t := queued p dst l r a out) ⟨trivial,rfl,Port.Step.enqueue rfl rfl⟩ .nil

@[coder_level 3] theorem retry (l r) :
    let k := job p dst l r 0
    Trace p dst (queued p dst l r 0 .failed)
      [.operation (.reject k (.saved k.binding)),.operation (.reject k .uncertain),
       .operation (.consume k .failed),.operation (.issue (job p dst l r 1))]
      (writing p dst l r 1) := by
  intro k
  let s := queued p dst l r 0 .failed
  refine .cons (t := s) ⟨trivial,rfl,Port.Step.reject (by intro h; cases h)⟩ ?_
  refine .cons (t := s) ⟨trivial,rfl,Port.Step.reject (by intro h; cases h)⟩ ?_
  refine .cons (t := (⟨{s.host with window := .owed key (.idle 1)},{issued := 1,retired := 1}⟩ : State))
    ⟨trivial,Bridge.Step.failed,Port.Step.consume rfl⟩ ?_
  exact .cons (t := writing p dst l r 1) ⟨rfl,Bridge.Step.write,Port.Step.issue rfl⟩ .nil

@[coder_level 3] theorem cases_reached {l r} (grant : Session.ticket p.cfg (Session.initial p.cfg) = some l)
    (tool : Session.Receipt.update r = .complete) :
    let k := job p dst l r 0
    let s := writing p dst l r 0
    let q := queued p dst l r 0 .failed
    Reachable (system p dst) s ∧ (system p dst).step s (.operation (.reject k (.saved k.binding))) s ∧
    Reachable (system p dst) q ∧ (∀ j t, ¬ (system p dst).step q (.operation (.issue j)) t) ∧
    (∀ (peers : List Nat) d, Refresh.Trace p.fd p.cfg (Bridge.seed p) q.host.desk
       (peers.map WriterStop.busy) d ↔ d = q.host.desk) ∧
    ∀ out, fits (job p dst l r 1) out → Reachable (system p dst) (queued p dst l r 1 out) := by
  intro k s q
  have rs := (start p dst grant tool).reachable (.start ⟨rfl,rfl⟩)
  have rq := (answer p dst l r 0 .failed trivial).reachable rs
  have pen := (evidence p dst rq (k := k) (r := .failed) rfl).2.1
  have owns := (active p dst ((safe p dst).reachable rq).1 pen).1
  refine ⟨rs,(refusal p dst _ _ _ _).mpr ⟨(by intro eq; cases eq),rfl⟩,rq,?_,
    WriterStop.contend p owns,fun out ok => (answer p dst l r 1 out ok).reachable
      ((retry p dst l r).reachable rq)⟩
  intro j t hit
  have off := ((safe p dst).dispatch rq hit).2.1.1
  cases off

@[coder_level 4] theorem challenges (graph : Bool) :
    let p := exampleProfile graph
    let l : Sigil.Ledger := ⟨63,[visit p]⟩
    let r := GoalResume.billed .complete 2
    let dst : Fence.Address := ⟨3,7⟩
    let k := job p dst l r 1
    let bad := queued p dst l r 1 .failed
    let good := queued p dst l r 1 (.saved k.binding)
    let refuse (s : State) j out := (system p dst).step s (.operation (.reject j out)) s ∧
      ∀ t, ¬ (system p dst).step s (.operation (.consume j out)) t
    Reachable (system p dst) bad ∧ Reachable (system p dst) good ∧ bad.host = good.host ∧
    Fence.Accept dst bad.host (packet k (.saved k.binding)) ∧
    refuse bad k (.saved k.binding) ∧ refuse bad (job p dst l r 0) .failed ∧
    refuse good k .failed ∧ refuse good k (.saved {k.binding with stamp := k.binding.stamp+1}) ∧
    refuse good {k with address := ⟨3,8⟩} (.saved k.binding) ∧
    refuse good {k with address := ⟨4,7⟩} (.saved k.binding) ∧
    ∃ t, (system p dst).step good (.operation (.consume k (.saved k.binding))) t ∧
      t.host.window = .closed ∧ t.host.desk.lock.core.held = none ∧
      t.host.front.2 = [⟨k.binding.stamp,r.call⟩] ∧ t.host.desk.lock.core.disk.state.goal.used = 27 ∧
      t.host.desk.lock.core.disk.state.bill.calls = 1 ∧ t.channel.retired = 2 ∧
      (system p dst).step t (.operation (.reject k (.saved k.binding))) t := by
  intro p l r dst k bad good refuse
  have grant : Session.ticket p.cfg (Session.initial p.cfg) = some l := rfl
  have ready := (cases_reached p dst grant (r := r) rfl).2.2.2.2.2
  have rb : Reachable (system p dst) bad := ready .failed trivial
  have rg : Reachable (system p dst) good := ready (.saved k.binding) rfl
  have off {s out} (rs : Reachable (system p dst) s) (q : s.channel.queue = some (k,out))
      (j a) (ne : (j,a) ≠ (k,out)) : refuse s j a := by
    obtain ⟨deny,never,_⟩ := substitute p dst rs q j a ne
    exact ⟨deny,never⟩
  have fail := off rb (out := .failed) rfl
  have pass := off rg (out := .saved k.binding) rfl
  refine ⟨rb,rg,rfl,⟨rfl,rfl,rfl⟩,fail _ _ (by intro h; cases h),fail _ _ (fun h => Nat.zero_ne_one (congrArg Key.attempt (Prod.mk.inj h).1)),
    pass _ _ (by intro h; cases h),pass _ _ ?_,pass _ _ (fun h => (by decide : 8 ≠ 7) (congrArg (fun j : Key => j.address.birth) (Prod.mk.inj h).1)),
    pass _ _ (fun h => (by decide : 4 ≠ 3) (congrArg (fun j : Key => j.address.slot) (Prod.mk.inj h).1)),?_⟩
  · intro eq
    have h := Ack.saved.inj (Prod.mk.inj eq).2
    exact Nat.succ_ne_self _ (congrArg Reservation.Binding.stamp h)
  obtain ⟨_,_,_,_,_,t,hit,_,book,_,bill,used,free⟩ := productive p grant (r := r) rfl false
  let u : State := ⟨t,{issued := 2,retired := 2}⟩
  refine ⟨u,⟨trivial,hit,Port.Step.consume rfl⟩,?_,free,book,used,?_,rfl,
    (refusal p dst _ _ _ _).mpr ⟨(by intro h; cases h),rfl⟩⟩
  · cases hit; rfl
  · exact congrArg Accounting.Ledger.calls bill

@[coder_level 4] theorem loss (graph : Bool) :
    let p := exampleProfile graph
    let l : Sigil.Ledger := ⟨63,[visit p]⟩
    let r := GoalResume.billed .complete 2
    let dst : Fence.Address := ⟨3,7⟩
    let k := job p dst l r 1
    let s := queued p dst l r 1 .uncertain
    let j := k.binding.job p.cfg (Bridge.flight p l false)
    let read (cut) := Reconcile.read p.cfg (Recovery.interrupt j cut) (Image.capture j)
    Reachable (system p dst) s ∧ ∃ t, (system p dst).step s (.operation (.consume k .uncertain)) t ∧
      t.host.window = .owed key (.unknown 1) ∧
      (∀ u, ¬ (system p dst).step t (.localStep (.manage (.release key))) u) ∧
      (read .recorded).session.bill = (read .debited).session.bill ∧
      (read .recorded).session.goal.used = (read .debited).session.goal.used ∧
      (read .recorded).session.goal.status = .paused ∧ (read .debited).session.goal.status = .complete ∧
      Reconcile.Opened p (Transfer.saved (read .recorded) [] p.model) key ⟨3,76⟩ 8 := by
  intro p l r dst k s j read
  have grant : Session.ticket p.cfg (Session.initial p.cfg) = some l := rfl
  have rs : Reachable (system p dst) s :=
    (cases_reached p dst grant (r := r) rfl).2.2.2.2.2 .uncertain trivial
  obtain ⟨t,h⟩ := (enabled p dst rs k .uncertain).mpr rfl
  have rh : Reachable (Bridge.system p) s.host := (Coupled.host (profile p dst)).reachable (s := s) rs
  have held : s.host.front = (.held (Bridge.flight p l false) k.binding (Image.capture j),[]) := rfl
  have ev : Reconcile.Custody j (Image.capture j) (Image.capture j) (Recovery.interrupt j .recorded) :=
    ⟨rfl,.recorded,rfl⟩
  have lost : Bridge.Step p s.host (.uncertain key 1) t.host := h.2.1
  obtain ⟨_,_,_,_,_,_,off,_,_,_,fresh⟩ := Reconcile.handoff p rh held lost .nil ev
  obtain ⟨bill,units,paused,complete⟩ := Reconcile.ambiguous p rh held rfl
  exact ⟨rs,t,h,(uncertain p dst h .nil).2.2.1,fun u step => off u.host step.2.1,
    bill,units,paused,complete,fresh _ _ (by decide)⟩
end Coder.System.SavePort.Example
