import Coder.System.Bridge
import Coder.System.Transfer

/-! An isolated handoff, not a retry edge of Bridge. The durable inputs are
`Recovery.Disk` and `Image.Pending`, the existing normalized record (no JSON
codec). The cut is a ghost witness, never an argument of `Image.load`.
A new lease machine is conditional on external, exclusive reopen custody. -/
namespace Coder.System.Reconcile
open Reservation (Binding Phase)
open Recovery (Job Cut Disk)

variable (p : Bridge.Profile)

-- This projection only exists on the restricted Bridge alphabet. An
-- arbitrary Lineage history may contain a text post outside Reservation.
@[coder_level 0] def event : Bridge.Event → Option Reservation.Action
  | .send _ id => some (.accept (.send id))
  | .cancel _ => some (.accept .cancel)
  | .reserve _ b => some (.reserve b)
  | .commit _ _ b => some (.settle b)
  | _ => none

@[coder_level 3] def reservation : Projection (Bridge.system p) (Reservation.system p.cfg) where
  state s := s.front.1
  event := event
  start := by rintro _ rfl; exact ⟨_,⟨rfl,p.admissible⟩,rfl⟩
  simulate := by
    intro s a t hit
    change Bridge.Step p s a t at hit
    cases hit with
    | send _ h => exact Reservation.Step.accept trivial h
    | cancel => exact Reservation.Step.accept (e := .cancel) trivial rfl
    | reserve h => exact Reservation.Step.reserve h.2.2.1 h.2.2.2
    | commit => exact Reservation.Step.settle
    | _ => rfl

variable {s : Bridge.State} {f : Session.State} {b : Binding} {img : Image.Pending}
  {xs : Lineage.Book}

-- Nothing assumed about a copied live job. Extract the held visit, base,
-- stamp and actual pending record from the reachable parent.
@[coder_level 3] theorem source (reach : Reachable (Bridge.system p) s)
    (held : s.front = (.held f b img,xs)) :
    Reachable (Reservation.system p.cfg) (.held f b img) ∧
    Reachable (Lineage.system p.cfg p.origin) (.held f b img,xs) ∧
    img = Image.capture (b.job p.cfg f) ∧ b.id = Session.fresh p.cfg f ∧
    b.receipt.update = .complete ∧ b.base = Lineage.basis p.origin xs ∧
    b.stamp ∉ xs.map Lineage.Entry.stamp ∧ xs = [] ∧ f.bill.calls = 0 := by
  have reserved : Reachable (Reservation.system p.cfg) s.front.1 := (reservation p).reachable reach
  obtain ⟨line,_,_,joint⟩ := Bridge.both p reach
  rw [held] at reserved line
  have valid := (Lineage.safe p.cfg p.origin).reachable line
  have empty : xs = [] := by
    cases w : s.window <;> simp [Bridge.Joined,w,held,Bridge.start] at joint
    exact joint.2.2.1
  have permit := (Reservation.settlement p.cfg reserved).2.1
  exact ⟨reserved,line,valid.1.1.2,permit.2.1,valid.1.2.1,valid.2.2.1,valid.2.2.2,
    empty,valid.2.1.1.trans (by rw [empty]; rfl)⟩

-- Only the reader knows disk and pending. It consumes no live reply,
-- guessed goal update, cut, attempt number or previous writer cache.
@[coder_level 1] def read (cfg : Session.Config) (raw : Disk) (bytes : Image.Pending) :=
  Image.load cfg raw bytes

-- External correspondence of independently supplied read-back data. A
-- matching stamp or generation alone is deliberately insufficient.
@[coder_level 3] def Custody (j : Job) (held bytes : Image.Pending) (raw : Disk) : Prop :=
  bytes = held ∧ ∃ k, raw = Recovery.interrupt j k

-- The charge and goal units are independent of which authorized cut happened.
-- The status discriminator uses the on-disk last stamp, not the volatile request.
@[coder_invariant, coder_level 3] structure Settled (j : Job) (xs : Lineage.Book) (raw d : Disk) : Prop where
  durable : Recovery.Durable j d
  balanced : Session.Balanced d.session
  ledger : Lineage.Linked p.origin (xs ++ [Lineage.debit j]) d.session
  unique : ((xs ++ [Lineage.debit j]).map Lineage.Entry.stamp).Nodup
  bill : d.session.bill = Accounting.record j.source.bill j.receipt.call
  units : d.session.goal.used = j.source.goal.used + j.receipt.amount.getD 0
  calls : d.session.bill.calls = j.source.bill.calls + 1
  entry : d.billing.entries = 1
  last : d.billing.last = some j.stamp
  cleared : d.pending = false
  graph : Session.ticket p.cfg d.session = none
  native : Session.nativeTicket p.cfg d.session = none
  status : (Goal.settle j.source.goal j.receipt.amount .progress).status = .active →
    d.session.goal.status = if raw.billing.last = some j.stamp then .complete else .paused
  closed : ∀ further, read p.cfg d further = d

@[coder_level 2] theorem stable {j before raw d} (done : Settled p j before raw d)
    (later : List Image.Pending) :
    later.foldl (read p.cfg) d = d := by
  induction later with
  | nil => rfl
  | cons h t ih =>
    rw [List.foldl_cons,done.closed]; exact ih

-- The stopped writer cannot use its Lineage history to post again.
-- Even an arbitrary suffix, not just two chosen recoveries, keeps the book.
@[coder_level 3] theorem stopped {j raw d k events final}
    (done : Settled p j xs raw d)
    (tail : Lineage.Trace p.cfg p.origin
      (.stopped j k d img,xs ++ [Lineage.debit j]) events final) :
    final = (.stopped j k d img,xs ++ [Lineage.debit j]) ∧
    ∀ e ∈ events, e = Lineage.Action.run .recover := by
  generalize h : (Phase.stopped j k d img,xs ++ [Lineage.debit j]) = n at tail
  induction tail with
  | nil => exact ⟨rfl,by simp⟩
  | @cons n e z es t edge _ ih =>
    subst n
    change Lineage.Step p.cfg p.origin _ e z at edge
    cases edge with
    | run step =>
      cases step
      obtain ⟨eq,rest⟩ := ih (by rw [show Image.load p.cfg d img = d from done.closed img]; rfl)
      rw [show Image.load p.cfg d img = d from done.closed img] at eq
      exact ⟨eq,by simpa using rest⟩

@[coder_level 3] theorem down (reach : Reachable (Bridge.system p) s)
    (held : s.front = (.held f b img,xs)) (k : Cut) :
    let j := b.job p.cfg f
    Reachable (Lineage.system p.cfg p.origin) (.down j k (Recovery.interrupt j k) img,xs) :=
  .next (source p reach held).2.1 (Lineage.Step.run (.crash (k := k)))

-- The projected held node has a real Lineage continuation. Its first
-- recovery appends the debit; the second recovery is a stutter.
@[coder_level 3] theorem load (reach : Reachable (Bridge.system p) s)
    (held : s.front = (.held f b img,xs)) (k : Cut) :
    let j := b.job p.cfg f
    let raw := Recovery.interrupt j k
    let d := read p.cfg raw img
    let final := (Phase.stopped j k d img,xs ++ [Lineage.debit j])
    Lineage.Trace p.cfg p.origin s.front [.run (.crash b k),.run .recover,.run .recover] final ∧
    Reachable (Lineage.system p.cfg p.origin) final ∧
    Settled p j xs raw d ∧ GoalResume.Consistent p.cfg (Transfer.saved d [] p.model) := by
  intro j raw d final
  obtain ⟨r,_,_,_,complete,_,_,_,zero⟩ := source p reach held
  obtain ⟨_,eq,durable,balanced,bill,closed⟩ := Reservation.recovery p.cfg r k
  have once : Reachable (Lineage.system p.cfg p.origin) final :=
    .next (down p reach held k) (Lineage.Step.run .recover)
  have linked : Lineage.Linked p.origin (xs ++ [Lineage.debit j]) d.session :=
    ((Lineage.safe p.cfg p.origin).reachable once).2.1
  have again : Selective.Step p.cfg p.origin.supply final.1 .recover final.1 := by
    have hit : Selective.Step p.cfg p.origin.supply (.stopped j k d img) .recover
        (.stopped j k (Image.load p.cfg d img) img) := .again
    rw [show Image.load p.cfg d img = d from closed img] at hit
    exact hit
  have active : Slice.Active p.cfg f := ((Reservation.safe p.cfg).reachable r).1.1
  have owed := (Reservation.settlement p.cfg r).2.1.1
  have usage := Recovery.usage_once j k (active.2.2.1 owed)
  rw [Recovery.normalize] at usage
  have stamped : raw.billing.last = some j.stamp ↔ Recovery.committed k = true :=
    (Lineage.interrupted p.cfg p.origin (down p reach held k)).2.2.2.2.1
  have fixed : d = Recovery.settled j k := eq
  refine ⟨?_,once,?_,(Transfer.transfer p.cfg r k [] p.model zero.symm []).1⟩
  · rw [held]
    exact .cons (Lineage.Step.run (.crash (k := k))) (.cons (Lineage.Step.run .recover)
      (.cons (Lineage.Step.run again) .nil))
  · have parked := durable.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨durable,balanced,linked,Lineage.unique p.origin linked,bill,?_,?_,?_,
      durable.2.1,?_,parked.1,parked.2,?_,closed⟩
    · rw [fixed]; exact usage.1
    · rw [show d.session.bill = Accounting.record j.source.bill j.receipt.call from bill]; rfl
    · rw [fixed]; rfl
    · rw [fixed]; rfl
    · intro room
      rw [fixed,← Recovery.normalize]
      simpa only [stamped] using Recovery.completion_boundary j k complete room

-- The charge can already be present while the journal lacks the entry.
-- A second crash after receipt repair changes the cut tag, not the result.
@[coder_level 3] theorem repair_loss (reach : Reachable (Bridge.system p) s)
    (held : s.front = (.held f b img,xs)) :
    let j := b.job p.cfg f
    let raw := Recovery.interrupt j .debited
    let fixed := Recovery.repair raw
    let d := read p.cfg raw img
    fixed.session = raw.session ∧ fixed.transcript = raw.transcript ∧
    raw.billing.entries = 0 ∧ fixed.billing.entries = 1 ∧ fixed.billing.receipt = false ∧
    fixed.pending = true ∧ read p.cfg fixed img = d ∧
    Lineage.Trace p.cfg p.origin s.front
      [.run (.crash b .debited),.repairLoss,.run .recover,.run .recover]
      (.stopped j .cleared d img,xs ++ [Lineage.debit j]) ∧ Settled p j xs raw d := by
  intro j raw fixed d
  obtain ⟨edge,session,transcript,entries,clear,_,pending,eq⟩ :=
    Lineage.repaired p.cfg p.origin (down p reach held .debited)
  have done := (load p reach held .debited).2.2.1
  have again : Selective.Step p.cfg p.origin.supply (.stopped j .cleared d img) .recover
      (.stopped j .cleared d img) := by
    have hit : Selective.Step p.cfg p.origin.supply (.stopped j .cleared d img) .recover
        (.stopped j .cleared (Image.load p.cfg d img) img) := .again
    rw [show Image.load p.cfg d img = d from done.closed img] at hit
    exact hit
  have next : Selective.Step p.cfg p.origin.supply (.down j .cleared fixed img) .recover
      (.stopped j .cleared d img) := by
    have hit : Selective.Step p.cfg p.origin.supply (.down j .cleared fixed img) .recover
        (.stopped j .cleared (Image.load p.cfg fixed img) img) := .recover
    rw [show Image.load p.cfg fixed img = d from eq] at hit
    exact hit
  refine ⟨session,transcript,rfl,entries,clear,pending,eq,?_,done⟩
  rw [held]
  exact .cons (Lineage.Step.run .crash) (.cons edge (.cons (Lineage.Step.run next)
    (.cons (Lineage.Step.run again) .nil)))

-- Actual read-back inputs are independent arguments. Do not feed the
-- witness cut or the lost live job to the executable reader.
@[coder_level 3] theorem reconcile (reach : Reachable (Bridge.system p) s)
    (held : s.front = (.held f b img,xs)) {raw bytes}
    (evidence : Custody (b.job p.cfg f) img bytes raw) :
    let j := b.job p.cfg f
    let d := read p.cfg raw bytes
    Settled p j xs raw d ∧ GoalResume.Consistent p.cfg (Transfer.saved d [] p.model) ∧
    ∃ k, raw = Recovery.interrupt j k ∧
      Lineage.Trace p.cfg p.origin s.front [.run (.crash b k),.run .recover,.run .recover]
        (.stopped j k d bytes,xs ++ [Lineage.debit j]) := by
  intro j d
  obtain ⟨rfl,k,rfl⟩ := evidence
  obtain ⟨trace,_,done,seed⟩ := load p reach held k
  exact ⟨done,seed,k,rfl,trace⟩

-- A distinct machine starts with no held writer and a reset epoch. Its
-- initial value is the recovered disk, never the prior process's cache.
@[coder_level 1] def reloaded (fd : LockIdentity.Identity) (first : GoalResume.Saved)
    (i : Nat) : Refresh.State :=
  let key : Lease.Key := ⟨i,1⟩
  Refresh.updated (Refresh.claimed fd (Refresh.initial first) key) key .reloaded

-- The new key is sampled independently. In particular, do not assume
-- a fresh epoch namespace makes a pair of Nat coordinates globally unique.
@[coder_level 3] structure Opened (first : GoalResume.Saved) (old : Lease.Key)
    (fd : LockIdentity.Identity) (i : Nat) : Prop where
  path : Refresh.Trace fd p.cfg first (Refresh.initial first)
    [.reclaim i (.path fd) (.lease (.acquired ⟨i,1⟩)),
     .refresh ⟨i,1⟩ {before := false} .reloaded] (reloaded fd first i)
  ready : Reachable (Refresh.system fd p.cfg first) (reloaded fd first i)
  stale : ∀ e, Refresh.Step fd p.cfg (reloaded fd first i) (.denied old e) (reloaded fd first i) ∧
    LockIdentity.apply fd p.cfg (reloaded fd first i).lock (.commit old e) =
      (.lease .stale,(reloaded fd first i).lock) ∧
    ∀ t, ¬ Refresh.Step fd p.cfg (reloaded fd first i) (.commit old e) t
  writer : ∀ e, ∃ t, Refresh.Step fd p.cfg (reloaded fd first i) (.commit ⟨i,1⟩ e) t ∧
    Reachable (Refresh.system fd p.cfg first) t ∧
    t.lock.core.disk = GoalResume.restart p.cfg first e ∧ t.lock.core.held = none

@[coder_level 3] theorem acquire {first} (ok : GoalResume.Consistent p.cfg first)
    {old : Lease.Key} (fd : LockIdentity.Identity) (i : Nat) (distinct : Lease.Key.mk i 1 ≠ old) :
    Opened p first old fd i := by
  let key : Lease.Key := ⟨i,1⟩
  let d := reloaded fd first i
  have start : Reachable (Refresh.system fd p.cfg first) (Refresh.initial first) := .start ⟨rfl,ok⟩
  have take : Refresh.Step fd p.cfg (Refresh.initial first)
      (.reclaim i (.path fd) (.lease (.acquired key))) (Refresh.claimed fd (Refresh.initial first) key) :=
    .take i rfl
  have check : Refresh.Step fd p.cfg (Refresh.claimed fd (Refresh.initial first) key)
      (.refresh key {before := false} .reloaded) d :=
    .refresh (k := key) {before := false} rfl (by intro bad; cases bad)
  have now : Reachable (Refresh.system fd p.cfg first) d := .next (.next start take) check
  have off : d.gate ≠ .ready old := fun h => distinct (Refresh.Gate.ready.inj h)
  refine ⟨.cons take (.cons check .nil),now,?_,?_⟩
  · intro e
    refine ⟨.denied e off,LockIdentity.stale fd p.cfg d.lock old e ?_,?_⟩
    · exact fun h => distinct (Option.some.inj h)
    · intro t hit
      exact off (Refresh.latest fd p.cfg ((Refresh.safe fd p.cfg first).reachable now) hit).1
  · intro e
    have edge : Refresh.Step fd p.cfg d (.commit key e)
        (Refresh.savedAfter p.cfg d ⟨key,first⟩ e) := .commit ⟨key,first⟩ e rfl rfl
    exact ⟨_,edge,.next now edge,rfl,rfl⟩

-- Keep the original unknown writer, with its last confirmed snapshot,
-- isolated from the new machine. The former has NO release/recovery edge.
@[coder_level 4] theorem handoff {u t k a events raw bytes}
    (reach : Reachable (Bridge.system p) s) (held : s.front = (.held f b img,xs))
    (lost : Bridge.Step p s (.uncertain k a) u) (tail : Bridge.Trace p u events t)
    (evidence : Custody (b.job p.cfg f) img bytes raw) :
    let j := b.job p.cfg f
    let d := read p.cfg raw bytes
    let first := Transfer.saved d [] p.model
    t = u ∧ t.front = s.front ∧ t.desk = s.desk ∧ t.desk.gate = .ready k ∧
    t.desk.lock.core.disk = Bridge.seed p ∧ t.desk.lock.core.disk ≠ first ∧
    (∀ v, ¬ Bridge.Step p t (.manage (.release k)) v) ∧
    (∀ i n r, Bridge.routeAck t.window i n r = none ∧ ∀ v, ¬ Bridge.Step p t (r.event i n) v) ∧
    Settled p j xs raw d ∧ GoalResume.Consistent p.cfg first ∧
    ∀ fd i, Lease.Key.mk i 1 ≠ k → Opened p first k fd i := by
  intro j d first
  obtain ⟨same,front,desk,unknown,_,_,refusal⟩ := Bridge.no_replay p lost tail
  obtain ⟨paid,cons,_⟩ := reconcile p reach held evidence
  have linked := (Bridge.both p reach).2.2.2
  have wrote : s.window = .owed k (.writing a) := ((Bridge.safe p).dispatch reach lost).1
  simp only [Bridge.Joined,wrote] at linked
  have seed : t.desk.lock.core.disk = Bridge.seed p := by rw [desk]; exact linked.1
  refine ⟨same,front,desk,by rw [desk]; exact linked.2.1,seed,?_,?_,refusal,paid,cons,
    fun fd i ne => acquire p cons fd i ne⟩
  · intro eq
    have missing : d.session.bill.calls = 0 :=
      congrArg (fun z : GoalResume.Saved => z.state.bill.calls) (eq.symm.trans seed)
    exact Nat.succ_ne_zero _ (paid.calls.symm.trans missing)
  · intro v release
    cases release; cases unknown

-- A fresh lease may successfully close on a refused request. Use the
-- actual recovered accounting floor, not the original desk's empty seed.
@[coder_level 3] theorem capped (reach : Reachable (Bridge.system p) s)
    (held : s.front = (.held f b img,xs)) {raw bytes}
    (evidence : Custody (b.job p.cfg f) img bytes raw) {old fd i}
    (opened : Opened p (Transfer.saved (read p.cfg raw bytes) [] p.model) old fd i)
    (e : GoalResume.Restart) {limit : Nat} (cap : e.cap = some limit)
    (barrier : b.receipt.charge = none ∨ limit ≤ f.bill.cost + f.bill.extra +
      max (b.receipt.charge.getD 0) (b.receipt.quote.getD 0)) :
    let first := Transfer.saved (read p.cfg raw bytes) [] p.model
    let cfg := {p.cfg with run := e.run,cap := e.cap}
    Session.ticket cfg (GoalResume.reset cfg first) = none ∧
    Session.nativeTicket cfg (GoalResume.reset cfg first) = none ∧
    ∃ t, Refresh.Step fd p.cfg (reloaded fd first i) (.commit ⟨i,1⟩ e) t ∧
      t.lock.core.disk = first ∧ t.lock.core.held = none := by
  obtain ⟨r,_,_,_,_,_,_,_,zero⟩ := source p reach held
  obtain ⟨rfl,k,rfl⟩ := evidence
  obtain ⟨graph,native,denied⟩ := Transfer.capped p.cfg r k [] p.model zero.symm [] e limit cap barrier
  obtain ⟨t,step,_,disk,free⟩ := opened.writer e
  exact ⟨graph,native,t,step,disk.trans denied,free⟩

-- In contrast, a separately admitted explicit restart uses a fresh visit.
-- The old reply cannot be re-posted, even while that new visit is pending.
@[coder_level 3] theorem fresh_run {first old fd i} (opened : Opened p first old fd i)
    (prior : Sigil.Visit) (e : GoalResume.Restart) (distinct : prior.run ≠ e.run)
    {l : Sigil.Ledger}
    (grant : let cfg := {p.cfg with run := e.run,cap := e.cap}
             Session.ticket cfg (GoalResume.reset cfg first) = some l) :
    let cfg := {p.cfg with run := e.run,cap := e.cap}
    let start := GoalResume.reset cfg first
    let waiting := Session.dispatched start l
    Session.step cfg start (.send (Session.fresh cfg start)) = some waiting ∧
    (∀ r, Session.step cfg waiting (.post prior r) = none) ∧
    Session.step cfg waiting (.post (Session.fresh cfg start) e.reply) =
      some (Session.posted cfg waiting e.reply) ∧
    ∃ t, Refresh.Step fd p.cfg (reloaded fd first i) (.commit ⟨i,1⟩ e) t ∧
      t.lock.core.disk.state = Session.posted cfg waiting e.reply ∧
      t.lock.core.disk.models = first.models ++ [e.model] ∧
      GoalResume.calls t.lock.core.disk = GoalResume.calls first + 1 := by
  intro cfg start waiting
  have live := GoalResume.stale cfg first prior e.reply distinct l grant
  obtain ⟨t,step,_,disk,_⟩ := opened.writer e
  refine ⟨live.1,fun r => (GoalResume.stale cfg first prior r distinct l grant).2.1,
    live.2.2.1,t,step,?_⟩
  rw [disk,GoalResume.restart,GoalResume.submit_eq,grant]
  exact ⟨rfl,rfl,rfl⟩

-- Counterexample to treating the two numerical lease coordinates as a
-- durable fence. A reset namespace can accept exactly the same coordinates.
@[coder_level 2] theorem alias_key (fd : LockIdentity.Identity) (first : GoalResume.Saved)
    (i : Nat) (e : GoalResume.Restart) :
    let repeated : Lease.Key := ⟨i,1⟩
    (LockIdentity.apply fd p.cfg (reloaded fd first i).lock (.commit repeated e)).1 =
      .lease .committed := by
  simp [reloaded,Refresh.updated,Refresh.State.put,Refresh.claimed,LockIdentity.apply,
    LockIdentity.finish,Lease.apply]

-- A byte-level claim would require a decoder. This is a strict counterexample
-- for the normalized fields the actual Image reader consumes.
@[coder_level 2] theorem partial_identity :
    let j := Recovery.fixture
    let raw := Recovery.interrupt j .recorded
    let img := Image.capture j
    let altered := {img with output := some 8}
    altered.stamp = img.stamp ∧ altered.generation = img.generation ∧
    ¬ Custody j img altered raw ∧
    (read j.config raw img).session.goal.used = 27 ∧
    (read j.config raw altered).session.goal.used = 28 := by
  intro j raw img altered
  refine ⟨rfl,rfl,?_,rfl,rfl⟩
  intro h
  have bad : some 8 = (some 7 : Option Nat) := congrArg Image.Pending.output h.1
  cases bad

-- Without the disk, even all the captured usage and an authenticated
-- reservation would not say whether the completion was persisted.
@[coder_level 3] theorem ambiguous (reach : Reachable (Bridge.system p) s)
    (held : s.front = (.held f b img,xs))
    (room : (Goal.settle f.goal b.receipt.amount .progress).status = .active) :
    let j := b.job p.cfg f
    let early := read p.cfg (Recovery.interrupt j .recorded) img
    let late := read p.cfg (Recovery.interrupt j .debited) img
    early.session.bill = late.session.bill ∧ early.session.goal.used = late.session.goal.used ∧
    early.session.goal.status = .paused ∧ late.session.goal.status = .complete := by
  intro j early late
  have a := (load p reach held .recorded).2.2.1
  have z := (load p reach held .debited).2.2.1
  exact ⟨a.bill.trans z.bill.symm,a.units.trans z.units.symm,a.status room,
    (z.status room).trans (ite_eq_left rfl)⟩

-- Uncancelled retry, uncertain ACK, read-back at .recorded. Neither a
-- stale writer nor a cap refusal spends again. An explicit fresh run can.
open Bridge.Example in
@[coder_level 4] theorem witness (graph : Bool) :
    let p := exampleProfile graph
    let l : Sigil.Ledger := ⟨63,[visit p]⟩
    let r := GoalResume.billed .complete 2
    let b := frozen p l r false
    let s := waiting p l r false
    let j := b.job p.cfg (Bridge.flight p l false)
    let raw := Recovery.interrupt j .recorded
    let img := Image.capture j
    let d := read p.cfg raw img
    let first := Transfer.saved d [] p.model
    let fd : LockIdentity.Identity := ⟨3,76⟩
    let now := reloaded fd first 8
    let pay := GoalResume.Restart.mk graph 6 43 none (GoalResume.billed .pause 1)
    let cap := {pay with cap := some 20000000}
    Reachable (Bridge.system p) s ∧
    (∃ u, Bridge.Step p s (.uncertain key 1) u ∧
      Bridge.routeAck u.window key 1 (.saved b) = none) ∧
    Settled p j [] raw d ∧ d.session.goal.status = .paused ∧ d.session.goal.used = 27 ∧
    Opened p first key fd 8 ∧
    (∃ t, Refresh.Step fd p.cfg now (.commit ⟨8,1⟩ cap) t ∧ t.lock.core.disk = first) ∧
    ∃ t, Refresh.Step fd p.cfg now (.commit ⟨8,1⟩ pay) t ∧
      GoalResume.calls t.lock.core.disk = 2 ∧ t.lock.core.disk.models = [5,6] ∧
      t.lock.core.disk.state.goal.used = 54 := by
  intro p l r b s j raw img d first fd now pay cap
  have grant : Session.ticket p.cfg (Session.initial p.cfg) = some l := rfl
  obtain ⟨reach,_,_,_,⟨u,lost,_,window⟩,_⟩ := productive p grant (r := r) rfl false
  have held : s.front = (.held (Bridge.flight p l false) b img,[]) := rfl
  have evidence : Custody j img img raw := ⟨rfl,.recorded,rfl⟩
  obtain ⟨_,_,_,_,_,_,_,_,paid,_,fresh⟩ := handoff p reach held lost .nil evidence
  have opened : Opened p first key fd 8 := fresh fd 8 (by decide)
  obtain ⟨_,_,t,off,same,_⟩ := capped p reach held evidence opened cap (limit := 20000000) rfl
    (.inr (by change 20000000 ≤ 0 + 0 + max 20000000 20000000; decide))
  let cfg := {p.cfg with run := pay.run,cap := pay.cap}
  let begin := GoalResume.reset cfg first
  have next : Session.ticket cfg begin = some ⟨63,[Session.fresh cfg begin]⟩ := rfl
  obtain ⟨_,_,_,v,edge,state,models,calls⟩ := fresh_run p opened b.id pay
    (by change 42 ≠ 43; decide) next
  exact ⟨reach,⟨u,lost,by rw [window]; rfl⟩,paid,rfl,rfl,opened,⟨t,off,same⟩,
    v,edge,calls,models,by rw [state]; rfl⟩

end Coder.System.Reconcile
