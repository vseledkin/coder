import Coder.System.WriterStop
import Coder.System.PendingDraft

/-! The prehistory (failed attachment and peer edit) supplies a paused,
zero-charge snapshot with changed metadata. Only the subsequent reload,
dispatch, contention, cancellation and billing are modeled. -/
namespace Coder.System.WriterStop
open Session PendingInputs
open Bridge (Profile seed)

@[coder_level 0] def key : Lease.Key := ⟨7,1⟩
@[coder_level 1] def change : Refresh.Checks := {revision := some false}

variable (p : Profile)
@[coder_level 1] def desk := Refresh.updated
  (Refresh.claimed p.fd (Refresh.initial (seed p)) key) key (Refresh.check false change)

@[coder_level 1] def events : List Bridge.Event :=
  [.manage (.reclaim 7 (.path p.fd) (.lease (.acquired key))),
   .manage (.refresh key change .reloaded)]

@[coder_level 1] def start : Bridge.State := ⟨desk p,Bridge.start p,.openSlot⟩
@[coder_level 1] def sentState (l : Sigil.Ledger) : Bridge.State :=
  ⟨desk p,(.live (dispatched (initial p.cfg) l),[]),.owed key (.idle 0)⟩

@[coder_level 4] theorem reload {l} (grant : ticket p.cfg (initial p.cfg) = some l) :
    Bridge.Trace p (Bridge.initial p) (events p) (start p) ∧
    Bridge.Step p (start p) (.send key (fresh p.cfg (initial p.cfg))) (sentState p l) ∧
    Refresh.check false change = .reloaded ∧
    (∀ id u, ¬Bridge.Step p
      ⟨Refresh.claimed p.fd (Refresh.initial (seed p)) key,Bridge.start p,.openSlot⟩ (.send key id) u) := by
  have claim : Refresh.Step p.fd p.cfg (Refresh.initial (seed p))
      (.reclaim 7 (.path p.fd) (.lease (.acquired key)))
      (Refresh.claimed p.fd (Refresh.initial (seed p)) key) := .take 7 rfl
  have ready : Refresh.Step p.fd p.cfg (Refresh.claimed p.fd (Refresh.initial (seed p)) key)
      (.refresh key change .reloaded) (desk p) :=
    .refresh (k := key) change rfl (by intro h; cases h)
  have send : step p.cfg (initial p.cfg) (.send (fresh p.cfg (initial p.cfg))) =
      some (dispatched (initial p.cfg) l) := by simp [step,grant]
  refine ⟨.cons (Bridge.Step.manage trivial claim) (.cons (Bridge.Step.manage trivial ready) .nil),
    .send rfl send,rfl,?_⟩
  intro id u hit
  cases hit with
  | send bad _ => cases bad

-- The receipt has to come from the pre-cancellation slot, not from
-- an unsolicited reply to the transport after it has been abandoned.
@[coder_level 1] def reserve (s : State) (r : Option Receipt) :=
  if s.pending then r.map (Selective.bind p.origin.supply s (fresh p.cfg s)) else none

@[coder_level 3] theorem frozen {s t xs k id} (run : Bridge.Trace p (Bridge.initial p) xs s)
    (hit : Bridge.Step p s (.send k id) t) (r : Option Receipt) :
    let wait := Footprint.state t.front.1
    let slot := reserve p wait r
    slot.map Reservation.Binding.receipt = r ∧
    ∀ b ∈ slot, b.id = id ∧ b.stamp = p.origin.stamp 0 ∧
      b.base = Lineage.basis p.origin [] ∧ Permit p.cfg (latched wait [.cancel]) b.post := by
  obtain ⟨_,_,_,l,grant,rfl,live⟩ := checked p run hit
  intro wait slot
  have head := (ticket_spec p.cfg (initial p.cfg) l grant).2.2.2
  dsimp only [slot,wait]
  rw [live]
  cases r with
  | none => exact ⟨rfl,by simp [reserve]⟩
  | some x =>
    refine ⟨rfl,?_⟩
    intro b mem
    cases (show some b = some (Selective.bind p.origin.supply (dispatched (initial p.cfg) l)
      (fresh p.cfg (initial p.cfg)) x) from mem.symm)
    exact ⟨rfl,rfl,by simp [Selective.bind,Lineage.Origin.supply,Lineage.basis,dispatched,initial],
      rfl,rfl,by simp [latched,dispatched,head,Selective.bind,fresh]⟩

-- The interrupt does not manufacture an optional response. Only the
-- visible Bash reservation can install one before the cancellation sample.
@[coder_level 1] inductive Boundary where
  | waiting
  | received (r : Receipt)
  | saved (b : Reservation.Binding) (bytes : Image.Pending)
  | running (b : Reservation.Binding) (bytes : Image.Pending)

@[coder_level 1] inductive Signal where
  | reply (r : Receipt)
  | persist (b : Reservation.Binding) (bytes : Image.Pending)
  | bash

@[coder_level 3] inductive Move (s : State) : Boundary → Signal → Boundary → Prop where
  | reply {r : Receipt} : r.update = .progress → Move s .waiting (.reply r) (.received r)
  | persist {r b} : reserve p s (some r) = some b →
      Move s (.received r) (.persist b (Image.capture (b.job p.cfg s)))
        (.saved b (Image.capture (b.job p.cfg s)))
  | bash {b bytes} : Move s (.saved b bytes) .bash (.running b bytes)

@[coder_level 2] inductive Prefix (s : State) : List Signal → Boundary → Prop where
  | nil : Prefix s [] .waiting
  | next {xs i e j} : Prefix s xs i → Move p s i e j → Prefix s (xs ++ [e]) j

-- Other interruptions (including a failed persist) are outside this
-- successful-persistence profile. They cannot use the no-reply discharge.
@[coder_level 1] inductive Sample : Boundary → Option Reservation.Binding → Prop where
  | waiting : Sample .waiting none
  | bash {b bytes} : Sample (.running b bytes) (some b)

@[coder_level 3] theorem exposed {s t xs k id} (run : Bridge.Trace p (Bridge.initial p) xs s)
    (hit : Bridge.Step p s (.send k id) t) {ys b bytes}
    (path : Prefix p (Footprint.state t.front.1) ys (.running b bytes)) :
    let u := Footprint.state t.front.1
    let held := Reservation.Phase.held u b bytes
    ys = [.reply b.receipt, .persist b bytes, .bash] ∧
    b.receipt.update = .progress ∧ b.id = id ∧ b.stamp = p.origin.stamp 0 ∧
    b.base = Lineage.basis p.origin [] ∧ bytes = Image.capture (b.job p.cfg u) ∧
    Reservation.Step p.cfg (.live u) (.reserve b) held ∧
    Reservation.Step p.cfg held (.settle b) (.live (posted p.cfg u b.receipt)) ∧
    (∀ x, x ≠ b → ∀ q, ¬Reservation.Step p.cfg held (.settle x) q) ∧
    (∀ e j, ¬ Move p u (.running b bytes) e j) := by
  intro u held
  cases path with
  | next saved launch => cases launch with
    | bash => cases saved with
      | next reply write => cases write with
        | @persist r _ bound => cases reply with
          | next empty got => cases got with
            | reply bash =>
              have start {a} (h : Prefix p u a .waiting) : a = [] := by
                cases h with
                | nil => rfl
                | next _ x => cases x
              have orig := start empty
              subst_vars
              obtain ⟨eq,permit⟩ := frozen p run hit (some r)
              rw [bound] at eq permit
              have br : b.receipt = r := Option.some.inj eq
              obtain ⟨ident,stamp,base,_⟩ := permit b rfl
              obtain ⟨_,_,_,l,grant,rfl,live⟩ := checked p run hit
              have step : Reservation.Step p.cfg (.live u) (.reserve b) held := by
                unfold held u; rw [live]; exact .reserve rfl ident
              refine ⟨by simp [br],by rw [br]; exact bash,ident,stamp,base,rfl,step,.settle,?_,?_⟩
              · intro x ne; exact (Reservation.locked p.cfg u b x _ .reserved ne).2.2.2.1
              · intro e j h; cases h

@[coder_level 3] theorem discharge {s t xs k id} (run : Bridge.Trace p (Bridge.initial p) xs s)
    (hit : Bridge.Step p s (.send k id) t) (peers : List Nat) {ys phase slot}
    (path : Prefix p (Footprint.state t.front.1) ys phase) (sample : Sample phase slot) :
    let r := slot.map Reservation.Binding.receipt
    (slot = none ↔ ys = []) ∧ (∀ other, Sample phase other → other = slot) ∧
    (∃ u z, Refresh.Trace p.fd p.cfg (seed p) t.desk (peers.map busy) u ∧
      Refresh.Step p.fd p.cfg u (finish p k r) z) ∧
    ∀ u z, Refresh.Trace p.fd p.cfg (seed p) t.desk (peers.map busy) u →
      Refresh.Step p.fd p.cfg u (finish p k r) z →
      u = t.desk ∧ Retired p z k ∧ GoalResume.Consistent p.cfg z.lock.core.disk ∧
      z.lock.core.disk.state.bill = recorded r ∧
      z.lock.core.disk.state.goal.used = (r.bind Receipt.amount).getD 0 ∧
      z.lock.core.disk.state.goal.status ≠ .active := by
  intro r
  have shape : (slot = none ↔ ys = []) ∧ (∀ x ∈ r, x.update = .progress) := by
    cases sample with
    | waiting => cases path with
      | nil => exact ⟨iff_of_true rfl rfl,by simp [r]⟩
      | next _ mv => cases mv
    | @bash b bytes =>
      obtain ⟨list,tool,_⟩ := exposed p run hit path
      simp [r,list,tool]
  obtain ⟨existsEnd,all⟩ := stop p run hit peers r shape.2
  refine ⟨shape.1,?_,existsEnd,?_⟩
  · intro other matchSlot; cases sample <;> cases matchSlot <;> rfl
  · intro u z race last
    obtain ⟨same,old,disk,_,_,bill,units,parked,_⟩ := all u z race last
    exact ⟨same,old,disk,bill,units,parked⟩

@[coder_level 2] theorem incomplete (r : Receipt) (b : Reservation.Binding) (bytes : Image.Pending)
    (slot : Option Reservation.Binding) :
    ¬ Sample (.received r) slot ∧ ¬ Sample (.saved b bytes) slot := by
  constructor <;> intro ev <;> cases ev

@[coder_level 3] theorem realize {s t xs k id} (run : Bridge.Trace p (Bridge.initial p) xs s)
    (hit : Bridge.Step p s (.send k id) t) (r : Option Receipt)
    (bash : ∀ x ∈ r, x.update = .progress) :
    let u := Footprint.state t.front.1
    ∃ ys phase, Prefix p u ys phase ∧ Sample phase (reserve p u r) := by
  intro u
  cases r with
  | none =>
    have empty : reserve p u none = none := by simp [reserve]
    rw [empty]; exact ⟨_,_,.nil,.waiting⟩
  | some x =>
    have frozenSlot : (reserve p u (some x)).map Reservation.Binding.receipt = some x :=
      (frozen p run hit (some x)).1
    cases h : reserve p u (some x) with
    | none => rw [h] at frozenSlot; cases frozenSlot
    | some b => exact ⟨_,_,.next (.next (.next .nil (.reply (bash x rfl))) (.persist h)) .bash,.bash⟩

@[coder_level 4] theorem histories (graph : Bool) (tool : Bool) :
    let q := Bridge.Example.exampleProfile graph
    let l : Sigil.Ledger := ⟨63,[fresh q.cfg (initial q.cfg)]⟩
    let live := sentState q l
    let r := if tool then some (measured .progress) else none
    let slot := reserve q (Footprint.state live.front.1) r
    Bridge.Trace q (Bridge.initial q) (events q) (start q) ∧
    slot.map Reservation.Binding.receipt = r ∧
    ∃ u z, Refresh.Trace q.fd q.cfg (seed q) live.desk [busy 9] u ∧
      Refresh.Step q.fd q.cfg u (finish q key (slot.map Reservation.Binding.receipt)) z ∧
      u = live.desk ∧ Retired q z key ∧ z.lock.core.disk.state.bill.calls = tool.toNat ∧
      z.lock.core.disk.state.goal.used = 27 * tool.toNat ∧ z.lock.core.disk.state.goal.status = .paused := by
  intro q l live r slot
  have grant : ticket q.cfg (initial q.cfg) = some l := rfl
  obtain ⟨run,send,_⟩ := reload q grant
  have held := (frozen q run send r).1
  have bash : ∀ x ∈ r, x.update = .progress := by cases tool <;> simp [r,measured]
  obtain ⟨ys,phase,path,sample⟩ := realize q run send r bash
  have dischargeAll := discharge q run send [9] path sample
  change slot.map Reservation.Binding.receipt = r at held
  dsimp only at dischargeAll
  rw [show (reserve q (Footprint.state live.front.1) r).map Reservation.Binding.receipt = r from held] at dischargeAll
  obtain ⟨_,_,⟨u,z,race,last⟩,all⟩ := dischargeAll
  obtain ⟨same,off,_,bill,units,_⟩ := all u z race last
  have goal := ((stop q run send [9] r bash).2 u z race last).2.2.2.1
  refine ⟨run,held,u,z,race,by rw [show slot.map Reservation.Binding.receipt = r from held]; exact last,
    same,off,?_,?_,?_⟩
  · rw [bill]; cases tool <;> rfl
  · rw [units]; cases tool <;> rfl
  · rw [goal]; cases tool <;> rfl

@[coder_level 1] def written (r : Receipt) := (r.sample.map (·.written)).getD 0

@[coder_level 1] theorem includes_extended :
    let r := { measured .progress with counts := some ⟨100,80,5,2⟩ }
    written r = 5 ∧ r.amount = some 27 := by decide

-- One HTTP attempt per authorized send in the local fixture. No retry.
-- The inode change is a stimulus. Byte equality and timestamp custody are
-- separate Rust checks; the projections below compare logical identities.
@[coder_level 4] def row (graph tool : Bool) : List Nat :=
  let q := Bridge.Example.exampleProfile graph
  let cfg := q.cfg
  let parked := seed q
  let checkedDesk := desk q
  let source := GoalResume.reset cfg (checkedDesk.localView key.process).saved
  let grant := if graph then ticket cfg source else nativeTicket cfg source
  let wait := grant.map (dispatched source) |>.getD source
  let (verdict,contended) := LockIdentity.apply q.fd cfg checkedDesk.lock (.reclaim 9 .missing)
  let draft := Draft.enter true [Draft.Part.text 1]
  let returned := if verdict == .lease .busy then Draft.restore draft else []
  let r := if tool then some (measured .progress) else none
  let slot := reserve q wait r
  let cancelled := latched wait [.cancel]
  let (action,run) := match slot with
    | none => (Lease.Action.abandon key,(exitRun cancelled []).state)
    | some b => (.commit key (summary q b.receipt),(step cfg cancelled b.post).getD cancelled)
  let done := Lease.next cfg contended.core action
  let late := Lease.next cfg done (.acquire 10 true)
  let book := done.disk.state.bill
  let charge := if book.calls == 1 then some (q.origin.stamp 0) else none
  let matched := slot.any fun b => charge == some b.stamp
  let reminder := if graph then ticket cfg run else nativeTicket cfg run
  let writes := slot.map fun b => written b.receipt
  let same := contended.core.held.map Lease.Writer.key == some key &&
    contended.core.disk.models == checkedDesk.lock.core.disk.models &&
    contended.core.disk.state.goal == checkedDesk.lock.core.disk.state.goal
  [graph.toNat,tool.toNat,(parked.state.goal.status == .paused).toNat,parked.models.length,
    parked.state.bill.calls,parked.state.goal.used,(change.revision == some false).toNat,
    (Refresh.initial parked).lock.core.held.isNone.toNat,(source.goal.status == .active).toNat,
    checkedDesk.lock.core.held.isSome.toNat,wait.tickets.used.length,returned.length,same.toNat,
    slot.isSome.toNat,contended.core.held.isSome.toNat,contended.core.disk.state.bill.calls,
    slot.isSome.toNat,book.calls,matched.toNat,book.input,book.cached,writes.getD 0,book.output,
    done.disk.state.goal.used,run.cancelled.toNat,done.held.isNone.toNat,reminder.isSome.toNat,
    late.disk.state.bill.calls,late.disk.state.goal.used]

end Coder.System.WriterStop

@[coder_level 4] def Coder.writerDispatch := [false,true].flatMap fun graph =>
  [false,true].map (System.WriterStop.row graph)
