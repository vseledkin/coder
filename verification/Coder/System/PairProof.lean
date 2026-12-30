import Coder.System.PairAudit

/-! Connect the private handle script and input gate to the very image
confirmed by the joined writer, even after intervening samples or retries. -/
namespace Coder.System.PairProof
open PairJoin PairAudit
open SecondWriter (Plan deliver reserve settle)

@[coder_level 1] def inputs (screen : Bool) (events : List InputSource.Event) :=
  events.foldl InputSource.update (InputSource.start screen)

variable (p : Bridge.Profile) (q : Plan) (a : PairAuthority.Scope) (dst : Fence.Address)
  (screen : Bool) (events : List InputSource.Event)

@[coder_level 3] def PrivatePath (l : Sigil.Ledger) :=
  let s := WriterGate.observed p q (inputs screen events)
  let f := Handles.expected p.cfg.limit 0
  let g := Handles.expected p.cfg.limit 1
  HandlePath.Run p.cfg s (.final f.host) (HandlePath.script p.cfg s 0)
    (.sent (Handles.pending p.cfg.limit 1) g.ask.value (some (Session.dispatched s l)))

@[coder_level 3] theorem approved {d l} (hit : Sent p q a (inputs screen events) d l) :
    let i := inputs screen events
    PrivatePath p q screen events l ∧ WriterGate.observed p q i = SecondWriter.middle p q ∧
    i.latched = [] ∧ WriterGate.lines i = [] ∧
    Session.nativeTicket p.cfg (SecondWriter.middle p q) = some l ∧
    l.left + 1 = (SecondWriter.middle p q).tickets.left := by
  intro i
  obtain ⟨xs,pre,hit⟩ := hit
  have path := ((PrivateGate.coupled p q a pre screen true events).2.2.2.1 l).mp hit
  obtain ⟨same,_,_,native,_,_,fuel,_⟩ := WriterGate.send p q a pre hit
  obtain ⟨_,_,_,_,_,empty,clear,_⟩ := (WriterGate.criterion p q a pre i).mp ⟨l,hit⟩
  rw [same] at native fuel
  exact ⟨path.1,same,empty,clear,native,fuel⟩

@[coder_level 3] theorem confirmed {s es t d k} (start : Init p q a s)
    (path : Trace p q a dst (inputs screen events) s es t) (pub : t.io.host = .published d k) :
    let i := inputs screen events
    ∃ l, t.auth.writer = (s.auth.writer.1,.done l) ∧
      es.filterMap entry = [deliver p q,reserve p q l,settle p q l] ∧
      PrivatePath p q screen events l ∧ i.latched = [] ∧ WriterGate.lines i = [] ∧
      Reserved p q a s.auth.writer.1 l ∧ k.writer = q.key ∧ k.payload = PublishPair.image p q l ∧
      WriterStop.Retired p d k.writer ∧ d.lock.core.disk = k.payload.saved ∧
      d.lock.core.disk.state.bill = Accounting.record (Accounting.record {} q.text.call) q.turn.receipt.call ∧
      d.lock.core.disk.state.goal.used = q.text.amount.getD 0 + q.turn.receipt.amount.getD 0 ∧
      (k.payload.journal.map Lineage.Entry.stamp).Nodup := by
  intro i
  have v := (safe p q a dst i).reachable (path.reachable (.start start))
  obtain ⟨recorded,acts,_⟩ := history p q a dst i start path
  have old := (PairAuthority.retained p q a acts).1
  have linked := v.2.2.1
  rw [pub] at linked
  have sub : PublishPair.Submit p q t.auth.writer k.writer k.payload true d := linked
  obtain ⟨_,retired,disk,_,_,_,unique,bill,units,_⟩ := PublishPair.published p q
    ((PairAuthority.project p q a).reachable v.1) sub
  have ok : PublishPair.Allowed p q t.auth.writer k.writer k.payload := by
    cases sub with | saved allowed => exact allowed
  obtain ⟨key,_,l,point,payload⟩ := ok
  have eq : t.auth.writer = (s.auth.writer.1,.done l) := Prod.ext old point
  rw [eq] at recorded
  obtain ⟨order,sent,booked⟩ := recorded
  obtain ⟨privatePath,_,clean,lines,_⟩ := approved p q a screen events sent
  exact ⟨l,eq,order,privatePath,clean,lines,booked,key,payload,retired,disk,
    by rw [disk]; exact bill,by rw [disk]; exact units,unique⟩

@[coder_level 3] theorem denied {s es t} (start : Init p q a s)
    (path : Trace p q a dst (inputs screen events) s es t)
    (bad : (inputs screen events).latched ≠ [] ∨ WriterGate.lines (inputs screen events) ≠ []) :
    t.auth.writer.2 = .paid ∧ es.filterMap entry = [] ∧ ∀ d k, t.io.host ≠ .published d k := by
  have no (d l) (hit : Sent p q a (inputs screen events) d l) : False := by
    obtain ⟨_,_,empty,clear,_⟩ := approved p q a screen events hit
    exact bad.elim (· empty) (· clear)
  have log := (history p q a dst _ start path).1
  unfold Record at log
  have paid : t.auth.writer.2 = .paid := by
    cases eq : t.auth.writer.2 with
    | first => rw [eq] at log; contradiction
    | paid => rfl
    | sent => rw [eq] at log; exact (no _ _ log.2).elim
    | held | done => rw [eq] at log; exact (no _ _ log.2.1).elim
  rw [paid] at log
  refine ⟨paid,log,?_⟩
  · intro d k hit
    obtain ⟨_,_,_,_,empty,clear,_⟩ := confirmed p q a dst screen events start path hit
    exact bad.elim (· empty) (· clear)

end Coder.System.PairProof
