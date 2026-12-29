import Coder.System.PublishPair

/-! A second terminal contends while the second POST is pending. Its
explicit retry after a confirmed save samples a changed record and reloads.
No equivalence between logical save and filesystem atomicity is assumed. -/
namespace Coder.System.RetryPair
open Session SecondWriter
variable (p : Bridge.Profile) (q : Plan)

-- There is a real continuation send before contention; no reservation of
-- its reply is needed to exclude a peer. Connect back to the same held slot.
@[coder_level 3] theorem contend {d l} (held : Reachable (system p q) (d,.held l))
    (peers : List Nat) :
    SecondWriter.Trace p q (d,.first) [answer p q,deliver p q] (d,.sent l) ∧
    (∀ u, Refresh.Trace p.fd p.cfg (Bridge.seed p) d (peers.map WriterStop.busy) u ↔ u = d) ∧
    Step p q (d,.sent l) (reserve p q l) (d,.held l) ∧
    (pending p q l).bill.calls = 1 ∧ (pending p q l).tickets.used.length = 2 ∧
    (pending p q l).goal.used = q.text.amount.getD 0 := by
  obtain ⟨start,_,text,⟨host,grant⟩,tool⟩ := (safe p q).reachable held
  have ticks := (ticket_spec p.cfg _ _ grant).2.2.2
  have prior := (ticket_spec p.cfg _ _ start.2.2).2.2.2
  refine ⟨.cons (Step.answer start.2.1 text) (.cons (Step.deliver start.2.1 host grant) .nil),
    WriterStop.contend p (bound p q held).owner peers,.reserve start.2.1 tool,rfl,?_,?_⟩
  · change l.used.length = 2
    rw [ticks]; change (_ :: q.first.used).length = 2
    rw [prior]; rfl
  · simp [pending,dispatched,middle,waiting,posted,initial,Goal.settle]

-- Unknown usage can instead lead to usageLimited, which is resumable.
-- Require the final amount to be known, not the cost or cache hit rate.
@[coder_level 3] theorem terminal {d l} (held : Reachable (system p q) (d,.held l))
    {n} (known : q.turn.receipt.amount = some n) :
    (final p q l).goal.status = .complete ∨ (final p q l).goal.status = .budgetLimited := by
  have active : (pending p q l).goal.status = .active := (bound p q held).launch.2.2.2.2.1
  have tool : q.turn.receipt.update = .complete := ((safe p q).reachable held).2.2.2.2
  unfold final posted
  simp [Goal.settle,active,known,tool]

@[coder_level 2] theorem no_send (s : GoalResume.Saved)
    (endState : s.state.goal.status = .complete ∨ s.state.goal.status = .budgetLimited)
    (c : Config) (graph : Bool) (model : Nat) (r : Receipt) :
    ticket c (GoalResume.reset c s) = none ∧ nativeTicket c (GoalResume.reset c s) = none ∧
    GoalResume.submit c graph s model r = s := by
  have inactive : (GoalResume.reset c s).goal.status ≠ .active := by
    rcases endState with h|h <;> simp [GoalResume.reset,Goal.resume,h]
  have no := blocked c _ (.inr (.inr (.inr (.inl inactive))))
  exact ⟨no,by simp [nativeTicket,SigilGoal.allowed,inactive],by rw [GoalResume.submit_eq,no]⟩

@[coder_level 1] def key (t : Refresh.State) (peer : Nat) : Lease.Key :=
  ⟨peer,t.lock.core.epoch + 1⟩

@[coder_level 1] def reload (t : Refresh.State) (peer : Nat) :=
  Refresh.updated (Refresh.claimed p.fd t (key t peer)) (key t peer) .reloaded

@[coder_level 3] theorem retry {d l t} (held : Reachable (system p q) (d,.held l))
    {n} (known : q.turn.receipt.amount = some n)
    (saved : PublishPair.Submit p q (d,.done l) q.key (PublishPair.image p q l) true t)
    (peer : Nat) (other : peer ≠ q.key.process) (x : Refresh.Checks)
    (ok : x.sessionAndDirs ∧ x.config) (changeSeen : x.revision = some false)
    (compatible : Refresh.reload x = .reloaded) :
    let k := key t peer
    let u := reload p t peer
    (t.localView peer) = d.localView peer ∧
    Refresh.Trace p.fd p.cfg (Bridge.seed p) t
      [.reclaim peer (.path p.fd) (.lease (.acquired k)),.refresh k x .reloaded] u ∧
    Refresh.Valid p.fd p.cfg u ∧ u.gate = .ready k ∧ k ≠ q.key ∧
    (u.localView peer).saved = snapshot p q l ∧
    (∀ c graph model r, GoalResume.submit c graph (u.localView peer).saved model r = snapshot p q l) ∧
    Refresh.Step p.fd p.cfg u (.release k) (Refresh.close u (snapshot p q l)) := by
  intro k u
  have done := Reachable.next held (finish p q held).1
  obtain ⟨valid,retired,disk,_,peerView,_⟩ := PublishPair.published p q done saved
  change t.lock.core.disk = snapshot p q l at disk
  let w := Refresh.claimed p.fd t k
  have take : Refresh.Step p.fd p.cfg t (.reclaim peer (.path p.fd) (.lease (.acquired k))) w :=
    .take peer retired.2.1
  have test : Refresh.check (w.localView k.process).force x = .reloaded :=
    (Refresh.changed _ x ok changeSeen).trans compatible
  have hit : Refresh.Step p.fd p.cfg w (.refresh k x .reloaded) u := by
    have coh : Refresh.Coherent w k (Refresh.check (w.localView k.process).force x) := by
      intro live; rw [test] at live; cases live
    have edge := Refresh.Step.refresh (fd := p.fd) (c := p.cfg) (s := w) (k := k) x rfl coh
    rwa [test] at edge
  have stable := Refresh.safe p.fd p.cfg (Bridge.seed p)
  have v := (stable.transition _ _ _ (stable.transition _ _ _ valid take).2 hit).2
  have view : (u.localView peer).saved = snapshot p q l := by
    simp [u,reload,Refresh.updated,Refresh.State.put,key,Refresh.claimed,disk]
  refine ⟨peerView peer other,.cons take (.cons hit .nil),v,rfl,
    fun eq => other (congrArg Lease.Key.process eq),view,?_,?_⟩
  · rw [view]; intro c graph model r
    exact (no_send _ (terminal p q held known) c graph model r).2.2
  · rw [← disk]; exact .release ⟨k,t.lock.core.disk⟩ rfl

-- The same visit may carry a completion request without a usable meter.
-- Neither a successful tool call nor an inactive status alone bans resume.
@[coder_level 4] theorem unknown (graph : Bool) :
    let a := Example.profile graph
    let r := {Mixed.finalReply with output := none}
    let b := {Example.plan with turn := {Example.plan.turn with receipt := r}}
    ∃ d l, Reachable (system a b) (d,.held l) ∧
      let i := PublishPair.image a b l
      PublishPair.Submit a b (d,.done l) b.key i true (PublishPair.close d b.key i) ∧
      i.saved.state.goal.status = .usageLimited ∧ i.saved.state.goal.used = 27 ∧
      (ticket a.cfg (GoalResume.reset a.cfg i.saved)).isSome := by
  intro a r b
  obtain ⟨d,start⟩ := acquire a b rfl rfl
  have host : Turns.Delivered a.cfg (middle a b) b.turn := Turns.enabled Mixed.cfg Mixed.progress 17 r rfl
  obtain ⟨l,_,held,_⟩ := hold a b start rfl host rfl
  have done := Reachable.next held (finish a b held).1
  exact ⟨d,l,held,(PublishPair.decide_save a b done _ _).2.1.mpr ⟨rfl,l,rfl,rfl⟩,rfl,rfl,rfl⟩

@[coder_level 4] theorem witness (graph : Bool) :
    let a := Example.profile graph
    let b := Example.plan
    let l : Sigil.Ledger := ⟨1,[Mixed.second,Mixed.first]⟩
    ∃ d t, Reachable (system a b) (d,.held l) ∧
      Refresh.Trace a.fd a.cfg (Bridge.seed a) d [WriterStop.busy 9] d ∧
      PublishPair.Submit a b (d,.done l) b.key (PublishPair.image a b l) true t ∧
      let k := key t 9
      let u := reload a t 9
      let s := (u.localView 9).saved
      Refresh.Trace a.fd a.cfg (Bridge.seed a) t [.reclaim 9 (.path a.fd) (.lease (.acquired k)),
        .refresh k {revision := some false} .reloaded] u ∧
      s.state.goal.used = 55 ∧ s.state.goal.status = .complete ∧ s.state.bill.calls = 2 ∧
      (∀ c model r, GoalResume.submit c graph s model r = s) ∧
      Refresh.Step a.fd a.cfg u (.release k) (Refresh.close u s) := by
  intro a b l
  obtain ⟨d,_,_,held,_⟩ := Example.witness graph
  have done := Reachable.next held (finish a b held).1
  have hit := (PublishPair.decide_save a b done b.key (PublishPair.image a b l)).2.1.mpr ⟨rfl,l,rfl,rfl⟩
  obtain ⟨_,trace,_,_,_,view,deny,release⟩ := retry a b held (n := 28) rfl hit 9 (by decide)
    {revision := some false} ⟨rfl,rfl⟩ rfl rfl
  refine ⟨d,_,held,((contend a b held [9]).2.1 d).mpr rfl,hit,trace,?_⟩
  rw [view] at deny ⊢
  exact ⟨rfl,rfl,rfl,fun c model r => deny c graph model r,release⟩

end Coder.System.RetryPair
