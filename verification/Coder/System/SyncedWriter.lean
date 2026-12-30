import Coder.System.BoundRequest
import Coder.System.WorkChain

/-! A synchronization on actual cuts, not just matching total charges.
The writer steps are a projection that omits intervening tool actions.
A successful paid return is the input here, not a consequence of permission. -/
namespace Coder.System.Authority.BoundRequest
open WorkChain (s1 s2 s3 s4 s5)
open EnrolledWriter (ctx joint)

variable (j : Job)
@[coder_level 3] def start := joint j.profile j.inputs
@[coder_level 3] def book := s2 (start j) (edit j) (request j)
@[coder_level 3] def sentAt := s3 (start j) (edit j) (request j) (wire j)
@[coder_level 3] def debt := s4 (start j) (edit j) (request j) (wire j) (paid j)
@[coder_level 3] def closed := s5 (start j) (edit j) (request j) (wire j) (paid j)
@[coder_level 2] def posted := Session.posted j.profile.cfg (turn j).state j.receipt

@[coder_level 3] theorem advance {s : Joint} {w u : State} {a : Ownership.Action}
    (same : s.writer = w) (step : Ownership.attempt w a = some u) :
    (Ownership.attempt s.writer a).isSome = true ∧ (WorkChain.move s a).writer = u := by
  simp [WorkChain.move,Ownership.next,same,step]

@[coder_level 3] theorem chain :
    WorkChain.Chain (ctx j.profile) (start j) (right j) (edit j) (request j) (wire j) (paid j) ∧
    (book j).writer = WriterTurn.reserved (sel j) j.text j.budget (request j) ∧
    (sentAt j).writer = WriterTurn.flight (sel j) j.text j.budget (wire j) ∧
    (debt j).writer = WriterTurn.due (sel j) j.text j.budget (paid j) ∧
    (closed j).writer = WriterTurn.done (sel j) j.text j.budget (paid j) := by
  obtain ⟨a,b,c,d,e⟩ := WriterTurn.steps (enabled j) j.ok j.pos j.small j.profile.cfg.run
    j.channel j.receipt j.stamp j.id
  have root : (start j).writer = Ownership.initial (sel j) := rfl
  obtain ⟨a1,h1⟩ := advance root a
  obtain ⟨a2,h2⟩ := advance h1 b
  obtain ⟨a3,h3⟩ := advance h2 c
  obtain ⟨a4,h4⟩ := advance h3 d
  obtain ⟨a5,h5⟩ := advance h4 e
  exact ⟨WorkChain.chain (EnrolledWriter.valid j.profile j.inputs) rfl ⟨a1,a2,a3,a4,a5⟩,h2,h3,h4,h5⟩

@[coder_level 3, coder_invariant] def Synced : Prop :=
  let c := j.profile.cfg
  let p := (turn j).state
  let u := posted j
  let w := (closed j).writer
  Session.step c (Session.initial c) (.send (Session.fresh c (Session.initial c))) = some p ∧
  Reachable (Session.machine c) p ∧
  p.tickets.used = [⟨(request j).invocation,(request j).turn.owner,0,(request j).turn.turn⟩] ∧
  WriterTurn.Agrees c (book j).writer p ∧ WriterTurn.Agrees c (sentAt j).writer p ∧
  WriterTurn.Agrees c (debt j).writer p ∧
  Session.step c p (.post (Session.fresh c (Session.initial c)) (paid j).payload) = some u ∧
  Reachable (Session.machine c) u ∧ WriterTurn.Agrees c w u ∧
  w.goal.meter.bill = u.bill ∧ Lifecycle.used w.goal.localState = u.goal.used ∧
  w.journal = [paid j] ∧ u.bill.calls = 1 ∧ u.goal.used = j.receipt.amount.getD 0 ∧
  (∀ v r, Session.step c u (.post v r) = none)

@[coder_level 3] theorem sync : Synced j := by
  obtain ⟨_,b,f,d,z⟩ := chain j
  have cfg : j.profile.cfg = WriterTurn.cfg (sel j) j.text j.budget
      j.profile.host.request.limit j.profile.cfg.run := j.config
  obtain ⟨_,step,reach,_⟩ := WriterTurn.session (sel j) j.text j.pos (room j) j.profile.cfg.run
  have pay := (WriterTurn.returns _ j.receipt reach).1
  obtain ⟨_,finish,_,_,_,wb,wf,wd,wz,log,_,bill,_,units,amt,_,calls,_,no⟩ :=
    WriterTurn.joined (enabled j) j.ok j.pos j.small (room j) j.profile.cfg.run
      j.channel j.receipt j.stamp j.id
  have ticket := (WriterTurn.address (enabled j) j.text j.budget j.profile.host.request.limit
      j.profile.cfg.run j.channel j.receipt j.stamp j.id).2.2.2.2.2.2.1
  simp only [Synced,posted,turn,b,f,d,z]
  rw [cfg]
  exact ⟨step,reach,ticket,wb,wf,wd,pay,finish,wz,bill,units,log,calls,amt,no⟩

end Coder.System.Authority.BoundRequest
