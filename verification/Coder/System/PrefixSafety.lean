import Coder.System.GoalEntry

/-! One projected paid answer. The singleton command is sourced from that
same answer. Ownership's logical reservation precedes send; the host's
Reserve guards a *reply*. Even a late host refusal must reconcile the
retained debt. No OS process, durable acknowledgment or remote billing
follows from this projection. -/
namespace Coder.System.Authority.BoundRequest
open EnrolledWriter (ctx)
open BorrowTrace (Run boot)
open TerminalRecheck (validate Matches)

variable (j : Job)

@[coder_level 3] theorem source {p : Probe} {r : TerminalRecheck.Result}
    (seen : observe j p = .response r) :
    let c := ctx j.profile
    let g := right j
    Run j.profile (.fresh,boot j.profile) (history j) (.busy j.inputs,closed j) ∧
    WorkChain.Posting (start j) g (edit j) (request j) (wire j) (paid j) ∧
    Synced j ∧ Enroll.Provenance j.profile.host j.inputs (debt j).env ∧
    (debt j).env.shell.active ∧ false ∉ j.frames ∧
    Current c (start j) g ∧ Current c (WorkChain.s1 (start j) (edit j)) g ∧
    Current c (book j) g ∧ Current c (sentAt j) g ∧ Current c (debt j) g ∧
    (debt j).writer.selection = sel j ∧
    ∀ x ∈ checks p, Aligned j x := by
  obtain ⟨_,_,ok,_⟩ := (response j p r).mp seen
  obtain ⟨first,origin,on,clean,_⟩ := offered j ok
  obtain ⟨run,reach,_⟩ := execute j
  obtain ⟨now,env,selection⟩ := BorrowTrace.current j.profile reach
  have chainOk := (chain j).1
  exact ⟨run,WorkChain.posting chainOk,sync j,env.symm ▸ origin,env.symm ▸ on,clean,first,
    chainOk.cut1.current,chainOk.cut2.current,chainOk.cut3.current,now,selection,
    (through j seen).2.2.2.1⟩

@[coder_level 3] theorem atGate {p : Probe} (seen : observe j p = .response .spawnGate) :
    let a := paid j
    let x := p.reply
    (posted j).goal.status = .active ∧
    (∀ y ∈ checks p ++ [x.reserve,x.perform], Aligned j y) ∧
    Matches (origin j) x.before ∧ Matches (origin j) x.final ∧ x.stop = .clear ∧
    (debt j).writer.outstanding = some {question := request j,channel := .due a} ∧
    (debt j).writer.journal = [] ∧ (closed j).writer.journal = [a] ∧
    ∃ k : Fin a.tools.length, a.tools.get k = (turn j).id ∧
      Ownership.slot a k = ⟨wire j,a.stamp,0⟩ ∧ (∀ i, i = k) ∧
      ∀ z ∈ (closed j).writer.journal, ∀ i : Fin z.tools.length,
        Ownership.slot z i = Ownership.slot a k → z = a ∧ i.val = 0 ∧ z.tools.get i = (turn j).id := by
  obtain ⟨_,_,_,hit⟩ := (response j p _).mp seen
  obtain ⟨_,r,e,_,go,poll,b,f⟩ := (TerminalRecheck.gate_iff _ _ _).mp hit
  have provenance := source j seen
  have posting := provenance.2.1
  rw [preview j] at go
  refine ⟨go,?_,b,f,poll,posting.due,posting.before,posting.journal,
    (WorkChain.single (chain j).1 (cmd := j.id) rfl).2⟩
  intro y mem
  rcases List.mem_append.mp mem with early|late
  · exact (through j seen).2.2.2.1 y early
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at late
    rcases late with rfl|rfl
    · exact aligned j _ r
    · exact aligned j _ e

-- The coarse persisted image admits fewer changes than the fine guard.
-- A retained pending tail posts on modeled reopen, not at Perform failure.
@[coder_level 3] theorem reconcile {p : Probe} {r : TerminalRecheck.Result}
    (seen : observe j p = .response r)
    (reserved : validate (origin j) p.reply.reserve) (fixed : LaunchBridge.Stable (origin j) p.reply)
    (room : (posted j).goal.status = .active) :
    let d := LaunchBridge.disk (origin j) (turn j) p.reply (paid j).stamp
    let u := LaunchWindow.reopen d
    (d.pending.isSome ↔ (TerminalRecheck.effects r).tail = .retained) ∧
    (LaunchWindow.Mark.effect j.id ∈ u.audit ↔ r = .spawnGate) ∧
    u.bill.last = some (paid j).stamp ∧ u.bill.entries = 1 ∧
    u.ledger = (closed j).writer.goal.meter.bill ∧ u.ledger = (posted j).bill ∧
    u.audit = d.audit ∧ u.tail = d.tail ∧ LaunchWindow.reopen u = u := by
  have a := (through j seen).2.2.2.2
  have hit := (response j p r).mp seen |>.2.2.2
  rw [← preview j] at room
  obtain ⟨tail,mark,last,one,ledger,rest⟩ := LaunchBridge.square a reserved fixed rfl room (paid j).stamp
  have align := sync j
  obtain ⟨_,_,_,_,_,_,_,_,_,bill,_⟩ := align
  rw [hit] at tail mark
  exact ⟨tail,mark,last,one,ledger.trans bill.symm,ledger,rest⟩

end Coder.System.Authority.BoundRequest
