import Coder.System.HandlePath
import Coder.System.Veto

/-! The logical writer requires an actual authorized edge; a successful
private prefix alone establishes neither lease authority nor dispatch.
The queue sample is stable from the decision to this graph cut. -/
namespace Coder.System.PrivateGate
open Session Handles HandlePath SecondWriter WriterGate

variable (p : Bridge.Profile) (q : Plan) (a : PairAuthority.Scope) {d xs b}

@[coder_level 3] theorem coupled
    (pre : Reachable (PairAuthority.system p q a) ⟨(d,.paid),xs,b⟩)
    (screen graph : Bool) (events : List InputSource.Event) :
    let i := events.foldl InputSource.update (InputSource.start screen)
    let box := i.changes.foldl Sample.apply i.inbox
    let out := Decision.choose p.cfg graph (InputSource.posted p q i) box
    let s := observed p q i
    let f := expected p.cfg.limit 0
    let g := expected p.cfg.limit 1
    let path := fun l => Run p.cfg s (.final f.host) (script p.cfg s 0)
      (.sent (Handles.pending p.cfg.limit 1) g.ask.value (some (dispatched s l)))
    Handles.start p.cfg.limit = some f ∧ Aligned p.cfg s 0 f ∧
    (out = .saved ↔ ∃ l, path l) ∧
    (∀ l, Send p q a d xs b i l ↔ path l ∧ b = true ∧
      (∀ x ∈ xs, x = some a) ∧ q.turn.events = Delivery.success p.cfg ⟨middle p q,a.view⟩) ∧
    (∀ es x, Run p.cfg s (.final f.host) es x →
      es <+: script p.cfg s 0 ∧ (es ≠ [] → ∀ y, ¬ Run p.cfg s x (script p.cfg s 0) y)) := by
  intro i box out s f g path
  have launch : Launch p q d := ((PairAuthority.safe p q a).reachable pre).2.1.1
  obtain ⟨post,_,_,native,_⟩ := InputSource.choice p q launch screen graph events
  obtain ⟨settled,_,bill,_⟩ := Sample.settled p.cfg (post.settled 0) box
  have align : Aligned p.cfg s 0 f := ⟨settled,congrArg Accounting.Ledger.calls bill |>.trans post.calls,rfl⟩
  have exactPath (l) : path l ↔ ticket p.cfg s = some l := possible align l
  have criterion : out = .saved ↔ ∃ l, path l := by
    have nativeEq : ticket p.cfg s = nativeTicket p.cfg s := native_agrees p.cfg settled.1
    simp only [exactPath, ← Option.isSome_iff_exists]
    exact native.trans (by rw [nativeEq])
  have permit := InputSource.admission p q a pre screen graph events
  refine ⟨(test p q launch i).1,align,criterion,fun l => ?_,fun _ _ h =>
    ⟨(single align h).1,no_reset align h⟩⟩
  constructor
  · intro hit
    exact ⟨(exactPath l).mpr (WriterGate.send p q a pre hit).2.2.1,(permit.mp ⟨l,hit⟩).2⟩
  · rintro ⟨run,rest⟩
    obtain ⟨m,hit⟩ := permit.mpr ⟨criterion.mpr ⟨l,run⟩,rest⟩
    have eq := Option.some.inj ((WriterGate.send p q a pre hit).2.2.1.symm.trans ((exactPath l).mp run))
    exact eq ▸ hit

@[coder_level 4] theorem vetoed :
    let s := Veto.nextPost.state
    let f := expected Veto.cfg.limit 1
    let h := {f.host with pendingView := none, delivery := none}
    let endNode := Node.halt h (.queue .fault)
    Run Veto.cfg s (.final f.host) [.finish f.turn.value f.context.value] endNode ∧
      (∀ es x, Run Veto.cfg s endNode es x → es = [] ∧ x = endNode) ∧
      (∀ y, ¬ Run Veto.cfg s (.final f.host) (script Veto.cfg s 1) y) := by
  intro s f h endNode
  obtain ⟨_,_,_,_,a,_,_,_,_,failed,_,off,_⟩ := Veto.witness
  obtain ⟨sealedView,closed,_⟩ := Handles.decision a
  have fault := Option.some.inj (closed.symm.trans failed)
  refine ⟨.cons (.finish sealedView) (.cons (.deny fault (by decide)) .nil),
    fun _ _ => terminal rfl,?_⟩
  intro y run
  have sent : (.ask,.sent) ∈ (script Veto.cfg s 1).filterMap (emit Veto.cfg 1) := by simp [script,emit]
  obtain ⟨_,_,_,_,l,grant,_⟩ := (single a run).2.2.2 sent
  rw [off] at grant
  contradiction

end Coder.System.PrivateGate
