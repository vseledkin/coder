import Coder.System.WriterGate

/-! A single source for the presence latch and the sampled inbox. No
consumer dequeues plain input before this decision. A screen edit is
withdrawable and is never also treated as a permanent enqueue. This
boundary is conditional on reaching the decision (not an assertion that
an earlier cancellation would let FinishView succeed). -/
namespace Coder.System.InputSource
open WriterGate SecondWriter PendingInputs Sample

@[coder_level 0] inductive Event where
  | line (id : Nat) | withdraw (index : Nat) | poll | cancel

@[coder_level 1] def start (screen : Bool) : Inputs :=
  ⟨[],if screen then .screen [] else .plain [] [],[]⟩

@[coder_level 1] def update (i : Inputs) : Event → Inputs
  | .line id => {i with
      changes := i.changes ++ [.arrive id]
      latched := if visible i.inbox then i.latched else i.latched ++ [.enqueue]}
  | .withdraw n => {i with changes := i.changes ++ [.withdrawn n]}
  | .poll => {i with changes := i.changes ++ [.sample]}
  | .cancel => {i with latched := i.latched ++ [.cancel]}

@[coder_invariant, coder_level 2] def Valid (i : Inputs) :=
  Input.enqueue ∈ i.latched → visible i.inbox = false ∧ lines i ≠ []

@[coder_level 2] theorem preserve {i : Inputs} (ok : Valid i) (x : Event) : Valid (update i x) := by
  intro h
  cases x with
  | line id =>
    cases v : visible i.inbox with
    | true => simp [update,v] at h; exact False.elim (by simpa [v] using (ok h).1)
    | false => exact ⟨v,by simp [lines,update,Sample.update]⟩
  | withdraw n =>
    obtain ⟨source,nonempty⟩ := ok h
    exact ⟨source,by simpa [lines,update,Sample.update,source] using nonempty⟩
  | poll => exact ⟨(ok h).1,by simpa [lines,update,Sample.update] using (ok h).2⟩
  | cancel => simp [update] at h; exact ok h

@[coder_level 2] theorem history (screen : Bool) (es : List Event) :
    let i := es.foldl update (start screen)
    let q := i.changes.foldl Sample.apply i.inbox
    Valid i ∧ visible q = screen ∧ contents q = lines i ∧
    (contents q = [] → Input.enqueue ∉ i.latched) := by
  intro i q
  have loop (j : Inputs) (ok : Valid j) (v : visible j.inbox = screen) :
      Valid (es.foldl update j) ∧ visible (es.foldl update j).inbox = screen := by
    clear i q
    induction es generalizing j with
    | nil => exact ⟨ok,v⟩
    | cons e es ih => exact ih _ (preserve ok e) (by cases e <;> exact v)
  have inv : Valid i ∧ visible i.inbox = screen :=
    loop (start screen) (by simp [Valid,start]) (by cases screen <;> rfl)
  obtain ⟨v,h,_⟩ := Sample.history i.inbox i.changes
  exact ⟨inv.1,v.trans inv.2,h,fun empty mem => (inv.1 mem).2 (h.symm.trans empty)⟩

variable (p : Bridge.Profile) (q : Plan)

@[coder_level 2] def posted (i : Inputs) :=
  Session.posted p.cfg (latched (waiting p q) i.latched) q.text

@[coder_level 3] theorem choice {d} (launch : Launch p q d) (screen graph : Bool) (es : List Event) :
    let i := es.foldl update (start screen)
    let box := i.changes.foldl Sample.apply i.inbox
    let s := posted p q i
    let out := Decision.choose p.cfg graph s box
    Outcome p.cfg (Session.initial p.cfg) (one p) i.latched q.text s ∧
    contents (Decision.remaining box out) = lines i ∧
    (out = .saved ↔ (result p q i).2 = .delivered) ∧
    (out = .saved ↔ (Session.nativeTicket p.cfg (observed p q i)).isSome = true) ∧
    (out ≠ .saved → ∀ v actions t,
      Execution (Delivery.host p.cfg ⟨observed p q i,v⟩) Delivery.records .pending actions t →
      (.ask,.sent) ∉ actions) := by
  intro i box s out
  have init : Reachable (Session.machine p.cfg) (Session.initial p.cfg) := .start ⟨rfl,p.admissible⟩
  have first : Session.step p.cfg (Session.initial p.cfg) (.send (one p)) = some (waiting p q) := by
    simp [Session.step,one,launch.2.2,SecondWriter.waiting]
  have done : Outcome p.cfg (Session.initial p.cfg) (one p) i.latched q.text s :=
    (settlement p.cfg init first i.latched q.text).2
  obtain ⟨_,_,linesEq,no⟩ := history screen es
  have coherent : contents box = [] → s.queued = false := by
    intro empty
    rw [done.queued,decide_eq_false (no empty)]
  have same : out = .saved ↔ (Session.nativeTicket p.cfg (observed p q i)).isSome = true := by
    have h := Decision.grants p.cfg graph (done.settled q.turn.view) box coherent
    have ready := (Sample.settled p.cfg (done.settled q.turn.view) box).1
    rw [Admission.common_grant _ ready.1,Session.native_agrees _ ready.1] at h
    exact h
  exact ⟨done,(Decision.intact box out).trans linesEq,
    same.trans (test p q launch i).2.2.2.1.symm,same,
    fun stop v actions t path mem => stop ((Decision.exact_callback p.cfg graph
      (done.settled v) box coherent).mpr ⟨actions,t,path,mem⟩)⟩

-- The same sample drives the independent controller decision and writer.
-- A saved reminder with no fresh scope, or the wrong order, is not a send.
@[coder_level 3] theorem admission (a : PairAuthority.Scope) {d xs b}
    (pre : Reachable (PairAuthority.system p q a) ⟨(d,.paid),xs,b⟩)
    (screen graph : Bool) (es : List Event) :
    let i := es.foldl update (start screen)
    let box := i.changes.foldl Sample.apply i.inbox
    let out := Decision.choose p.cfg graph (posted p q i) box
    (∃ l, Send p q a d xs b i l) ↔ out = .saved ∧ b = true ∧
      (∀ x ∈ xs, x = some a) ∧ q.turn.events = Delivery.success p.cfg ⟨middle p q,a.view⟩ := by
  intro i box out
  have launch : Launch p q d := ((PairAuthority.safe p q a).reachable pre).2.1.1
  rw [WriterGate.criterion p q a pre]
  have yes := (choice p q launch screen graph es).2.2.1.trans (test p q launch i).2.2.1
  exact ⟨fun ⟨h,ok,path,guard⟩ => ⟨yes.mpr guard,h,ok,path⟩,
    fun ⟨guard,h,ok,path⟩ => ⟨h,ok,path,yes.mp guard⟩⟩

namespace Controls
open PairAuthority.Controls (profile plan)

@[coder_level 0] def edits : List Event := [.line 31,.poll,.withdraw 0]

@[coder_level 1] def outcome (screen graph : Bool) (es : List Event) :=
  let i := es.foldl update (start screen)
  Decision.choose profile.cfg graph (posted profile plan i) (i.changes.foldl Sample.apply i.inbox)

-- Dropping the plain pending item but retaining the signal gives a false
-- positive at the decision. Permanently latching the withdrawn screen line
-- gives a false negative at the private handle. Neither source is reachable.
@[coder_level 4] theorem distinguish (graph : Bool) :
    let screen := edits.foldl update (start true)
    let plain := edits.foldl update (start false)
    let forged := {screen with latched := plain.latched}
    Valid screen ∧ Valid plain ∧ ¬Valid forged ∧
    outcome true graph edits = .saved ∧ outcome false graph edits = .queued ∧
    outcome true graph [.line 31] = .queued ∧ outcome false graph [] = .saved ∧
    outcome true graph (edits ++ [.cancel]) = .cancelled ∧
    Decision.choose profile.cfg graph (posted profile plan forged) (.plain [] []) = .saved ∧
    (result profile plan forged).2 ≠ .delivered ∧
    (result profile plan screen).2 = .delivered ∧ (result profile plan plain).2 ≠ .delivered := by
  intro screen plain forged
  refine ⟨(history true edits).1,(history false edits).1,fun h => ?_,?_⟩
  · exact Bool.false_ne_true (h (by decide)).1.symm
  · cases graph <;> decide +kernel

end Controls
end Coder.System.InputSource
