import Coder.System.PendingInputs
import Coder.Draft

namespace Coder.System.PendingInputs
open Session

-- A single queued text draft in a live editor. An ordinary follow-up is
-- projected only when the user input is accepted for a separate turn.
@[coder_level 1] structure Handoff where
  editor : List Draft.Part
  ordinary : List Draft.Part

@[coder_level 1] def routeDraft (u : State) (parts : List Draft.Part) : Handoff :=
  let capture := Draft.enter true parts
  if u.cancelled || !u.queued then ⟨Draft.restore capture,[]⟩
  else ⟨capture.draft,capture.queued⟩

@[coder_level 1] theorem retainedDraft (u : State) (parts : List Draft.Part) :
    let h := routeDraft u parts
    h.editor ++ h.ordinary = parts ∧ (h.editor = [] ∨ h.ordinary = []) ∧
    h.ordinary.any Draft.image = false ∧
    (u.cancelled = true → h.editor = parts ∧ h.ordinary = []) := by
  cases hc : u.cancelled <;> cases hq : u.queued <;>
    simp [routeDraft,hc,hq,Draft.restore_exact,Draft.queue_text_only]
  cases hi : parts.any Draft.image <;> simp [Draft.enter,hi]

-- This applies after any matching normalized post. It does not require a
-- finalized tool-free reply in order to block a further goal dispatch.
theorem queue_handoff (c : Config) {s u : State} {id : Sigil.Visit} {r : Receipt}
    {xs : List Input} (h : Outcome c s id xs r u) (queue : .enqueue ∈ xs)
    (parts : List Draft.Part) (text : parts.any Draft.image = false) :
    let handoff := routeDraft u parts
    Blocked c u ∧ u.bill = Accounting.record s.bill r.call ∧
    (if .cancel ∈ xs then handoff.editor = parts ∧ handoff.ordinary = []
      else handoff.editor = [] ∧ handoff.ordinary = parts) := by
  refine ⟨h.denied (List.ne_nil_of_mem queue),h.ledger,?_⟩
  simp only [routeDraft,h.queued,h.cancelled,queue,decide_true]
  split <;> rename_i cancel <;> simp [cancel,Draft.enter,text,Draft.restore]

-- Goal and session totals intentionally diverge after the handoff. A
-- separately submitted ordinary turn adds to the session ledger only.
@[coder_level 1] def ordinary (u : State) (out : Handoff) (reply : Receipt) : State :=
  if out.ordinary.isEmpty then u
  else {u with bill := Accounting.record u.bill reply.call}

theorem parked (u : State) (parts : List Draft.Part) (reply : Receipt) :
    let s := ordinary u (routeDraft u parts) reply
    s.goal = u.goal ∧ (u.cancelled = true → s = u) ∧
    (s.bill = u.bill ∨ s.bill = Accounting.record u.bill reply.call) := by
  have cancel := (retainedDraft u parts).2.2.2
  unfold ordinary; split
  · exact ⟨rfl,fun _ => rfl,.inl rfl⟩
  · rename_i present
    exact ⟨rfl,fun stop => False.elim (present (by simp [(cancel stop).2])),.inr rfl⟩

end Coder.System.PendingInputs
