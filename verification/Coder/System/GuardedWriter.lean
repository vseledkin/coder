import Coder.System.AuthorityCases
import Coder.System.LeaseLoss
import Coder.System.OwnerTrail

/-! The writer projection by itself allows local goal edits while unlocked.
The connection projection contains preloaded items, not this writer's new
journal. The terminal driver must check both before forwarding events. Here
we reject initial setup while work is pending or after even one posting;
we do not pretend the connection model contains the new wire transcript. -/
namespace Coder.System.Authority.Driver
open Ownership

@[coder_level 2] def admit (c : Context) (s : Joint) : Event → Bool
  | .work (.edit _) _ => held c s.env
  | .choose .terminal (.switch a) _ =>
    a.consent != .initial || (s.writer.outstanding.isNone && s.writer.journal.isEmpty)
  | _ => true

@[coder_level 3] def Extra (c : Context) (s : Joint) : Event → Prop
  | .work (.edit _) _ => s.env.lock.core.held.map Lease.Writer.key = some c.owner.lease
  | .choose .terminal (.switch a) _ =>
    (Connection.step s.env.route a).route.identity ≠ s.env.route.route.identity →
      s.writer.journal ≠ [] ∨ s.writer.outstanding ≠ none ∨ s.env.route.items ≠ [] →
      a.ready = true ∧ a.valid = true ∧ (a.consent = .confirmed ∨ a.consent = .explicitResume)
  | _ => True

@[coder_level 3] def machine (c : Context) (seed : GoalResume.Saved) : Machine Joint Event where
  init := (system c seed).init
  valid := Valid c
  step s e t := admit c s e = true ∧ Step c s e t
  permitted s e := Extra c s e ∧ Effects c s e

@[coder_level 3] def view (c : Context) (seed : GoalResume.Saved) :
    Projection (machine c seed) (system c seed) where
  state := id
  event := some
  start := fun _ h => h
  simulate := fun _ _ _ h => h.2

variable {c : Context} {seed : GoalResume.Saved} {s t : Joint} {ev : Event}

@[coder_level 3] theorem guard (ok : Valid c s) (hit : admit c s ev = true) : Extra c s ev := by
  cases ev with
  | choose o a r =>
    cases o <;> cases a <;> try trivial
    rename_i att
    intro moved used
    by_cases items : s.env.route.items = []
    · simp only [admit,Bool.or_eq_true,bne_iff_ne,Bool.and_eq_true,Option.isNone_iff_eq_none,
        List.isEmpty_iff] at hit
      have ne : att.consent ≠ .initial := hit.resolve_right (fun h => by simp [items,h.1,h.2] at used)
      unfold Connection.step at moved
      split at moved
      · rename_i test
        cases eq : att.consent <;> simp [eq,Connection.authorized] at test ne ⊢ <;> first | exact test | exact test.1
      · contradiction
    · exact Connection.requires_consent _ _ items moved
  | work a b =>
    cases a <;> try trivial
    simp only [admit,held,beq_iff_eq,ok.2.1.2] at hit
    simp only [Extra]
    cases k : s.env.lock.core.held <;> simp_all
  | _ => trivial

@[coder_level 3] theorem safe (c : Context) (seed : GoalResume.Saved) : Safe (machine c seed) where
  initial := (Authority.safe c seed).initial
  transition s e t ok h := by
    obtain ⟨effects,valid⟩ := (Authority.safe c seed).transition s e t ok h.2
    exact ⟨⟨guard ok h.1,effects⟩,valid⟩

-- Even across lease loss, menu updates and rejected proposals, a nonempty
-- journal cannot become fresh again under this selection.
@[coder_level 3] theorem paid_suffix {xs : List Event} (reach : Reachable (machine c seed) s)
    (run : Execution (machine c seed) (fun e => [e]) s xs t) (paid : s.writer.journal ≠ []) :
    t.writer.journal ≠ [] ∧ ∀ a : Connection.Attempt, a.consent = .initial →
      ∀ r, admit c t (.choose .terminal (.switch a) r) = false := by
  have path := ((view c seed).compose (writerView c seed)).history run
  have initial := ((view c seed).compose (writerView c seed)).reachable reach
  suffices aux : ∀ {s t : State} {ys}, Reachable (Ownership.machine (selection c)) s →
      Execution (Ownership.machine (selection c)) (fun e => [e]) s ys t →
      s.journal ≠ [] → t.journal ≠ [] by
    have ne : t.writer.journal ≠ [] := aux initial path paid
    exact ⟨ne,fun a first r => by simp [admit,first,ne]⟩
  intro u v ys start history
  induction history with
  | nil => exact id
  | @cons x a y rest z step _ ih =>
    intro ne
    apply ih (.next start step)
    have ok := (Ownership.safe _).reachable start
    change _ ∧ y = next x a.1 at step
    rw [step.2]
    cases h : attempt x a.1 with
    | none => simpa [next,h] using ne
    | some w => simp [next,h,(OwnerTrail.step ok h).1,ne]

end Coder.System.Authority.Driver

namespace Coder.System.Authority.Driver
open Cases

@[coder_level 4] theorem challenge :
    Step ctx start (.work begin true) (act start begin) ∧
    admit ctx start (.work begin true) = false ∧
    let returned := act flight (.response x (.paid answer))
    let settled := act returned .settle
    let changeRoute := fun v => Choice.switch ⟨⟨37,.responses,2,false⟩,v,true,true⟩
    let request := fun v => Event.choose .terminal (changeRoute v) (some (some (37,false)))
    let dest := fun v => consent ctx settled .terminal (changeRoute v)
    Reachable (machine ctx disk) settled ∧ settled.writer.journal = [answer] ∧
    Step ctx settled (request .initial) (dest .initial) ∧ (dest .initial).env.route.route.identity = 37 ∧
    admit ctx settled (request .initial) = false ∧
    (machine ctx disk).step settled (request .confirmed) (dest .confirmed) ∧
    (dest .confirmed).env.shell.active = false ∧ (dest .confirmed).writer.journal = [answer] := by
  refine ⟨⟨trivial,rfl,rfl⟩,rfl,?_⟩
  intro returned settled changeRoute request dest
  refine ⟨?_,rfl,rfl,rfl,rfl,⟨rfl,rfl⟩,rfl,rfl⟩
  have path : Execution (machine ctx disk) (fun e => [e]) start [
      .lock (.reclaim 8 (.path ctx.owner.descriptor)) (.lease (.acquired ctx.owner.lease)) (some none),
      .choose .terminal (.trust true) (some (some (31,false))),
      .choose .terminal (.shell true true) (some (some (31,true))),
      .inspect g true,.work begin true,.work (.reserve none q) true,.work (.send x) true,
      .work (.response x (.paid answer)) true,.work .settle true] settled := by
    refine .cons (t := locked) ⟨rfl,rfl,rfl⟩ ?_
    refine .cons (t := trusted) ⟨rfl,rfl⟩ ?_
    refine .cons (t := enabled) ⟨rfl,rfl⟩ ?_
    refine .cons (t := enabled) ⟨rfl,rfl,rfl⟩ ?_
    refine .cons (t := act enabled begin) ⟨rfl,trivial,rfl,rfl⟩ ?_
    refine .cons (t := pending) ⟨rfl,trivial,rfl,rfl⟩ ?_
    refine .cons (t := flight) ⟨rfl,Cases.split.2.1⟩ ?_
    refine .cons (t := returned) ⟨rfl,trivial,rfl,rfl⟩ ?_
    exact .cons (t := settled) ⟨rfl,trivial,rfl,rfl⟩ .nil
  exact path.reachable (.start init)

end Coder.System.Authority.Driver
