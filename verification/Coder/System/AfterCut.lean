import Coder.System.PairRecovery
import Coder.System.RetryPair

/-! Admission on a new explicit command after the second reserved reply.
Recovering a debit is not by itself permission to send. -/
namespace Coder.System.AfterCut
open Session GoalResume SecondWriter

@[coder_level 2] theorem reset_ticket (c : Config) (s : Saved) :
    let u := reset c s
    nativeTicket c u = ticket c u ∧
    ((ticket c u).isSome = true ↔ s.state.pending = false ∧ 0 < c.limit ∧
      s.state.queued = false ∧ s.state.cancelled = false ∧
      Spending.policy c.cap (spent s.state) = .allow ∧ (Goal.resume s.state.goal).status = .active) := by
  intro u
  have eq : nativeTicket c u = ticket c u := by
    have zero : u.bill.calls = 0 := rfl
    simp only [ticket,nativeTicket,zero,↓reduceIte]
  refine ⟨eq,?_⟩
  constructor
  · intro sent
    obtain ⟨l,grant⟩ := Option.isSome_iff_exists.mp sent
    obtain ⟨_,_,idle,_,live,limit,free,on,price⟩ := (ticket_spec c u l grant).1
    exact ⟨idle,limit,free,on,price,live⟩
  · rintro ⟨idle,limit,free,on,price,live⟩
    have allow : SigilGoal.allowed u.goal (gate c u) = true := by
      change u.goal.status = .active at live
      change Spending.policy c.cap (spent u) = .allow at price
      change u.queued = false at free
      change u.cancelled = false at on
      change u.bill.calls < c.limit at limit
      simp [SigilGoal.allowed,gate,live,free,on,price,limit]
    have ready : u.pending = false := idle
    rw [← eq,nativeTicket,ready,ite_eq_right Bool.false_ne_true,ite_eq_left allow]
    apply Option.isSome_iff_exists.mpr
    refine ⟨⟨c.limit-1,[fresh c u]⟩,(Sigil.claim_iff ..).mpr ?_⟩
    exact ⟨by simp [Sigil.Ready],by simp [u,reset],Nat.sub_add_cancel limit,rfl⟩

variable (p : Bridge.Profile) (q : Plan)

-- No cap is assumed here. Admission uses the recovered lifetime price,
-- and the cut determines only whether the completion request survived.
@[coder_level 3] theorem gate_after {d l} (held : Reachable (system p q) (d,.held l))
    (complete : (final p q l).goal.status = .complete) (k : Recovery.Cut) (e : Restart) :
    let c := {p.cfg with run := e.run,cap := e.cap}
    let s := PairRecovery.saved p (PairRecovery.loaded p q l k)
    let u := reset c s
    nativeTicket c u = ticket c u ∧
    ((ticket c u).isSome = true ↔ Recovery.committed k = false ∧
      Spending.policy e.cap (spent (final p q l)) = .allow) := by
  intro c s u
  have room : (final p q l).goal.budget.any (· ≤ (final p q l).goal.used) = false := by
    have active : (pending p q l).goal.status = .active := (bound p q held).launch.2.2.2.2.1
    simp only [final,posted,Goal.settle,active,ne_eq,not_true_eq_false,ite_false] at complete ⊢
    split at complete <;> simp_all
  have fuel : 0 < c.limit := Nat.zero_lt_of_lt ((bound p q held).launch.2.2.2.2.2.1)
  have adjust : s = PairRecovery.adjust (Recovery.committed k) (snapshot p q l) :=
    PairRecovery.exact_saved p q held k
  have status : (Goal.resume s.state.goal).status = .active ↔ Recovery.committed k = false := by
    rw [adjust]
    cases h : Recovery.committed k <;>
      simp [PairRecovery.adjust,PairRecovery.outcome,snapshot,Goal.resume,complete,room]
  have price : spent s.state = spent (final p q l) := by rw [adjust]; rfl
  have idle : s.state.pending = false := by rw [adjust]; rfl
  have free : s.state.queued = false := by rw [adjust]; rfl
  have on : s.state.cancelled = false := by rw [adjust]; rfl
  refine ⟨(reset_ticket c s).1,?_⟩
  rw [(reset_ticket c s).2]
  simp [idle,free,on,fuel,price,status,and_comm]; intro; rfl

-- A real command may have to wait for another holder or lose a race.
-- Linearization of the valid writer attempt does not imply a provider call.
@[coder_level 3] theorem commit {d l} (held : Reachable (system p q) (d,.held l))
    (complete : (final p q l).goal.status = .complete) (k : Recovery.Cut) (e : Restart)
    (w : Lease.State) (id : Lease.Key) (valid : Lease.Valid p.cfg w)
    (owner : w.held.map Lease.Writer.key = some id)
    (reloaded : w.disk = PairRecovery.saved p (PairRecovery.loaded p q l k)) :
    let c := {p.cfg with run := e.run,cap := e.cap}
    let (verdict,t) := Lease.apply p.cfg w (.commit id e)
    verdict = .committed ∧ Lease.Valid p.cfg t ∧ t.held = none ∧
    ((t.disk ≠ w.disk) ↔ Recovery.committed k = false ∧
      Spending.policy e.cap (spent (final p q l)) = .allow) ∧
    (t.disk = w.disk ∨ (Permit c (reset c w.disk) (.send (fresh c (reset c w.disk))) ∧
      calls t.disk = 3 ∧ t.disk.models = [p.model,p.model,e.model] ∧
      t.disk.state.goal.used = (final p q l).goal.used + e.reply.amount.getD 0 ∧
      t.disk.state.bill = Accounting.record {(final p q l).bill with calls := 0} e.reply.call)) := by
  intro c
  have applied : Lease.apply p.cfg w (.commit id e) =
      (.committed,{w with disk := restart p.cfg w.disk e,held := none}) := by
    obtain ⟨a,live,rfl⟩ := Option.map_eq_some_iff.mp owner
    simp [Lease.apply,live,(valid.2 _ live).1]
  rw [applied]
  obtain ⟨consistent,effect⟩ := preserve c e.graph w.disk e.model e.reply valid.1
  have test := (gate_after p q held complete k e).2
  rw [← reloaded] at test
  have adjust := reloaded.trans (PairRecovery.exact_saved p q held k)
  refine ⟨rfl,⟨consistent,by simp⟩,rfl,?_,?_⟩
  · rw [← test]
    change restart p.cfg w.disk e ≠ w.disk ↔ (ticket c (reset c w.disk)).isSome = true
    unfold restart
    rw [submit_eq]
    cases h : ticket c (reset c w.disk) with
    | none => simp
    | some ledger =>
      exact ⟨fun _ => rfl,fun _ eq => by
        have diff := congrArg (fun s => s.models.length) eq
        simp at diff⟩
  · rcases effect with eq | ⟨allow,models,total,used,_⟩
    · exact .inl eq
    refine .inr ⟨allow,?_,?_,?_,?_⟩
    · exact total.trans (by rw [adjust]; rfl)
    · exact models.trans (by rw [adjust]; rfl)
    · exact used.trans (by rw [adjust]; simp [PairRecovery.adjust,PairRecovery.outcome,snapshot,complete]; split <;> rfl)
    · change (submit c e.graph w.disk e.model e.reply).state.bill = _
      rw [submit_eq] at total ⊢
      cases h : ticket c (reset c w.disk) with
      | none => simp [h] at total
      | some ledger =>
        rw [adjust]
        rfl

end Coder.System.AfterCut
