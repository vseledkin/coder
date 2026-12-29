import Coder.System.EditorDispatch

/-! An overapproximation for accounting safety, not a scheduler. At a fixed
lease and cap, even arbitrary choices of successful controller actions and
quotes must preserve the ordered correspondence. Only the answer constructor
extends the reference history. No assumption about uniqueness of payloads. -/
namespace Coder.System.EditorPayment
open SigilEditorRenewal

@[coder_level 2] abbrev Pairing := SigilEditor.Request × Session.Receipt

@[coder_level 3] inductive History (l : Lease) (cap : Option Nat) : State → List Pairing → Prop
  | start : History l cap {log := {chat := SigilEditor.acquire {} l.peer (some l.original.active)}} []
  | prepareJob {s t xs id samples} : History l cap s xs →
      prepare l s cap id samples = some t → History l cap t xs
  | answer {s t xs mode id action receipt input} : History l cap s xs →
      receive l mode s cap id action receipt = some t →
      (SigilEditor.route (SigilEditor.engine mode) (key l) s.log.chat ⟨key l,l.peer,action⟩).2 = some input →
      History l cap t (xs ++ [(⟨key l,input,true⟩,receipt)])
  | batch {s t xs} : History l cap s xs → hold s = some t → History l cap t xs
  | localCall {s xs} : History l cap s xs → History l cap (probe l s).2 xs
  | pay {s xs} : History l cap s xs → History l cap (settle s) xs
  | cancelJob {s xs p r} : History l cap s xs → bound l s.log false →
      s.log.chat.pending = some p → s.debt = some r → History l cap (interrupt l s) xs

@[coder_invariant, coder_level 3] def Corresponds (s : State) (xs : List Pairing) : Prop :=
  Balanced s ∧ s.log.wire = xs.map Prod.fst ∧ s.booked ++ s.debt.toList = xs.map Prod.snd

variable {l : Lease} {cap : Option Nat} {s : State} {xs : List Pairing}

@[coder_level 3] theorem exact_history (h : History l cap s xs) : Corresponds s xs := by
  induction h with
  | start => exact ⟨⟨rfl,rfl⟩,rfl,rfl⟩
  | prepareJob _ hit ih =>
    obtain ⟨ok,free,book,_,wire,_⟩ := ownership ih.1 hit
    exact ⟨ok,wire.trans ih.2.1, by rw [book,free,← (authorized hit).1]; exact ih.2.2⟩
  | answer _ hit input ih =>
    obtain ⟨free,_,_,ok,out,book,_⟩ := received ih.1 hit
    refine ⟨ok,?_,?_⟩
    · unfold receive at hit
      split at hit <;> try contradiction
      simp [input] at hit
      subst_vars
      simp [ih.2.1]
    · simp [book,out,← ih.2.2,free]
  | batch _ hit ih =>
    obtain ⟨ok,wire,_,book,out,_⟩ := same_answer ih.1 hit
    exact ⟨ok,wire.trans ih.2.1,by rw [book,out]; exact ih.2.2⟩
  | @localCall s xs _ ih =>
    obtain ⟨wire,bill,book,out,_⟩ := probe_frame l s
    exact ⟨by rw [Balanced,wire,bill,book,out]; exact ih.1,wire.trans ih.2.1,
      by rw [book,out]; exact ih.2.2⟩
  | pay _ ih =>
    obtain ⟨ok,free,_,book,wire,_⟩ := payment ih.1
    exact ⟨ok,wire.trans ih.2.1,by simp [book,free,ih.2.2]⟩
  | cancelJob _ live run debt ih =>
    obtain ⟨ok,free,book,_,wire,_⟩ := interrupted ih.1 live run debt
    exact ⟨ok,wire.trans ih.2.1,by simp [free,book,← ih.2.2,debt]⟩

@[coder_level 3] theorem before_renewal (h : History l cap s xs) {t : State} {id : Nat}
    {a : Samples} (ok : prepare l s cap id a = some t) :
    t.booked = xs.map Prod.snd ∧ t.log.wire = xs.map Prod.fst ∧
    t.log.usage = meter (xs.map Prod.snd) ∧
    ∀ n ∈ cap, ∃ amount ∈ Accounting.publish s.log.usage.priced
      (s.log.usage.cost + s.log.usage.extra), amount < n := by
  obtain ⟨bal,wire,charges⟩ := exact_history (History.prepareJob h ok)
  have free := (ownership (exact_history h).1 ok).2.1
  simp [free] at charges
  exact ⟨charges,wire,by rw [bal.1,charges],(admissible ..).mp (authorized ok).2.2.1⟩

end Coder.System.EditorPayment
