import Coder.System.EditorRenewalCuts

/-! Lift the actual worker and probe functions into the accounting history.
One worker can contribute *two* paid answers. A local refusal can change
broker state, so do not treat all nonzero outcomes as stutters. -/
namespace Coder.System.EditorPaidReplay
open EditorPayment SigilEditorRenewal

variable {s t : State} {cap : Option Nat} {mode : SigilHosts.Mode} {xs : List Pairing}

@[coder_level 3] theorem worker {id code : Nat} {wrong : Bool}
    (h : History lease cap s xs) (free : s.debt = none)
    (hit : prompt mode s cap id wrong = some (code,t)) :
    t.debt = none ∧ ∃ ys, History lease cap t (xs ++ ys) ∧
      ys.length = (if code = 0 then 2 else 0) := by
  cases a : ready s cap id with
  | none =>
    simp [prompt,a] at hit
    obtain ⟨_,rfl,rfl⟩ := hit
    exact ⟨free,[],by simpa using h,rfl⟩
  | some u =>
    have next := History.prepareJob h a
    cases wrong with
    | true =>
      simp [prompt,a] at hit
      obtain ⟨rfl,rfl⟩ := hit
      exact ⟨(ownership (exact_history h).1 a).2.1,[],by simpa using next,rfl⟩
    | false =>
      cases b : ask mode u cap id (.launch id .counter) with
      | none => simp [prompt,a,b] at hit
      | some v =>
        cases c : ask mode (settle v) cap id (.complete id) with
        | none => simp [prompt,a,b,c] at hit
        | some w =>
          simp [prompt,a,b,c] at hit
          obtain ⟨rfl,rfl⟩ := hit
          obtain ⟨p,hp⟩ := answered next b
          obtain ⟨q,hq⟩ := answered (.pay hp) c
          refine ⟨(payment (exact_history hq).1).2.1,
            [(p,receipt u.log.usage.calls),(q,receipt (settle v).log.usage.calls)],?_,rfl⟩
          simpa using History.pay hq

-- Only completed prompt projections advance this suffix. A local invocation
-- is allowed even when no subsequent prompt could pass the fixed cap.
@[coder_level 3] inductive Suffix (mode : SigilHosts.Mode) (cap : Option Nat) (base : State) :
    State → Nat → Prop
  | empty : Suffix mode cap base base 0
  | submit {u v n id bad code} : Suffix mode cap base u n →
      prompt mode u cap id bad = some (code,v) →
      Suffix mode cap base v (n + (if code = 0 then 1 else 0))
  | localProbe {u n} : Suffix mode cap base u n → Suffix mode cap base (probe lease u).2 n

@[coder_level 3] theorem ordered {n : Nat} (h : History lease cap s xs) (free : s.debt = none)
    (run : Suffix mode cap s t n) :
    t.debt = none ∧ ∃ ys, History lease cap t (xs ++ ys) ∧ ys.length = n * 2 := by
  induction run with
  | empty => exact ⟨free,[],by simpa using h,rfl⟩
  | @submit u v k id bad code _ hit ih =>
    obtain ⟨idle,ys,past,len⟩ := ih
    obtain ⟨done,zs,next,size⟩ := worker past idle hit
    exact ⟨done,ys ++ zs,by simpa using next,by simp [len,size,Nat.add_mul]; split <;> simp⟩
  | @localProbe u k _ ih =>
    obtain ⟨idle,ys,past,len⟩ := ih
    exact ⟨(probe_frame lease u).2.2.2.1.trans idle,ys,.localCall past,len⟩

@[coder_level 3] theorem after_cancel {n : Nat} {p : SigilEditor.Pending}
    (hit : cue mode cap = some s) (live : bound lease s.log false)
    (running : s.log.chat.pending = some p) (run : Suffix mode cap (interrupt lease s) t n) :
    ∃ xs : List Pairing, xs.length = 1 + n * 2 ∧ t.debt = none ∧
      t.log.wire = xs.map Prod.fst ∧ t.booked = xs.map Prod.snd ∧
      t.log.usage = meter (xs.map Prod.snd) := by
  obtain ⟨xs,h,len,paid⟩ := starts hit
  obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp paid
  have free := (interrupted (exact_history h).1 live running hr).2.1
  obtain ⟨idle,ys,endRun,size⟩ := ordered (.cancelJob h live running hr) free run
  obtain ⟨bal,wire,charges⟩ := exact_history endRun
  simp only [idle,Option.toList_none,List.append_nil] at charges
  exact ⟨_,by simp [len,size],idle,wire,charges,by rw [bal.1,charges]⟩

end Coder.System.EditorPaidReplay
