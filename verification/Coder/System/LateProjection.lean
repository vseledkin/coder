import Coder.System.LateReplay

/-! The CLI status projection must be sound even after logout leaves a
registration and plan bit behind. The replay only refreshes with omitted
scope; it does not cover providers that change scope during a refresh. -/
namespace Coder.System.LateReplay
open KeyHistory SplitLogin

@[coder_level 2, coder_invariant] def Aligned (s : Image) : Prop :=
  ∀ i p b, s.world.store.saved i = some (p,b) →
    (s.profile i).registered = true ∧ (s.profile i).scope = b

@[coder_level 2] theorem initial : Aligned seed := by
  intro i p b h
  by_cases eq : i = 1 <;> simp [seed,init,eq] at h ⊢
  exact h.2

@[coder_level 2] def liftStep (s : Image) (a : Action) : Image :=
  let r := step s.world a
  ⟨r.2,fun j => match r.1 with
    | .published p => if r.2.store.active = some j then ⟨true,true,p⟩ else s.profile j
    | _ => s.profile j⟩

@[coder_level 2] theorem complete (s : Image) (ok : Aligned s) (i : Nat) (a : Answer) :
    Aligned (liftStep s (.finish i a)) := by
  intro j p b
  cases slot : s.world.slot i with
  | fresh | spent => simpa [liftStep,step,slot] using ok j p b
  | pending snap =>
    by_cases eq : a.attempt = i
    · cases allow : allowed snap a with
      | false => simpa [liftStep,step,slot,eq,allow,putSlot] using ok j p b
      | true =>
        by_cases dest : j = a.subject
        · subst j; simp [liftStep,step,slot,eq,allow,publish,put]
        · simpa [liftStep,step,slot,eq,allow,publish,put,dest,Ne.symm dest] using ok j p b
    · simpa [liftStep,step,slot,eq] using ok j p b

@[coder_level 2] theorem opened (s : Image) (ok : Aligned s) (i : Nat) (replace : Bool) :
    Aligned (liftStep s (.begin i replace)) := by
  intro j p b
  by_cases eq : s.world.slot i = .fresh <;>
    simpa [liftStep,step,eq,putSlot] using ok j p b

@[coder_level 2] theorem refresh (s : Image) (ok : Aligned s) (i now : Nat)
    (rejected : Option Nat) (q : Pair) :
    Aligned (liftStep s (.renew i ⟨now,rejected,.rotated q none⟩)) := by
  intro j p b
  simp only [liftStep,step,update]
  by_cases hit : select s.world.store = some i
  · obtain ⟨a,r,h⟩ := (selection _ i).mp hit
    by_cases due : rejected = some r.access ∨ r.expires ≤ now + 300
    · obtain ⟨saved,other,_⟩ := rotation _ i r q none now rejected a h due
      by_cases eq : j = i
      · subst j; rw [saved]; intro e
        cases e; exact ok i r true h
      · rw [other j eq]; exact ok j p b
    · simp only [not_or, Nat.not_le] at due
      rw [cached _ i r ⟨now,rejected,.rotated q none⟩ a h due.2 due.1]; exact ok j p b
  · rw [locked _ i _ hit]; exact ok j p b

@[coder_level 2] theorem preserve (c : Case) (s : Image) (e : Event) (ok : Aligned s) :
    Aligned (next c s e) := by
  cases e with
  | hold => exact opened s ok 0 false
  | challenge | intervene =>
    have same (k : Nat) (b : Bool) (a : Answer) :
        (liftStep (liftStep s (.begin k b)) (.finish k a)).profile =
          (liftStep {s with world := (step s.world (.begin k b)).2} (.finish k a)).profile := by
      by_cases eq : s.world.slot k = .fresh <;> simp [liftStep,step,eq]
    all_goals
      have both (k : Nat) (b : Bool) (a : Answer) :
          Aligned (liftStep {s with world := (step s.world (.begin k b)).2} (.finish k a)) := by
        have h := complete _ (opened s ok k b) k a
        unfold Aligned at h ⊢
        rw [same] at h
        exact h
      first | exact both 1 c.replace (answer 1 2 c.scope) | exact both 2 false (answer 2 1 true)
  | rotate => exact refresh s ok 2 0 (some 20) rotated
  | logout =>
    intro j p b h
    change (update s.world.store .logout).saved j = _ at h
    rw [(cleared _).2.2] at h
    split at h
    · contradiction
    · exact ok j p b h
  | release => exact complete s ok 0 (answer 0 c.delayed c.plan)

@[coder_level 3] theorem status (c : Case) (es : List Event) (j : Nat) :
    let t := es.foldl (next c) seed
    select t.world.store = some j ↔ t.world.store.active = some j ∧
      (t.world.store.saved j).isSome ∧ (t.profile j).scope = true := by
  have all (s : Image) (h : Aligned s) : Aligned (es.foldl (next c) s) := by
    induction es generalizing s with
    | nil => exact h
    | cons e rest ih => exact ih _ (preserve c s e h)
  intro t
  rw [selection]
  constructor
  · rintro ⟨a,p,saved⟩
    exact ⟨a,by simp [saved],(all seed initial j p true saved).2⟩
  · rintro ⟨a,has,scope⟩
    obtain ⟨⟨p,b⟩,saved⟩ := Option.isSome_iff_exists.mp has
    have eq := (all seed initial j p b saved).2
    exact ⟨a,p,by rwa [← scope,eq]⟩

end Coder.System.LateReplay
