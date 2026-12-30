import Coder.System.DirtyRefresh

/-! No installed checkpoint. An absent file and a checked last-good copy
are not a new submission. Validate the reconstructed snapshot against the
committed prefix *without* publishing a new generation. Equality here
models an exact comparison, not a claim about file or digest integrity. -/
namespace Coder.System.RestorePrefix
open Recovery

-- Only for a missing transcript with a matching pending batch. The
-- supplied prefix includes both parts of the last-good file. Refusal
-- leaves the store untouched; a successful rewrite has its old identity.
@[coder_level 1] def restore (expected : List Nat) (backup : Option (List Nat)) : Option (List Nat) :=
  backup.filter (· == expected)

@[coder_level 2] theorem exact_copy (expected : List Nat) (backup : Option (List Nat)) :
    (restore expected backup = some expected ↔ backup = some expected) ∧
    (restore expected backup = none ↔ backup ≠ some expected) := by
  cases backup <;> simp [restore,Option.filter] <;> split <;> simp_all

variable (j : Job)

@[coder_level 2] def resume (expected : List Nat) (backup : Option (List Nat)) (d : Disk) :=
  (restore expected backup).map (fun xs => (xs,reopen j d))

@[coder_level 3] theorem joins (p : DeferredGoal.Pending j) (cut : Cut)
    (xs : List Nat) (backup : Option (List Nat)) {ys : List Nat} {t : Disk}
    (ok : resume j xs backup (interrupt j cut) = some (ys,t)) :
    backup = some xs ∧ ys = xs ∧ t = settled j cut ∧ Durable j t ∧
    Session.Balanced t.session ∧ reopen j t = t ∧
    t.session.goal.used = j.source.goal.used + j.receipt.amount.getD 0 := by
  by_cases hb : backup = some xs
  · rw [resume,(exact_copy xs backup).1.mpr hb] at ok
    cases ok
    refine ⟨hb,rfl,normalize j cut,durable j cut p.reach p.owed,
      balanced j cut p.reach p.owed,?_,(usage_once j cut (DeferredGoal.active j p)).1⟩
    rw [normalize,idempotent]
  · rw [resume,(exact_copy xs backup).2.mpr hb] at ok
    contradiction

-- A receipt can mask a lost result: after the premature save the
-- receipt and meter reconcile but the saved tool pair is never merged.
@[coder_level 3] theorem same_payment :
    let d := interrupt j .debited
    let stale := reopen j (DirtyRefresh.advance d)
    let good := reopen j d
    stale.billing.meter = good.billing.meter ∧ stale.billing.entries = good.billing.entries ∧
    stale.billing.entries = 1 ∧ stale.session = good.session ∧
    stale.transcript.generation = good.transcript.generation ∧
    stale.billing.merged = 0 ∧ good.billing.merged = 1 ∧
    stale.transcript.replies + 1 = good.transcript.replies ∧ ¬ Durable j stale := by
  intro d stale good
  have wrong : stale = {DirtyRefresh.advance (repair d) with pending := false,session := park d.session} := by
    simp [stale,reopen,d,DirtyRefresh.advance,interrupt,repair,commit,Billing.clear,Billing.append]
  have right : good = settled j .debited := normalize _ _
  rw [wrong,right]
  refine ⟨rfl,rfl,rfl,rfl,?_,rfl,rfl,?_,fun h => Nat.zero_ne_one h.2.2.2.2.2.2.1⟩ <;>
    simp [DirtyRefresh.advance,d,repair,interrupt,commit,settled,tail,Journal.recovered_prefix]

end Coder.System.RestorePrefix
