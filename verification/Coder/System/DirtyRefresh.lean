import Coder.System.Refresh
import Coder.System.RefusedPost

/-! An unchanged idle revision is not a recovery barrier: a failed turn
may already have left a pending file before releasing the lock. Restrict
cache reuse, not the option to recover under the reclaimed descriptor. -/
namespace Coder.System.DirtyRefresh
open Recovery

@[coder_level 2] def check (d : Disk) (checkpoint force : Bool) (x : Refresh.Checks) :=
  -- Probe failures remain failures. Absence of a prior snapshot skips
  -- the comparison; it is not the same event as a failed comparison.
  Refresh.check force {x with revision := x.revision.map fun eq => eq && !d.pending && !checkpoint}

@[coder_level 2] theorem probe_failure (d : Disk) (checkpoint : Bool) (x : Refresh.Checks)
    (valid : x.sessionAndDirs ∧ x.config ∧ x.before) (miss : x.revision = none) :
    check d checkpoint false x = .failed := by
  simp [check,Refresh.check,valid.1,valid.2.1,valid.2.2,miss]

@[coder_level 3] theorem current (d : Disk) (checkpoint force : Bool) (x : Refresh.Checks) :
    check d checkpoint force x = .current ↔
    d.pending = false ∧ checkpoint = false ∧ Refresh.check force x = .current := by
  cases h : x.revision <;> simp [check,Refresh.current_iff,h] <;> grind

-- Returning none denies *all* next-turn actions on the old object.
-- The open itself may fail even if the two revisions match.
@[coder_level 2] def admit (j : Job) (d : Disk) (checkpoint force : Bool) (x : Refresh.Checks) :=
  match check d checkpoint force x with
  | .current => some d
  | .reloaded => some (reopen j d)
  | _ => none

variable (j : Job)
@[coder_level 3] theorem barrier {d t : Disk} {checkpoint force : Bool} {x : Refresh.Checks}
    (owed : d.pending = true) (ok : admit j d checkpoint force x = some t) :
    check d checkpoint force x = .reloaded ∧ t = reopen j d ∧ t.pending = false ∧
    x.sameId ∧ x.sameCwd ∧ x.routePermits ∧ x.meter ∧ x.openAndBash ∧ x.options := by
  have no : check d checkpoint force x ≠ .current := by simp [current,owed]
  unfold admit at ok
  cases h : check d checkpoint force x <;> rw [h] at ok
  · exact False.elim (no h)
  · have passed : Refresh.reload x = .reloaded := by
      cases hr : x.revision <;> simp [check,Refresh.check,Refresh.reload,owed,hr] at h ⊢ <;> grind
    obtain ⟨_,a,b,c,m,o,_,p⟩ := (Refresh.compatible x).mp passed
    cases Option.some.inj ok
    exact ⟨rfl,rfl,rfl,a,b,c,m,o,p⟩
  all_goals contradiction

@[coder_level 3] theorem all_cuts (cut : Cut) (checkpoint force : Bool) (x : Refresh.Checks)
    (p : DeferredGoal.Pending j) {t : Disk}
    (ok : admit j (interrupt j cut) checkpoint force x = some t) :
    t = settled j cut ∧ Durable j t ∧ Session.Balanced t.session ∧ reopen j t = t := by
  have owed : (interrupt j cut).pending = true := by cases cut <;> rfl
  rw [(barrier j owed ok).2.1]
  refine ⟨normalize j cut,durable j cut p.reach p.owed,balanced j cut p.reach p.owed,?_⟩
  rw [normalize,idempotent]

-- A subsequent user save advances generation even if no HTTP reply
-- arrives. This is enough to suppress a previously unpaid reservation.
@[coder_level 2] def advance (d : Disk) : Disk :=
  {d with transcript := {d.transcript with generation := d.transcript.generation + 1}}

@[coder_level 3] theorem lost :
    let d := interrupt j .reserved
    let old := reopen j (advance d)
    let next := advance (settled j .reserved)
    Refresh.check false {} = .current ∧ check d false false {} = .reloaded ∧
    admit j d false false {} = some (settled j .reserved) ∧
    old.pending = false ∧ old.billing.entries = 0 ∧ old.billing.merged = 0 ∧
    old.session.bill.calls = j.source.bill.calls ∧ next.billing.entries = 1 ∧
    next.billing.merged = 1 ∧ next.session.bill.calls = j.source.bill.calls + 1 := by
  intro d old next
  have h : old = {advance d with pending := false,session := park j.source} := by
    simp [old,d,reopen,interrupt,advance,repair,Billing.clear,Billing.append]
  rw [h,← normalize]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Coder.System.DirtyRefresh
