import Coder.System.ViewPairs
import Coder.System.AccountedGoal

/-! One bare rejection with an outstanding rollback copy. The latch ends
at the next decoded response; the caller's ordinary image/request repairs
and any later explicit console action are outside this one-shot window.
Disk equality is equality of the sampled revision, not an atomic rename. -/
namespace Coder.System.RetryView
open ViewPairs (Catalog Preserved Valid minimum)

@[coder_level 1] structure Source where
  previous : ViewPairs.State
  submitted : Nat
  disk : Nat
  accounts : AccountedGoal.Joint
  route : SigilCompaction.Context

@[coder_level 1] structure Gate where
  observed : Nat
  limit : Nat
  cap : Option Nat
  stopped : Bool
  permit : Bool

@[coder_level 1] inductive Outcome where
  | conflict | refused | oversize | send (items : List CoreContext.Item)

@[coder_level 1] structure Closed where
  source : Source
  restored : Bool
  result : Outcome

-- Reject a conflicting on-disk edit before publishing a rollback. A
-- second check protects dispatch from a change after restoration.
@[coder_level 3] def retry (c : Catalog) (s : Source) (g : Gate) : Closed :=
  if s.disk != s.submitted then ⟨s,false,.conflict⟩ else
  let recovered := {s with route := {s.route with latched := true}}
  if g.observed != s.disk || g.stopped || !g.permit || !AccountedGoal.allowed s.accounts.meter g.cap then
    ⟨recovered,true,.refused⟩
  else match (ViewPairs.attempt c s.previous g.limit .full).2 with
    | none => ⟨recovered,true,.oversize⟩
    | some image => ⟨recovered,true,.send image⟩

variable (c : Catalog) (s : Source) (g : Gate)

@[coder_level 2] theorem newer (h : s.disk ≠ s.submitted) :
    retry c s g = ⟨s,false,.conflict⟩ := by simp [retry,h]

@[coder_level 3] theorem frame :
    (retry c s g).source.accounts = s.accounts ∧ (retry c s g).source.previous = s.previous ∧
    (retry c s g).source.disk = s.disk := by
  unfold retry; split <;> try split
  all_goals try split
  all_goals exact ⟨rfl,rfl,rfl⟩

@[coder_level 3] theorem no_repurchase (r : (retry c s g).restored = true)
    (events : List SigilCompaction.Event) (h : .decoded ∉ events) :
    let next := events.foldl SigilCompaction.update (retry c s g).source.route
    SigilCompaction.eligible next .overflow = false ∧ SigilCompaction.eligible next .automatic = false := by
  have keep := SigilCompaction.once_before_decode s.route events h
  unfold retry at r ⊢; split at r
  · contradiction
  · rename_i off; rw [ite_eq_right off]; dsimp only; split
    · exact keep
    · split <;> exact keep

@[coder_level 3] theorem authorized {image : List CoreContext.Item} {initial : List Nat}
    (ok : Valid c initial s.previous) (send : (retry c s g).result = .send image) :
    s.submitted = s.disk ∧ s.disk = g.observed ∧ g.stopped = false ∧ g.permit = true ∧
    AccountedGoal.allowed (retry c s g).source.accounts.meter g.cap = true ∧
    Preserved c initial image ∧ minimum c initial ≤ ViewPairs.size image ∧ ViewPairs.size image ≤ g.limit := by
  rw [(frame c s g).1]
  unfold retry at send
  split at send
  · contradiction
  · rename_i before
    dsimp only at send; split at send
    · contradiction
    · rename_i checks
      split at send
      · contradiction
      · rename_i items seen
        change Outcome.send items = Outcome.send image at send
        cases send
        have proof := ViewPairs.one c ok g.limit .full
        unfold ViewPairs.Safe at proof
        cases e : ViewPairs.attempt c s.previous g.limit .full with
        | mk next msg =>
          rw [e] at proof seen; cases seen
          simp at before checks
          exact ⟨before.symm,checks.1.1.1.symm,checks.1.1.2,checks.1.2,checks.2,proof.2.2.2.2⟩

@[coder_level 3] theorem insufficient {initial : List Nat} (ok : Valid c initial s.previous)
    (short : g.limit < minimum c initial) (image : List CoreContext.Item) :
    (retry c s g).result ≠ .send image := by
  intro send
  obtain ⟨_,_,_,_,_,_,lo,hi⟩ := authorized c s g ok send
  exact (Nat.not_le_of_lt short) (Nat.le_trans lo hi)

-- A paid automatic replacement has a resolved intent and is not a forced
-- replacement. Neither old guard on its own protects this rejection path.
@[coder_level 3] theorem loophole (hash : Nat) :
    let c : SigilCompaction.Context := ⟨.full,false,true,false⟩
    let paid := SigilCompaction.update c .automaticReplacement
    let old := SigilCompaction.update paid .restoredEdit
    SigilCompaction.preflight old .automatic [] [hash] = true ∧
    SigilCompaction.preflight {old with latched := true} .automatic [] [hash] = false ∧
    SigilCompaction.preflight {old with latched := true} .manual [] [hash] = true := ⟨rfl,rfl,rfl⟩
end Coder.System.RetryView
