import Coder.System.HandoffPrompt
import Coder.System.LeaveGuard

/-! Native row picked after an ordinary delegated editor action. We observe
the refreshed inference items and the target eligible at the command check.
Replay does not model the separate journal read, rendering, switching or sending. -/
namespace Coder.System.HandoffReturn
open LeaveGuard
open HandoffPrompt (Result)

@[coder_level 1] def idle (s : PermissionLoop.State) : Bool :=
  (s.phase == .ready || s.phase == .offline) && s.pending.isNone

@[coder_level 1] structure Replay where
  items : List Nat
  command : Option Discovery.Row
  deriving DecidableEq

-- A blocked exit leaves the external selection in place. Specifically,
-- a detached transport (.offline) is not itself a request to return.
@[coder_level 2] def replay (z : Result) (i : Idle) (x : Request) : Option Replay :=
  if idle z.state && z.state.picker.agent.isSome then
    match read i z.state.picker.native with
    | none => none
    | some n => if (stop x).isNone then some ⟨n,command x⟩ else none
  else none

@[coder_level 2] def Consent (x : Request) : Prop :=
  Allowed x.pick x.first ∧ x.leave ∧ Allowed x.pick x.second ∧ x.menu ∧ x.settings ∧ x.configure

variable {a : HandoffOpen.Attempt} {n : List Nat} {z : Result}

-- Eliminate all external transcript, prompt and packet data from the
-- return projection. Only the control cut (idle rather than processing)
-- matters, including when the two runs saw different peer answers.
@[coder_level 3] theorem projection (path : HandoffPrompt.Framed a n z)
    (i : Idle) (x : Request) : replay z i x =
    if idle z.state && (stop x).isNone then (read i n).map (fun m => ⟨m,command x⟩) else none := by
  obtain ⟨park,selected,_⟩ := path
  cases h : idle z.state <;> cases r : read i n <;> cases g : stop x <;>
    simp [replay,park,selected,h,r,g]

@[coder_level 4] theorem independent {b : HandoffOpen.Attempt} {w : Result}
    (one : HandoffPrompt.Framed a n z)
    (two : HandoffPrompt.Framed b n w)
    (cut : idle z.state = idle w.state) (i : Idle) (x : Request) :
    replay z i x = replay w i x := by
  rw [projection one,projection two,cut]

@[coder_level 3] theorem exact_replay (path : HandoffPrompt.Framed a n z)
    (i : Idle) (x : Request) (r : Replay) : replay z i x = some r ↔
    idle z.state ∧ Consent x ∧ read i n = some r.items ∧ command x = r.command := by
  rw [projection path]
  cases r with
  | mk m c =>
    have consent : Consent x ↔ stop x = none := (detach x).symm
    cases h : idle z.state <;> cases f : read i n <;> cases g : stop x <;>
      simp [consent,g]

@[coder_level 3] theorem authorized (path : HandoffPrompt.Framed a n z)
    {i : Idle} {x : Request} {m : List Nat} {r : Discovery.Row} (coh : Coherent i n)
    (hit : replay z i x = some ⟨m,some r⟩) :
    m = i.disk ∧ i.checks.sameId ∧ i.checks.sameCwd ∧ Consent x ∧
    x.pick.row = r ∧ x.argument = r.2 ∧ Allowed x.pick x.last := by
  obtain ⟨_,consent,h,final⟩ := (exact_replay path i x _).mp hit
  obtain ⟨disk,id,cwd⟩ := latest coh h
  exact ⟨disk,id,cwd,consent,(attempted x r).mp final⟩

@[coder_level 3] theorem late_failure (path : HandoffPrompt.Framed a n z)
    {i : Idle} {x : Request} {m : List Nat} (cut : idle z.state)
    (ready : read i n = some m) (yes : Consent x) (lost : ¬Allowed x.pick x.last) :
    replay z i x = some ⟨m,none⟩ ∧ replay z i {x with second := x.last} = none := by
  have bad := mt (allowed _ _).mp lost
  constructor
  · refine (exact_replay path _ _ _).mpr ⟨cut,yes,ready,?_⟩
    simp [command,bad]
  · have held : stop {x with second := x.last} ≠ none := fun h => lost ((detach _).mp h).2.2.1
    simp [projection path,held]

end Coder.System.HandoffReturn
