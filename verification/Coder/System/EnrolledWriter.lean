import Coder.System.QuietCycles
import Coder.System.LeaseEnroll
import Coder.System.EnrollTerminal

/-! Fresh graph terminals do not simulate an authenticated native menu write.
The prefix uses Authority.system until lease and project visibility; the graph
transition then rotates only the writer, never the held lease. Subsequent
rotations count committed menu choices, not arbitrary command-shaped input. -/
namespace Coder.System.Authority.EnrolledWriter
open Ownership
open Enroll (Host Input screen picks)

@[coder_level 2] structure Profile where
  host : Host
  key : String
  project : Bool
  cfg : Session.Config
  owner : cfg.owner = host.binding.root.record
  limit : cfg.limit = host.request.limit
  skips : Nat
  latest : host.binding.lease.epoch = skips + 2
  fresh : Session.Admissible cfg
  eligible : Enroll.eligible host
  empty : host.saved = fun _ => none

variable (b : Profile) (xs : List Input)

@[coder_level 2] def ctx : Context := ⟨b.host.binding,b.key,b.project,b.cfg⟩
@[coder_level 2] def seed := LeaseEnroll.blank b.cfg
@[coder_level 2] def pre : Context :=
  {(ctx b) with owner := {b.host.binding with lease := IdleClaim.old b.host.binding.lease.process}}
@[coder_level 3] def base := LeaseEnroll.ready (pre b) (seed b) b.host.route
@[coder_level 2] def firstEnv := {(base b).env with shell := (screen b.host []).chat}
@[coder_level 3] def admitted := refresh (pre b) (base b) (firstEnv b)
@[coder_level 2] def release : Event :=
  .lock (.idle (pre b).owner.lease) (.lease .abandoned) (some none)
@[coder_level 3] def waiting := refresh (pre b) (admitted b)
  {(firstEnv b) with lock := IdleClaim.vacant (seed b) 1}
@[coder_level 2] def reclaimed := IdleClaim.owned b.host.binding.descriptor (seed b) b.host.binding.lease
@[coder_level 2] def environment := {(base b).env with
  lock := reclaimed b, shell := (screen b.host xs).chat}
@[coder_level 2] def decisions := picks b.host (Enroll.start b.host) xs
@[coder_level 2] def epoch := LeaseEnroll.epoch (ctx b) + 3 + (decisions b xs).length
@[coder_level 2] def selection : Selection := ⟨b.host.binding,0,epoch b xs,
  some (b.host.route.identity,(environment b xs).shell.active)⟩
@[coder_level 2] def grant : Grant := ⟨b.host.binding,epoch b xs,b.host.route.identity,
  (environment b xs).shell.active⟩
@[coder_level 3] def joint : Joint := ⟨environment b xs,initial (selection b xs)⟩
@[coder_level 3] def site (frames : List Bool) := Enroll.site b.host xs frames b.eligible

@[coder_level 3] theorem enrolled : Enroll.enroll b.host (reclaimed b) (base b).env.trust xs =
    some (environment b xs) := by rw [Enroll.enroll,ite_eq_left b.eligible]; rfl

@[coder_level 3] theorem policy_eq : policy (ctx b) (environment b xs) = (selection b xs).policy :=
  Enroll.policyAt (enrolled b xs) (ctx b) rfl rfl
    (LeaseEnroll.environment_eq (ctx b) (seed b) b.host.route).2.2.2.2.1

@[coder_level 3] theorem opening :
    let c := pre b
    let s := base b
    (system c (seed b)).init (LeaseEnroll.boot c (seed b) b.host.route) ∧
    Trace c (seed b) (LeaseEnroll.boot c (seed b) b.host.route)
      (LeaseEnroll.events c b.host.route) s ∧ Reachable (system c (seed b)) s ∧
    Valid c (admitted b) ∧ (admitted b).env.shell.grants = s.env.shell.grants ∧
    (admitted b).env.shell.active = true := by
  intro c s
  have ok := (LeaseEnroll.blank_iff b.cfg).mpr b.fresh
  have reach := LeaseEnroll.reachable c (seed b) b.host.route ok rfl
  have v := (Authority.safe c (seed b)).reachable reach
  have hit := Enroll.opened (h := b.host) b.eligible (reclaimed b) s.env.trust
  rw [enrolled b []] at hit
  have eq := Option.some.inj hit
  refine ⟨(LeaseEnroll.init_iff c _ _).mpr ok,LeaseEnroll.history c _ _ rfl,
    reach,(refreshed (e := firstEnv b) v v.2.1).1,?_,?_⟩
  · change (environment b []).shell.grants = _
    rw [eq]; exact b.empty
  · change (environment b []).shell.active = _
    rw [eq]

@[coder_level 3] theorem drop : Step (pre b) (admitted b) (release b) (waiting b) := by
  let fd := b.host.binding.descriptor
  let pid := b.host.binding.lease.process
  have taken : LockIdentity.apply (pre b).owner.descriptor (pre b).config
      (admitted b).env.lock (.idle (pre b).owner.lease) =
      (.lease .abandoned,IdleClaim.vacant (seed b) 1) := IdleClaim.release fd b.cfg (seed b) pid
  simp only [release,Step,lockAction,taken]
  exact ⟨trivial,rfl⟩

@[coder_level 2] theorem key :
    QuietCycles.ticket b.host.binding.lease.process b.skips = b.host.binding.lease := by
  unfold QuietCycles.ticket; rw [← b.latest]

@[coder_level 2] def renewals := QuietCycles.events b.host.binding.descriptor
  b.host.binding.lease.process b.skips
@[coder_level 2] def renewed := QuietCycles.owned b.host.binding.descriptor (seed b)
  b.host.binding.lease.process b.skips

@[coder_level 3] theorem handoff :
    let fd := b.host.binding.descriptor
    let d := seed b
    (waiting b).env.lock = (IdleClaim.idle d).lock ∧
    Refresh.Trace fd b.cfg d (IdleClaim.idle d) (renewals b) (renewed b) ∧
    (renewed b).lock = reclaimed b ∧
    (renewed b).gate = .ready b.host.binding.lease ∧
    LockIdentity.Valid fd b.cfg (reclaimed b) := by
  intro fd d
  have eq : (renewed b).lock = reclaimed b := by
    simp only [renewed,QuietCycles.owned,reclaimed,key]
  have gate : (renewed b).gate = .ready b.host.binding.lease := by
    simp only [renewed,QuietCycles.owned,key]
  refine ⟨rfl,QuietCycles.history ..,eq,gate,?_⟩
  rw [← eq]
  exact (QuietCycles.valid fd b.cfg d b.host.binding.lease.process b.skips
    ((LeaseEnroll.blank_iff b.cfg).mpr b.fresh)).1

-- Only the binding and the monitored selection change. In particular this
-- is not permission to reset a ledger or remove outstanding work.
@[coder_level 3] def rebind (s : Joint) : Joint :=
  let e := {s.env with lock := reclaimed b}
  let w := change s.writer (policy (ctx b) e)
  ⟨e,{w with selection := {w.selection with binding := (ctx b).owner}}⟩

@[coder_level 3] theorem rejoined : rebind b (waiting b) = joint b [] := by
  have pol : policy (ctx b) {(waiting b).env with lock := reclaimed b} =
      (selection b []).policy := policy_eq b []
  unfold rebind
  simp only [pol]
  rfl

@[coder_level 2] theorem append (h : Host) (s : CommandText.State) (ys : List Input) (i : Input) :
    picks h s (ys ++ [i]) = picks h s ys ++ (Enroll.choice (ys.foldl (Enroll.step h) s) i).toList := by
  induction ys generalizing s with
  | nil => simp [picks]
  | cons a ys ih => simp [picks,ih]

-- A forged pick or plain text can change dialog state but cannot rotate the
-- writer. A committed choice consumes one generation even on equal policy.
@[coder_level 3] theorem update (i : Input) :
    joint b (xs ++ [i]) = match Enroll.choice (screen b.host xs) i with
      | none => joint b xs
      | some _ => refresh (ctx b) (joint b xs) (environment b (xs ++ [i])) := by
  have last : decisions b (xs ++ [i]) = decisions b xs ++
      (Enroll.choice (screen b.host xs) i).toList := append ..
  cases ok : Enroll.choice (screen b.host xs) i with
  | none =>
    have same : environment b (xs ++ [i]) = environment b xs := by
      simp only [environment,Enroll.snoc,(Enroll.one _ _ _ 0).2,ok]; rfl
    simp [joint,selection,epoch,last,same,ok]
  | some on =>
    simp only [refresh,policy_eq,joint,selection,epoch,last,ok,List.length_append]
    rfl

@[coder_level 3] theorem valid : Valid (ctx b) (joint b xs) := by
  exact ⟨Ownership.start _,(handoff b).2.2.2.2,rfl,(policy_eq b xs).symm⟩

@[coder_level 3] theorem authorized (frames : List Bool) :
    Authority.Current (ctx b) (joint b xs) (grant b xs) ∧
    Step (ctx b) (joint b xs) (.inspect (grant b xs) true) (joint b xs) ∧
    (joint b xs).env.lock.evidence = some (b.host.binding.lease,b.host.binding.descriptor) ∧
    (joint b xs).env.shell.grants = (base b).env.shell.grants ∧
    ToolOrigin.selected (TerminalRecheck.initial (site b xs frames)) = (joint b xs).env.shell ∧
    Enroll.Provenance b.host xs (joint b xs).env := by
  have proof := Enroll.provenance (enrolled b xs)
  have eq : authority (joint b xs).writer.selection = some (grant b xs) := rfl
  exact ⟨(current_iff (valid b xs)).mp eq,⟨((beq_iff_eq).mpr eq).symm,rfl⟩,rfl,
    proof.2.1.trans b.empty,Enroll.selected b.host xs frames b.eligible,proof⟩

end Coder.System.Authority.EnrolledWriter
