import Coder.System.PeerLifetime
import Coder.System.GuardedWriter

/-! The text-only peer fixture does not run a goal. To check composition
with the goal writer we additionally instantiate one synthetic goal request
per fresh lease. No prior grant is copied. The loaded prefix sets the
checkpoint, not this new goal's journal, and the lock image is read-only. -/
namespace Coder.System.Authority.PeerReplay.Dispatch
open Ownership PeerSessions

@[coder_level 2] def grant (s : Book) (r : Request) : Grant :=
  ⟨(context s r).owner,0,(view s r).route.route.identity,(view s r).shell.active⟩

@[coder_level 3] def ready (s : Book) (r : Request) : Joint :=
  let g := grant s r
  let a : Selection := ⟨g.binding,s.answers.length,g.epoch,some (g.route,g.tools)⟩
  ⟨view s r,next (Ownership.initial a) Cases.begin⟩

@[coder_level 2] def question (s : Book) (r : Request) : Question :=
  {Cases.q with grant := grant s r}

@[coder_level 2] def request (s : Book) (r : Request) : Exchange :=
  ⟨question s r,0,(key s r).epoch⟩

@[coder_level 3] def reserved (s : Book) (r : Request) : Joint :=
  Cases.act (ready s r) (.reserve none (question s r))

variable {s : Book} {rs : List Request}

@[coder_level 3] theorem disk (rs : List Request) :
    (rs.foldl record start).lock.core.disk = Cases.disk := by
  suffices aux : ∀ s pre, Consistent s pre → (rs.foldl record s).lock.core.disk = s.lock.core.disk from
    aux start [] initial
  induction rs with
  | nil => exact fun _ _ _ => rfl
  | cons r rs ih =>
    intro s pre ok
    rw [List.foldl_cons,ih _ _ (preserve ok r),(acquired ok r).2.2]

@[coder_level 3] theorem valid (ok : Consistent s rs) (image : s.lock.core.disk = Cases.disk)
    (r : Request) : Valid (context s r) (ready s r) := by
  let g := grant s r
  let a : Selection := ⟨g.binding,s.answers.length,g.epoch,some (g.route,g.tools)⟩
  have co : Coherent (next (Ownership.initial a) Cases.begin) :=
    (Ownership.accepted (Ownership.start a) (a := Cases.begin) (t := next (Ownership.initial a) Cases.begin) rfl).2
  refine ⟨co,?_,rfl,?_⟩
  · change LockIdentity.Valid Cases.ctx.owner.descriptor Cases.ctx.config (takeLock s r)
    have eq := LockIdentity.stable Cases.ctx.owner.descriptor Cases.ctx.config s.lock ok.1 r.alias
    simp only [takeLock,LockIdentity.next]
    rw [eq]
    refine ⟨⟨?_,?_⟩,rfl⟩
    · change GoalResume.Consistent Cases.ctx.config s.lock.core.disk
      rw [image]; exact Cases.init.2.1.2
    · intro w h; cases h; exact ⟨rfl,rfl⟩
  · change some (g.route,g.tools) = policy (context s r) (view s r)
    have yes : held (context s r) (view s r) = true := beq_iff_eq.mpr (acquired ok r).1
    unfold policy; rw [yes]
    rfl

@[coder_level 3] theorem launchable (s : Book) (r : Request) :
    Step (context s r) (ready s r) (.work (.reserve none (question s r)) true) (reserved s r) ∧
    Step (context s r) (reserved s r) (.work (.send (request s r)) true)
      (Cases.act (reserved s r) (.send (request s r))) := by
  refine ⟨⟨trivial,?_,rfl⟩,⟨trivial,?_,rfl⟩⟩
  · change true = (issue (ready s r).writer none (question s r)).isSome
    simp only [issue]
    have eq : authority (ready s r).writer.selection = some (question s r).grant := rfl
    rw [eq,beq_self_eq_true]; rfl
  · have eq : (reserved s r).writer.outstanding = some {question := question s r} := by
      change (next (ready s r).writer (.reserve none (question s r))).outstanding = _
      simp only [next,attempt,issue]
      rw [show authority (ready s r).writer.selection = some (question s r).grant from rfl,beq_self_eq_true]
      rfl
    have policy : authority (reserved s r).writer.selection = some (question s r).grant := by
      change authority (next (ready s r).writer (.reserve none (question s r))).selection = _
      simp only [next,attempt,issue]
      rw [show authority (ready s r).writer.selection = some (question s r).grant from rfl,beq_self_eq_true]
      rfl
    simp [attempt,launch,eq,policy,request]

-- Only the exit-aware driver supplies an input to this composition. In
-- particular the bookkeeping fold alone cannot manufacture a participant.
@[coder_level 3] theorem participant (es : List Lifetime.Input) (pre : List Request)
    (r : Request) (tail : List Request)
    (chosen : (Lifetime.take start (fun _ => false) es).map Lifetime.Input.request = pre ++ r :: tail) :
    let s := pre.foldl record start
    let c := context s r
    let g := grant s r
    let u := ready s r
    let v := reserved s r
    let w := Cases.act v (.send (request s r))
    admissible s r = true ∧ Valid c u ∧ Valid c v ∧ Valid c w ∧
    u.writer.selection.checkpoint = pre.length ∧
    Step c u (.work (.reserve none (question s r)) true) v ∧
    Step c v (.work (.send (request s r)) true) w ∧
    Authority.Current c u g ∧ Authority.Current c v g ∧
    g.binding.lease.epoch = pre.length + 1 ∧
    (g.tools = true → ∃ e ∈ pre ++ [r], Allowed e) := by
  intro s c g u v w
  have co : Consistent s pre := history pre
  have init : Valid c u := valid co (disk pre) r
  have check := (Lifetime.agrees start (fun _ => false) es).1
  rw [chosen] at check
  have allowed := (reconciled (pre ++ r :: tail)).2.2 pre r tail check
  obtain ⟨reserve,send⟩ := launchable s r
  have ⟨before,first⟩ := (Authority.safe c Cases.disk).transition u
    (.work (.reserve none (question s r)) true) v init reserve
  have ⟨after,last⟩ := (Authority.safe c Cases.disk).transition v
    (.work (.send (request s r)) true) w first send
  have count : s.answers.length = pre.length := by
    rw [co.2.2.2.2.2.2.2.1,co.2.2.2.2.2.1,List.length_range']
  exact ⟨allowed.1,init,first,last,count,reserve,send,before.2,after.2,
    congrArg Nat.succ co.2.2.1,fun on => allowed.2.2 (by
      change (policy c (view s r)).any Prod.snd = true
      rw [← show u.writer.selection.policy = policy c (view s r) from init.2.2.2]
      exact on)⟩

end Coder.System.Authority.PeerReplay.Dispatch
