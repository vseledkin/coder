import Coder.System.Transfer
import Coder.System.LockIdentity

/-! Recovery establishes the lease's initial obligation. Every refinement
of that ledger inherits the protected floor, including rejections and steps
which are silent at the lease boundary. A committed attempt can still be a
refused provider call. -/
namespace Coder.System.Transfer
open GoalResume

@[coder_level 2] theorem schedule {c first t}
    (reach : Reachable (Lease.system c first) t) :
    ∃ xs : List Lease.Action, xs.foldl (Lease.next c) {disk := first} = t := by
  induction reach with
  | start init => exact ⟨[],init.1.symm⟩
  | @next s a t _ step ih =>
    obtain ⟨xs,rfl⟩ := ih
    exact ⟨xs ++ [a],by rw [List.foldl_append]; exact step⟩

variable {c : Session.Config} {s : Session.State} {b : Reservation.Binding} {p : Image.Pending}

@[coder_level 3] def seed (c : Session.Config) (s : Session.State) (b : Reservation.Binding)
    (p : Image.Pending) (cut : Recovery.Cut) (prior : List Nat) (model : Nat) : Saved :=
  saved (Image.load c (Recovery.interrupt (b.job c s) cut) p) prior model

variable (source : Reachable (Reservation.system c) (.held s b p))
    (cut : Recovery.Cut) (prior : List Nat) (model : Nat) (matched : prior.length = s.bill.calls)

include source matched in
@[coder_level 4] theorem start (fd : LockIdentity.Identity) :
    let first := seed c s b p cut prior model
    Reachable (LockIdentity.system fd c first) ⟨{disk := first},none⟩ := by
  intro first
  exact .start ⟨rfl,(transfer c source cut prior model matched []).1⟩

include source matched in
@[coder_level 4] theorem projected {S E : Type} {m : Machine S E}
    (proj : Projection m (Lease.system c (seed c s b p cut prior model)))
    {t} (reach : Reachable m t) :
    let d := (proj.state t).disk
    prior ++ [model] <+: d.models ∧
    (Session.posted c s b.receipt).goal.used ≤ d.state.goal.used ∧
    ∀ a : Restart, ∀ limit, a.cap = some limit →
      (b.receipt.charge = none ∨ limit ≤ s.bill.cost + s.bill.extra +
        max (b.receipt.charge.getD 0) (b.receipt.quote.getD 0)) →
      restart c d a = d := by
  intro d
  obtain ⟨xs,path⟩ := schedule (proj.reachable reach)
  unfold d
  rw [← path]
  have inv := transfer c source cut prior model matched xs
  exact ⟨inv.2.1,inv.2.2.1,fun a limit cap barrier =>
    (capped c source cut prior model matched xs a limit cap barrier).2.2⟩

-- No matter which terminal submits: even a valid sampled key cannot
-- override an exhausted or unknown budget. Stale keys cannot commit.
include source matched in
@[coder_level 4] theorem attempt {fd t}
    (reach : Reachable (LockIdentity.system fd c (seed c s b p cut prior model)) t)
    (key : Lease.Key) (a : Restart) (limit : Nat) (cap : a.cap = some limit)
    (barrier : b.receipt.charge = none ∨ limit ≤ s.bill.cost + s.bill.extra +
        max (b.receipt.charge.getD 0) (b.receipt.quote.getD 0)) :
    let out := LockIdentity.apply fd c t (.commit key a)
    out.2.core.disk = t.core.disk ∧
    ((out.1 = .lease .committed ∧ t.evidence = some (key,fd) ∧ out.2.evidence = none) ∨
      (out.1 = .lease .stale ∧ out.2 = t)) := by
  intro out
  have ok : LockIdentity.Valid fd c t := (LockIdentity.safe fd c _).reachable reach
  have stop : restart c t.core.disk a = t.core.disk :=
    (projected source cut prior model matched (LockIdentity.projection fd c _) reach).2.2 a limit cap barrier
  by_cases current : t.core.held.map Lease.Writer.key = some key
  · obtain ⟨w,h,rfl⟩ := Option.map_eq_some_iff.mp current
    have latest := (ok.1.2 w h).1
    simp [out,LockIdentity.apply,LockIdentity.finish,Lease.apply,h,latest,stop,ok.2]
  · have stale := LockIdentity.stale fd c t key a current
    exact ⟨congrArg (fun x => x.2.core.disk) stale, .inr ⟨congrArg Prod.fst stale,congrArg Prod.snd stale⟩⟩

-- A real post, then an idle replacement refusal and an old-key attempt.
-- The fresh key is accepted by the lock, but no capped posting follows.
@[coder_level 4] theorem sampled (graph : Bool) :
    let j := Recovery.fixture
    let cfg := j.config
    let b := Reservation.sample
    let p := Image.capture j
    let first := seed cfg j.source b p .recorded [] 0
    let fd := LockIdentity.Identity.mk 3 41
    let k := Lease.Key.mk 7 1
    let k' := Lease.Key.mk 7 2
    let pay := Restart.mk graph 1 44 none (billed .pause 2)
    let probe := Restart.mk graph 2 45 (some 1000000000) (billed .complete 1)
    let initial : LockIdentity.State := ⟨{disk := first},none⟩
    let charged := restart cfg first pay
    let ready : LockIdentity.State :=
      ⟨{disk := charged,epoch := 2,held := some ⟨k',charged⟩},some (k',fd)⟩
    Reachable (LockIdentity.system fd cfg first) initial ∧
    LockIdentity.Trace fd cfg first initial [(.reclaim 7 (.path fd),.lease (.acquired k)),
      (.commit k pay,.lease .committed),(.reclaim 7 (.path ⟨3,42⟩),.replaced),
      (.reclaim 7 (.path fd),.lease (.acquired k')),(.commit k pay,.lease .stale)] ready ∧
    calls ready.core.disk = 2 ∧ ready.core.disk.state.goal.used = 54 ∧
    LockIdentity.apply fd cfg ready (.commit k' probe) =
      (.lease .committed,⟨{disk := charged,epoch := 2},none⟩) := by
  intro j cfg b p first fd k k' pay probe initial charged ready
  have src : Reachable (Reservation.system cfg) (.held j.source b p) := Reservation.witnesses.2.1
  have init := start src .recorded [] 0 rfl fd
  have run : LockIdentity.Trace fd cfg first initial [(.reclaim 7 (.path fd),.lease (.acquired k)),
      (.commit k pay,.lease .committed),(.reclaim 7 (.path ⟨3,42⟩),.replaced),
      (.reclaim 7 (.path fd),.lease (.acquired k')),(.commit k pay,.lease .stale)] ready := by
    iterate 5 refine LockIdentity.record fd cfg first rfl ?_
    exact .nil
  have reach : Reachable (LockIdentity.system fd cfg first) ready := by
    exact Execution.reachable run init
  have stopped := (attempt src .recorded [] 0 rfl reach k' probe 1000000000 rfl (.inl rfl)).1
  have stop : restart cfg charged probe = charged := stopped
  refine ⟨init,run,?_,?_,?_⟩
  · unfold ready charged; rw [restart,submit_eq]; rfl
  · unfold ready charged; rw [restart,submit_eq]; rfl
  · simp [ready,LockIdentity.apply,LockIdentity.finish,Lease.apply,stop]

end Coder.System.Transfer
