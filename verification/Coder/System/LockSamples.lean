import Coder.System.PrefixSafety

/-! A separate, non-writing try-lock probe. We predict availability at
individual cuts, not continuous physical ownership. Successful probes are
immediately released: only the foreground writer receives ghost keys.
The lock's initial disk is a fixed authority projection, not the transcript. -/
namespace Coder.System.Authority.BoundRequest
open EnrolledWriter (waiting ctx)
variable (j : Job)

@[coder_level 2] def unlocked : LockIdentity.State :=
  let c := ctx j.profile
  LockIdentity.next c.owner.descriptor c.config (closed j).env.lock (.idle c.owner.lease)

@[coder_level 1] def probe (c : Context) (l : LockIdentity.State) : Nat :=
  let fd := c.owner.descriptor
  match (LockIdentity.apply fd c.config l (.reclaim (c.owner.lease.process+1) (.path fd))).1 with
  | .lease (.acquired _) => 1
  | .lease .busy => 2
  | _ => 0

@[coder_level 3] theorem unlock :
    let c := ctx j.profile
    let s := closed j
    LockIdentity.apply c.owner.descriptor c.config s.env.lock (.idle c.owner.lease) =
      (.lease .abandoned,unlocked j) ∧
    (unlocked j).core.held = none ∧ (unlocked j).evidence = none ∧
    s.writer.outstanding = none ∧ s.writer.journal = [paid j] ∧
    ∀ xs t, LockIdentity.Trace c.owner.descriptor c.config (EnrolledWriter.seed j.profile)
      (unlocked j) xs t → ∀ e, LockIdentity.apply c.owner.descriptor c.config t
        (.commit c.owner.lease e) = (.lease .stale,t) := by
  intro c s
  have live := (execute j).2.2
  have ok : Valid c s := ((BorrowTrace.safe j.profile).reachable live).1
  have held : s.env.lock.core.held = some ⟨c.owner.lease,EnrolledWriter.seed j.profile⟩ := rfl
  obtain ⟨yes,free,no,_,_,retired⟩ := LockIdentity.after_idle c.owner.descriptor c.config
    (EnrolledWriter.seed j.profile) ok.2.1 _ held
  have done : s.writer = WriterTurn.done (sel j) j.text j.budget (paid j) := (chain j).2.2.2.2
  rw [done]
  exact ⟨yes,free,no,rfl,rfl,retired⟩

@[coder_level 3] def samples :=
  let c := ctx j.profile
  [(waiting j.profile).env.lock,(sentAt j).env.lock,(debt j).env.lock,
    (debt j).env.lock,unlocked j].map (probe c)

@[coder_level 3] theorem availability : samples j = [1,2,2,2,1] := by
  have free := (unlock j).2.1
  let c := ctx j.profile
  have yes (l : LockIdentity.State) (h : l.core.held = none) : probe c l = 1 := by
    simp only [probe,LockIdentity.stable _ _ _ h]
  have busy (l : LockIdentity.State) (h : l.core.held ≠ none) : probe c l = 2 := by
    simp only [probe,LockIdentity.busy _ _ _ h]
  have post : probe c (sentAt j).env.lock = 2 := busy _ (by intro h; cases h)
  have block : probe c (debt j).env.lock = 2 := post
  have idle : probe c (waiting j.profile).env.lock = 1 := yes _ rfl
  simp only [samples,List.map_cons,List.map_nil]
  rw [
    idle,post,block,yes _ free]

end Coder.System.Authority.BoundRequest
