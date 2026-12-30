import Coder.System.PeerGrant
import Coder.System.RouteSelection

/-! Challenge stronger interpretations of the single-owner monitor. A peer
store operation lies outside this machine. Local settlement after release
is not a commit, and a refresh need not be a live consent edge. -/
namespace Coder.System.Authority.Limits

-- This invariant concerns only the fixed system, not the peer pool.
@[coder_level 3] theorem fixed {c : Context} {seed : GoalResume.Saved} {s : Joint}
    (h : Reachable (system c seed) s) :
    s.env.shell.active = true → s.env.shell.grants c.owner.root.record = some s.env.route.route.identity := by
  induction h with
  | @start s i => rw [i.2.2]; simp
  | @next s e t _ step ih =>
    change Step c s e t at step
    cases e with
    | inspect => rw [step.2]; exact ih
    | work => rw [step.2.2]; exact ih
    | lock =>
      simp only [Step,sample] at step
      obtain ⟨_,hit⟩ := step
      split at hit <;> cases hit <;> exact ih
    | choose o a r =>
      simp only [Step,sample] at step
      split at step
      · cases step
        cases a with
        | trust => exact ih
        | shell w p =>
          cases w <;> cases p <;> cases live : s.env.shell.active <;>
            simp [refresh,decideAt,BashGrants.menu,BashGrants.write,live] <;> exact ih live
        | switch a =>
          simp only [refresh,decideAt]
          split
          · rename_i same; rw [same]; exact ih
          · simp
      · cases step; exact ih

open Cases in
@[coder_level 3] theorem validNotReachable : Valid ctx (PeerGrant.forget ctx pending) ∧
    ¬ Reachable (system ctx disk) (PeerGrant.forget ctx pending) ∧
    (Ownership.launch (PeerGrant.forget ctx pending).writer x).isSome = true := by
  refine ⟨(PeerGrant.local_only ((safe ctx disk).reachable Cases.split.1)).1,?_,rfl⟩
  intro h
  have bad : (none : Option Nat) = some 31 := fixed h rfl
  cases bad

open Cases

-- Take the common prefix only up to the enabled, idle state.
@[coder_level 4] theorem differentReturn :
    let a := Connection.Attempt.mk ⟨37,.responses,2,false⟩ .confirmed true true
    let b := Connection.Attempt.mk start.env.route.route .confirmed true true
    let away := consent ctx enabled .terminal (.switch a)
    let back := consent ctx away .terminal (.switch b)
    let restored := ConsentPath.run (RouteSelection.site ctx) (RouteSelection.snapshot enabled.env) [.connect a,.connect b]
    Trace ctx disk start [
      .lock (.reclaim 8 (.path ctx.owner.descriptor)) (.lease (.acquired ctx.owner.lease)) (some none),
      .choose .terminal (.trust true) (some (some (31,false))),
      .choose .terminal (.shell true true) (some (some (31,true))),
      .choose .terminal (.switch a) (some (some (37,false))),
      .choose .terminal (.switch b) (some (some (31,false)))] back ∧
    back.env.route = restored.session ∧ back.env.shell.grants = restored.chat.grants ∧
    back.env.shell.active = false ∧ restored.chat.active = true := by
  intro a b away back restored
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  exact .cons (t := locked) ⟨rfl,rfl⟩ (.cons (t := trusted) rfl (.cons (t := enabled) rfl
    (.cons (t := away) rfl (.cons (t := back) rfl .nil))))

-- The writer can still post an existing debt locally after lease loss.
@[coder_level 4] theorem localPosting :
    let free := LockIdentity.next ctx.owner.descriptor ctx.config flight.env.lock (.idle ctx.owner.lease)
    let old := refresh ctx flight {flight.env with lock := free}
    let closed := act (act old (.response x (.paid answer))) .settle
    Trace ctx disk pending [.work (.send x) true,
      .lock (.idle ctx.owner.lease) (.lease .abandoned) (some none),
      .work (.response x (.paid answer)) true,.work .settle true] closed ∧
    closed.env.lock.core.held = none ∧ closed.env.lock.core.disk = disk ∧
    closed.writer.journal = [answer] ∧ closed.writer.goal.meter.bill.calls = 1 := by
  intro free old closed
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  exact .cons (t := flight) Cases.split.2.1 (.cons (t := old) ⟨rfl,rfl⟩
    (.cons (t := act old (.response x (.paid answer))) ⟨trivial,rfl,rfl⟩
      (.cons (t := closed) ⟨trivial,rfl,rfl⟩ .nil)))


-- A redundant dialog choice is a resample in Authority, not a grant edge.
@[coder_level 3] theorem redundant :
    let ev := Event.choose .terminal (.shell true true) (some (some (31,true)))
    let t := consent ctx pending .terminal (.shell true true)
    Step ctx pending ev t ∧ Enables ev ∧ pending.env.shell.active = true ∧
    t.env.shell = pending.env.shell ∧ t.writer.outstanding = pending.writer.outstanding ∧
    (Ownership.launch pending.writer x).isSome = true ∧ Ownership.launch t.writer x = none :=
  ⟨rfl,⟨_,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩

end Coder.System.Authority.Limits
