import Coder.System.TerminalRecheck
import Coder.System.LaunchPayment

/-! Relate the ordered, paid batch projection to the finer host checks.
Only connection or saved-bit edits are allowed at these samples; path,
route, device and in-memory binding stability are not inferred. One Bash
call in the active-goal profile with room at the preview. The shell and
ledger are projections, not a claim about physical spawn success. -/
namespace Coder.System.LaunchBridge
open TerminalRecheck
open LaunchWindow (check call finish reopen)

-- The coarse coordinates retain session, inode labels and connection.
-- These remaining coordinates must be supplied by the environment.
@[coder_level 2] def Fixed (p : Site) (x : Paths) : Prop :=
  x.path = p.path ∧ x.directory.dev = p.binding.root.directory.dev ∧
  x.cwd = p.binding.workspace.cwd ∧ x.canonical = x.cwd ∧
  x.workspace.dev = p.binding.workspace.directory.dev ∧ x.savedCwd = x.cwd ∧
  x.savedRoute = p.route

@[coder_level 2] theorem project {p : Site} {x : Paths} (ok : Fixed p x) :
    check .graph (ToolOrigin.selected (initial p)).active (pin p) (seen x) = launch p x := by
  obtain ⟨a,b,c,d,e,f,g⟩ := ok
  simp [check,launch,a,b,c,d,e,f,g]

@[coder_level 1] def observed (t : Turn) (x : Samples) : LaunchWindow.Sample :=
  ⟨t.id,seen x.before,seen x.final,x.stop == .afterHook⟩

@[coder_level 3] def disk (p : Site) (t : Turn) (x : Samples) (stamp : Nat) :=
  let r := LaunchWindow.Reservation.mk stamp t.receipt [observed t x]
  finish .graph (ToolOrigin.selected (initial p)).active (pin p) (seen x.perform.paths) r t.state.bill

@[coder_level 2] def Stable (p : Site) (x : Samples) : Prop :=
  x.perform.action = .workspaceGoal ∧ x.perform.sid = p.binding.root.record ∧
  x.perform.route = p.route ∧ x.perform.connection = p.connection ∧
  x.perform.agent = (ToolOrigin.selected (initial p)).active ∧ Fixed p x.perform.paths ∧
  Fixed p x.before ∧ Fixed p x.final ∧ (x.stop = .clear ∨ x.stop = .afterHook)

@[coder_level 2] theorem perform {p : Site} {x : Samples} (fixed : Stable p x) :
    check .graph (ToolOrigin.selected (initial p)).active (pin p) (seen x.perform.paths) =
      validate p x.perform := by
  obtain ⟨a,b,c,d,e,f,_⟩ := fixed
  rw [project f]; simp [validate,a,b,c,d,e]

@[coder_level 2] theorem command {p : Site} {x : Samples} (fixed : Stable p x) (t : Turn) :
    call .graph (ToolOrigin.selected (initial p)).active (pin p) (observed t x) = .ran ↔
      shell p x = .spawnGate := by
  obtain ⟨_,_,_,_,_,_,b,f,stop⟩ := fixed
  rw [call]; simp only [observed,project b,project f]
  rcases stop with eq|eq <;> simp [shell,eq] <;> grind

@[coder_level 3] theorem square {p : Site} {t : Turn} {x : Samples}
    (a : accepted p t) (r : validate p x.reserve) (fixed : Stable p x)
    (clear : t.state.cancelled = false)
    (go : (GoalBatch.preview t.state.goal t.receipt.amount {}).status = .active) (stamp : Nat) :
    let d := disk p t x stamp
    let u := reopen d
    (d.pending.isSome ↔ (effects (run p t x)).tail = .retained) ∧
    (LaunchWindow.Mark.effect t.id ∈ u.audit ↔ run p t x = .spawnGate) ∧
    u.bill.last = some stamp ∧ u.bill.entries = 1 ∧ u.ledger = (Session.posted t.config t.state t.receipt).bill ∧
    u.audit = d.audit ∧ u.tail = d.tail ∧ reopen u = u := by
  intro d u
  let job := LaunchWindow.Reservation.mk stamp t.receipt [observed t x]
  have pay := LaunchWindow.paid .graph (ToolOrigin.selected (initial p)).active (pin p)
    (seen x.perform.paths) job t.state.bill
  obtain ⟨_,posted,one,same,_,_,_,audit,tail,idem⟩ := pay
  refine ⟨?_,?_,same,one,posted,audit,tail,idem⟩
  · rw [(rejected (x := x) a).2.1]
    cases ok : validate p x.perform <;>
      simp [d,disk,finish,perform fixed,r,ok,LaunchWindow.hold,LaunchWindow.merge]
  · change LaunchWindow.Mark.effect t.id ∈ (reopen d).audit ↔ _
    rw [(LaunchWindow.passive d).2.1]
    by_cases live : validate p x.perform = true
    · rw [(shell_cut a r live clear go).1,← command fixed t]
      simp only [d,disk,finish,LaunchWindow.run,perform fixed,live,↓reduceIte,
        LaunchWindow.merge,LaunchWindow.hold,LaunchWindow.effects,LaunchWindow.batch]
      cases eq : call .graph (ToolOrigin.selected (initial p)).active (pin p) (observed t x) <;>
        simp [observed]
    · simp [d,disk,finish,LaunchWindow.run,perform fixed,live,gate_iff]

end Coder.System.LaunchBridge
