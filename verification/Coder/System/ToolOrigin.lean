import Coder.Sigil.TerminalGuard
import Coder.System.GoalBatch
import Coder.System.GoalMeter

/-! A borrowed graph terminal with an active goal. The host supplies the
launch, idle menu history, enclosing declarations and identity samples. The
model supplies decoded calls, never the workspace dispatcher. This projection
covers recognized names only, with fresh call IDs and successful storage. -/
namespace Coder.System.ToolOrigin
open SigilWorkspace (attenuate dispatch)
open SigilTerminalGuard (Identity live admit)
open GoalBatch (Call Batch)

@[coder_level 2] structure Host where
  request : SigilTerminalGuard.Request
  held : Identity
  reserve : Identity
  execute : Identity
  saved : BashGrants.Grants
  picks : List Bool
  frames : List Bool

@[coder_level 2] def selected (h : Host) :=
  h.picks.foldl (SigilTerminalAgent.tools .graph h.held.session)
    (SigilTerminalAgent.fresh .graph h.held.session h.saved)

@[coder_level 2] def offered (h : Host) :=
  h.frames.foldl attenuate (live (admit h.request && (selected h).active) h.held h.held)

@[coder_level 2] def release (h : Host) :=
  let observed := live (selected h).active h.held
  dispatch (dispatch (offered h) (observed h.reserve)) (observed h.execute)

-- These are workspace projections, not admission decisions. In particular
-- a stale sample must not fall back to an accepted goal-only action.
@[coder_level 3] theorem authority (h : Host) :
    (selected h).grants = h.saved ∧
    (release h = .workspace ↔ admit h.request ∧ h.picks.getLast?.getD true = true ∧ false ∉ h.frames ∧
      h.held = h.reserve ∧ h.held = h.execute) := by
  obtain ⟨_,saved,on,_⟩ := SigilTerminalAgent.grant_isolation h.held.session h.saved h.picks
  refine ⟨saved,?_⟩
  change (selected h).active = _ at on
  rw [release,SigilWorkspace.recheck,SigilWorkspace.recheck,offered,
    SigilWorkspace.no_escalation,on]
  by_cases omitted : false ∈ h.frames <;>
    simp [omitted,live] <;> grind

@[coder_level 0] def name : Call → Option SigilGoal.Tool
  | .read => some .read
  | .update _ => some .update
  | .shell _ => some .shell
  | .invalid => none

@[coder_level 3] def tools (h : Host) (s : Session.State) :=
  SigilGoal.offer (admit h.request && decide (false ∉ h.frames) && s.goal.status == .active)
    (offered h == .workspace)

-- None denotes no accepted tool execution here, not cancellation of usage.
-- Check the entire list before folding even its first update. The frame
-- restriction applies to *all* tools, not just the Bash component.
@[coder_level 3] def checked (h : Host) (c : Session.Config) (s : Session.State)
    (r : Session.Receipt) (cs : List Call) : Option Batch :=
  let names := cs.filterMap name
  if admit h.request ∧ h.held.session = c.owner ∧ h.request.limit = c.limit ∧
      s.pending ∧ s.goal.status = .active ∧ false ∉ h.frames ∧ cs ≠ [] ∧
      names.length = cs.length ∧ SigilGoal.accepts (tools h s) names ∧
      h.held = h.reserve ∧ h.held = h.execute then
    some (GoalBatch.run s.goal r.amount (release h == .workspace) {} cs)
  else none

-- Recover an actual command position even if several commands use the
-- same label. Later goal updates cannot justify an earlier launch.
@[coder_level 2] theorem locate (g : Goal.State) (n : Option Nat) (shell : Bool)
    (b : Batch) (cs : List Call) (id : Nat)
    (ran : id ∈ (GoalBatch.run g n shell b cs).launches) :
    id ∈ b.launches ∨ ∃ pre post, cs = pre ++ .shell id :: post ∧ shell = true ∧
      (GoalBatch.preview g n (GoalBatch.run g n shell b pre)).status = .active := by
  induction cs generalizing b with
  | nil => exact .inl ran
  | cons a cs ih =>
    rcases ih (GoalBatch.perform g n shell b a) ran with now|⟨pre,post,split,ok,active⟩
    · cases a with
      | shell j =>
        simp only [GoalBatch.perform] at now
        split at now
        · rename_i ok
          rcases List.mem_cons.mp now with same|old
          · subst j
            have hit := (GoalBatch.dispatch_iff g n shell b id).mp (by simp [GoalBatch.perform,ok])
            exact .inr ⟨[],cs,rfl,hit⟩
          · exact .inl old
        · exact .inl now
      | _ =>
        left
        simp only [GoalBatch.perform] at now
        try split at now
        all_goals exact now
    · exact .inr ⟨a::pre,post,by rw [split]; rfl,ok,active⟩

variable {h : Host} {c : Session.Config} {s : Session.State} {r : Session.Receipt}
    {cs : List Call} {b : Batch}

@[coder_level 3] theorem origin (hit : checked h c s r cs = some b) (id : Nat)
    (ran : id ∈ b.launches) :
    admit h.request ∧ h.request.bash ∧ h.held.session = c.owner ∧
    h.request.limit = c.limit ∧ s.pending ∧ s.goal.status = .active ∧ release h = .workspace ∧
    h.picks.getLast?.getD true = true ∧ false ∉ h.frames ∧
    h.held = h.reserve ∧ h.held = h.execute ∧
    ∃ pre post, cs = pre ++ .shell id :: post ∧
      (GoalBatch.preview s.goal r.amount (GoalBatch.run s.goal r.amount true {} pre)).status = .active := by
  simp only [checked] at hit
  split at hit
  · rename_i ok
    cases hit
    rcases locate _ _ _ _ _ _ ran with impossible|⟨pre,post,word,yes,active⟩
    · contradiction
    obtain ⟨_,on,frames,reserve,execute⟩ := (authority h).2.mp (beq_iff_eq.mp yes)
    obtain ⟨admitted,owner,limit,waiting,live,_⟩ := ok
    obtain ⟨_,_,_,_,_,_,_,_,bash,_⟩ := SigilTerminalGuard.explicit h.request admitted
    rw [yes] at active
    exact ⟨admitted,bash,owner,limit,waiting,live,beq_iff_eq.mp yes,on,frames,reserve,execute,
      pre,post,word,active⟩
  · contradiction

@[coder_level 3] theorem mixed (only : offered h ≠ .workspace) (id : Nat)
    (mem : Call.shell id ∈ cs) : checked h c s r cs = none := by
  have blocked : SigilGoal.accepts (tools h s) (cs.filterMap name) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    have member : SigilGoal.Tool.shell ∈ cs.filterMap name := List.mem_filterMap.mpr ⟨_,mem,rfl⟩
    have bad := (List.all_eq_true.mp yes) _ member
    simp [tools,SigilGoal.no_shell_escalation,only] at bad
  simp [checked,blocked]

-- Decode can refuse, not promote. A successful result is exactly the
-- ordered kernel under the pre-decode offer, including the goal-only case.
@[coder_level 3] theorem no_upgrade (hit : checked h c s r cs = some b) :
    release h = offered h ∧ (selected h).grants = h.saved ∧
    (∀ id, Call.shell id ∈ cs → offered h = .workspace) ∧
    b = GoalBatch.run s.goal r.amount (offered h == .workspace) {} cs := by
  have only (id : Nat) (mem : Call.shell id ∈ cs) : offered h = .workspace := by
    by_cases absent : offered h = .workspace
    · exact absent
    rw [mixed absent id mem] at hit; contradiction
  simp only [checked] at hit
  split at hit
  · rename_i ok
    obtain ⟨admitted,_,_,_,_,frames,_,_,_,first,last⟩ := ok
    have eq : release h = offered h := by
      simp [release,offered,SigilWorkspace.no_escalation,admitted,frames,
        ← first,← last,SigilWorkspace.dispatch]
    rw [eq] at hit
    exact ⟨eq,(authority h).1,only,(Option.some.inj hit).symm⟩
  · contradiction

-- Even the underlying ordered kernel, if considered without name filtering,
-- has no shell execution after an idle Disable, for any saved native grant.
@[coder_level 3] theorem disabled (off : h.picks.getLast?.getD true = false)
    (c : Session.Config) (s : Session.State) (r : Session.Receipt) (cs : List Call) :
    offered h = .none ∧ release h ≠ .workspace ∧
    (GoalBatch.run s.goal r.amount (release h == .workspace) {} cs).launches = [] ∧
    (∀ id, Call.shell id ∈ cs → checked h c s r cs = none) := by
  have down : (selected h).active = false :=
    (SigilTerminalAgent.grant_isolation h.held.session h.saved h.picks).2.2.1.trans off
  have no : offered h = .none := by
    simp [offered,SigilWorkspace.no_escalation,down,live]
  have denied : release h ≠ .workspace := fun yes => by
    have on := ((authority h).2.mp yes).2.1
    rw [off] at on; contradiction
  refine ⟨no,denied,?_,fun id hit => mixed (by rw [no]; decide) id hit⟩
  exact GoalBatch.no_launch _ _ _ cs {} (.inl (by simp [denied]))

namespace Controls
open Session

-- One graph admission, irrespective of any saved native Bash grant.
@[coder_level 1] def terminal (saved : BashGrants.Grants) (picks : List Bool) : Host :=
  let k := (fixture 100).owner
  let pin : Identity := ⟨k,2,3,4⟩
  ⟨{SigilTerminalGuard.valid with limit := (fixture 100).limit},pin,pin,pin,
    saved,picks,[true]⟩

@[coder_level 4] theorem witness (saved : BashGrants.Grants) :
    let c := fixture 100
    let r := measured .complete
    let cs := [Call.shell 0,.update .complete,.shell 1]
    let on := terminal saved []
    let off := terminal saved [false]
    ∃ s, Reachable (machine c) s ∧ s.pending = true ∧
      (selected off).grants = saved ∧
      tools off s = [.read,.update] ∧ tools on s = [.shell,.read,.update] ∧
      checked off c s r [.read,.update .complete] = some {reads := 1,request := .complete} ∧
      checked off c s r [.update .complete,.shell 1] = none ∧
      checked off c s r cs = none ∧
      checked {on with reserve := {on.held with directory := 7}} c s r cs = none ∧
      checked {on with execute := {on.held with connection := 5}} c s r cs = none ∧
      checked {on with frames := [true,false,true]} c s r [.read] = none ∧
      ∃ b, checked on c s r cs = some b ∧ b.launches = [0] ∧ b.request = .complete ∧
        let done := posted c s {r with update := b.request}
        Reachable (machine c) done ∧ done.bill.calls = s.bill.calls + 1 ∧
        ticket c done = none ∧ nativeTicket c done = none := by
  intro c r cs on off
  obtain ⟨s,reach,waiting,ran,_⟩ := GoalBatch.witnesses
  have active := (balanced c reach).1 waiting
  have before : (GoalBatch.run s.goal r.amount true {} [.shell 0]).request = .progress := by
    simp [GoalBatch.run,GoalBatch.perform]; split <;> rfl
  have req := (GoalBatch.ordered_cut s.goal r.amount true [.shell 0] [.shell 1] .complete before rfl).1
  obtain ⟨_,post,count,_,stop⟩ :=
    GoalBatch.post_cut true c s r reach waiting [.shell 0] [.shell 1] .complete before rfl
  refine ⟨s,reach,waiting,rfl,?_,?_,?_,?_,?_,?_,?_,?_,
    GoalBatch.run s.goal r.amount true {} cs,?_,ran,req,post,count,stop⟩
  all_goals simp only [checked,tools,active,waiting]; rfl

end Controls
end Coder.System.ToolOrigin
