import Coder.System.EnrolledWriter
import Coder.System.LaunchBridge

/-! Bind the graph's actual offer to the writer. Epoch labels are attached by
projection from a borrowed writer; they are not observations by Rust. -/
namespace Coder.System.Authority.EnrolledWriter
open TerminalRecheck (initial Check Turn Samples validate accepted)

variable (b : Profile) (xs : List Enroll.Input) (frames : List Bool)

@[coder_level 3] theorem offer (s : Session.State) (active : s.goal.status = .active)
    (plain : false ∉ frames) :
    ToolOrigin.tools (initial (site b xs frames)) s = SigilGoal.offer true (grant b xs).tools := by
  have permit := (Enroll.frame (enrolled b xs)).2.1
  have chosen := Enroll.selected b.host xs frames b.eligible
  change ToolOrigin.selected (initial (site b xs frames)) = _ at chosen
  rw [ToolOrigin.tools,ToolOrigin.offered,SigilWorkspace.no_escalation,chosen]
  have req : (initial (site b xs frames)).request = b.host.request := rfl
  have fs : (initial (site b xs frames)).frames = frames := rfl
  rw [req,fs]
  simp only [permit,plain,active,grant,environment]
  cases eq : (Enroll.screen b.host xs).chat.active <;> simp [SigilTerminalGuard.live] <;> rfl

@[coder_level 3] theorem permits (t : Turn) (cfg : t.config = b.cfg)
    (pending : t.state.pending) (active : t.state.goal.status = .active) :
    accepted (site b xs frames) t ↔ (grant b xs).tools ∧ false ∉ frames := by
  have permit := (Enroll.frame (enrolled b xs)).2.1
  have own : (TerminalRecheck.pin (site b xs frames)).session = t.config.owner := by
    rw [cfg,b.owner]; rfl
  have lim : (site b xs frames).request.limit = t.config.limit := by rw [cfg,b.limit]; rfl
  have adm : SigilTerminalGuard.admit (site b xs frames).request = true := permit
  have fs : (site b xs frames).frames = frames := rfl
  by_cases clean : false ∉ frames
  · rw [accepted,offer b xs frames _ active clean]
    cases bit : (grant b xs).tools <;>
      simp [SigilGoal.accepts,SigilGoal.offer,adm,own,lim,pending,active,fs,clean] <;> decide
  · simp [accepted,fs,clean]

-- Attach the unchanged selection's ghost label to a host sample. The two
-- borrowed phases read the same writer, even when their path reads differ.
@[coder_level 2] def tag (sel : Ownership.Selection) (x : Check) := {x with epoch := sel.epoch}

@[coder_level 2] def label (sel : Ownership.Selection) (a : Samples) : Samples :=
  {a with reserve := tag sel a.reserve,perform := tag sel a.perform}

@[coder_level 3] theorem erase (p : TerminalRecheck.Site) (t : Turn) (a : Samples)
    (sel : Ownership.Selection) :
    TerminalRecheck.run p t (label sel a) = TerminalRecheck.run p t a := rfl

@[coder_level 3] theorem monitor_eq (x : Check) (live : validate (site b xs frames) x) :
    TerminalRecheck.monitor (site b xs frames) (tag (selection b xs) x) = selection b xs := by
  have r := ((TerminalRecheck.validated _ _).mp live).2.2.1
  have chosen := Enroll.selected b.host xs frames b.eligible
  change ToolOrigin.selected (initial (site b xs frames)) = _ at chosen
  rw [TerminalRecheck.monitor,chosen]
  unfold tag
  simp only [r]
  rfl

@[coder_level 3] theorem no_substitute (x : Check) (live : validate (site b xs frames) x) :
    Ownership.authority (TerminalRecheck.monitor (site b xs frames) x) = some (grant b xs) ↔
      x.epoch = epoch b xs := by
  let y := tag (selection b xs) x
  have ok : validate (site b xs frames) y := live
  have m : Ownership.authority (TerminalRecheck.monitor (site b xs frames) y) = some (grant b xs) := by
    rw [show TerminalRecheck.monitor _ y = selection b xs from monitor_eq b xs frames x live]; rfl
  rw [← m]; exact TerminalRecheck.same_iff ok live

end Coder.System.Authority.EnrolledWriter
