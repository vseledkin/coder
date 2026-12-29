import Coder.System.BorrowedOffer
import Coder.System.WriterTurn

/-! Fresh singleton WorkspaceGoal prefix, not a test for whether *any* request
may run. In particular a disabled terminal may still send a goal-only request.
At run_session entry the grant has not yet been augmented with goal tools. -/
namespace Coder.System.Authority.BoundRequest
open EnrolledWriter
open TerminalRecheck (Site Check Samples Turn accepted validate Matches)

@[coder_level 2] structure Job where
  profile : Profile
  inputs : List Enroll.Input
  frames : List Bool
  text : Lifecycle.Text
  budget : Nat
  channel : Nat
  receipt : Session.Receipt
  stamp : Nat
  id : Nat
  quiet : (Enroll.screen profile.host inputs).menu = false
  single : receipt.update = .progress
  ok : text.ok
  pos : 0 < budget
  small : budget < 2^64
  config : profile.cfg = WriterTurn.cfg (EnrolledWriter.selection profile inputs) text budget
    profile.host.request.limit profile.cfg.run

variable (j : Job)
@[coder_level 2] def sel := EnrolledWriter.selection j.profile j.inputs
@[coder_level 2] def right := grant j.profile j.inputs
@[coder_level 3] def origin := site j.profile j.inputs j.frames
@[coder_level 2] def turn : Turn :=
  ⟨j.profile.cfg,WriterTurn.pending j.profile.cfg,j.receipt,j.id⟩
@[coder_level 1] def edit : Ownership.Intent := ⟨none,.replace j.text (some j.budget) .plain,{}⟩
@[coder_level 2] def request := WriterTurn.question (right j) j.profile.cfg.run
@[coder_level 2] def wire := WriterTurn.exchange (request j) j.channel
@[coder_level 2] def paid := WriterTurn.answer (wire j) j.receipt j.stamp j.id

@[coder_level 2] theorem room : 0 < j.profile.host.request.limit := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,p,_⟩ := Enroll.admitted j.profile.eligible
  exact p

@[coder_level 2] theorem enabled : Ownership.authority (sel j) = some (right j) := rfl

@[coder_level 3] theorem accepts : accepted (origin j) (turn j) ↔
    (right j).tools ∧ false ∉ j.frames :=
  permits j.profile j.inputs j.frames (turn j) rfl rfl rfl

-- The action at the first check is the raw host permission, not an action
-- supplied by a graph. The three other samples include the goal permission.
@[coder_level 1] structure Reads where
  raw : Check
  bind : Check
  opening : Check
  send : Check

@[coder_level 1] def lifted (v : Reads) := {v.raw with action := .workspaceGoal}
@[coder_level 1] def phases (v : Reads) := [lifted v,v.bind,v.opening,v.send]

@[coder_level 0] inductive Stop | raw | bind | opening | offer | send | sent
  deriving DecidableEq

@[coder_level 3] def issue (v : Reads) : Stop :=
  let p := origin j
  if v.raw.action != .workspace || !validate p (lifted v) then .raw
  else if !validate p v.bind then .bind
  else if !validate p v.opening then .opening
  else if !accepted p (turn j) then .offer
  else if !validate p v.send then .send
  else .sent

@[coder_level 3] theorem sent (v : Reads) : issue j v = .sent ↔
    v.raw.action = .workspace ∧ accepted (origin j) (turn j) ∧
    ∀ x ∈ phases v, validate (origin j) x := by
  simp [issue,phases] <;> grind

-- Every earlier read must pass even if the path is later restored. Ghost
-- labels are derived from the borrowed selection, not checked by validate.
@[coder_level 3] def Aligned (x : Check) : Prop :=
  Matches (origin j) x.paths ∧
  TerminalRecheck.monitor (origin j) (tag (sel j) x) = sel j ∧
  (Ownership.authority (TerminalRecheck.monitor (origin j) x) = some (right j) ↔
    x.epoch = (sel j).epoch)

@[coder_level 3] theorem aligned (x : Check) (ok : validate (origin j) x) : Aligned j x :=
  ⟨((TerminalRecheck.validated _ _).mp ok).2.2.2.2.2,
   monitor_eq j.profile j.inputs j.frames x ok,no_substitute j.profile j.inputs j.frames x ok⟩

@[coder_level 3] theorem offered {v : Reads} (ok : issue j v = .sent) :
    let s := joint j.profile j.inputs
    Current (ctx j.profile) s (right j) ∧ Enroll.Provenance j.profile.host j.inputs s.env ∧
    s.env.shell.active = true ∧ false ∉ j.frames ∧
    ToolOrigin.tools (TerminalRecheck.initial (origin j)) (turn j).state = SigilGoal.offer true true ∧
    ∀ x ∈ phases v, Aligned j x := by
  obtain ⟨_,a,all⟩ := (sent j v).mp ok
  obtain ⟨on,clean⟩ := (accepts j).mp a
  obtain ⟨now,_,_,_,_,source⟩ := authorized j.profile j.inputs j.frames
  have tools := offer j.profile j.inputs j.frames (turn j).state rfl clean
  change ToolOrigin.tools _ _ = SigilGoal.offer true (right j).tools at tools
  rw [on] at tools
  exact ⟨now,source,on,clean,tools,fun x h => aligned j x (all x h)⟩

@[coder_level 3] def result (v : Reads) (x : Samples) : Option TerminalRecheck.Result :=
  if issue j v = .sent then some (TerminalRecheck.run (origin j) (turn j) x) else none

@[coder_level 3] theorem gate {v : Reads} {x : Samples} (ok : result j v x = some .spawnGate) :
    issue j v = .sent ∧ (∀ y ∈ phases v ++ [x.reserve,x.perform], Aligned j y) ∧
    x.stop = .clear ∧ Matches (origin j) x.before ∧ Matches (origin j) x.final := by
  unfold result at ok
  split at ok
  · rename_i pass
    obtain ⟨_,r,e,_,_,poll,b,f⟩ := (TerminalRecheck.gate_iff _ _ _).mp (Option.some.inj ok)
    refine ⟨pass,?_,poll,b,f⟩
    intro y mem
    rcases List.mem_append.mp mem with hit|tail
    · exact aligned j y (((sent j v).mp pass).2.2 y hit)
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at tail
      rcases tail with rfl|rfl
      · exact aligned j _ r
      · exact aligned j _ e
  · contradiction

end Coder.System.Authority.BoundRequest
