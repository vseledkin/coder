import Coder.Trajectory
import Coder.TaskRegistry

/-! A single-stage local rehearsal. Job pins, actual success of the calibration
edit and grader, and sealed evidence integrity come from the harness. A slot
carries the resolved job and registration; it cannot change the job when
handing the disposition to analysis and the saved copies to cleanup. -/
namespace Coder.System.Trial
open TaskRegistry Trajectory

@[coder_level 1] structure Job where
  entry : Entry
  task : Nat
  version : Nat
  turns : Nat
  timeout : Nat
  live : Bool

@[coder_level 1] def register (j : Job) (occupied : Bool) := allowed j.entry && !occupied

@[coder_level 2] structure Slot where
  job : Job
  policy : Nat
  session : Nat
  completion : Completion
  trace : Attempt
  repaired : Bool

@[coder_level 1] def grade (c : Completion) : Nat :=
  let d := disposition c
  if d[2]? == some 1 then 1 else if d[4]? == some 1 then 2 else
  if d[3]? == some 1 then 3 else if d[5]? == some 1 then 4 else 0

-- Contract for the scripted successful transport, stricter than `accounted`:
-- every request in this profile was successful, including the last tool call.
@[coder_level 3] def accepted (s : Slot) :=
  allowed s.job.entry && s.completion.registered && accounted s.trace &&
  s.trace.requests == s.trace.successful && decide (s.trace.requests.length ≤ s.job.turns) &&
  grade s.completion != 4 && s.trace.passed == (grade s.completion == 1)

@[coder_level 3] theorem admission (s : Slot) (h : accepted s) :
    s.job.entry.status = .validated ∧ s.job.entry.driver ∧ s.job.entry.pinned ∧
    s.job.entry.withinLimits ∧ s.completion.registered ∧ s.trace.intact ∧
    s.trace.responses = s.trace.requests ∧ s.trace.tools = s.trace.results ∧
    s.trace.requests = s.trace.charged ∧ s.trace.charged ≠ [] ∧
    s.trace.charged.length ≤ s.job.turns := by
  simp only [accepted, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨a,r⟩,acc⟩,success⟩,within⟩,_⟩,_⟩ := h
  obtain ⟨v,d,p,l⟩ := validated_only _ a
  obtain ⟨bill,ne⟩ := paired _ acc
  have recd : recorded s.trace := by simp [accounted] at acc; exact acc.1.1.1
  obtain ⟨ok,_,resp,tools,_⟩ := replayable _ recd
  exact ⟨v,d,p,l,r,ok,resp,tools,success.trans bill,ne,by rwa [← bill,← success]⟩

@[coder_level 3] theorem graded (s : Slot) (h : accepted s) (pass : s.trace.passed) :
    s.completion.ended ∧ s.completion.scored ∧ s.completion.publicTests ∧ s.completion.probes := by
  simp [accepted,pass] at h
  have g : grade s.completion = 1 := h.2
  simp only [grade, beq_iff_eq] at g
  split at g
  · exact (pass_requires_grading s.completion (by assumption)).2
  · repeat' first | contradiction | split at g

@[coder_level 3] theorem interrupted (s : Slot) (h : accepted s) (stop : s.completion.ended = false) :
    grade s.completion = 2 ∧ s.trace.passed = false ∧
    s.trace.requests = s.trace.charged ∧ s.trace.charged ≠ [] := by
  obtain ⟨_,_,_,_,reg,_,_,_,paired',ne,_⟩ := admission s h
  have g : grade s.completion = 2 := by simp [grade,disposition,stop,reg]
  simp [accepted,g] at h
  exact ⟨g,h.2,paired',ne⟩

-- The comparison input covers the four policies in order. Job identity,
-- fixture, build and local profile are shared by construction in the drill.
@[coder_level 2] def complete (slots : List Slot) :=
  slots.map Slot.policy == List.range 4 && decide (slots.map Slot.session).Nodup && slots.all accepted

@[coder_level 3] def remove (slots : List Slot) (r : Retention) :=
  cleanup {r with verified := complete slots && r.verified}

@[coder_level 3] theorem custody (slots : List Slot) (r : Retention) (del : remove slots r) :
    r.owned ∧ r.identical ∧ r.saved ∧ r.journaled ∧ r.verified ∧
    (slots.map Slot.session).Nodup ∧ slots.map Slot.policy = List.range 4 ∧
    ∀ s ∈ slots, s.trace.requests = s.trace.charged ∧ s.trace.charged ≠ [] ∧
      (s.trace.passed → s.completion.ended ∧ s.completion.scored ∧
        s.completion.publicTests ∧ s.completion.probes) := by
  obtain ⟨own,ver,same,saved,log⟩ := cleanup_safe _ del
  simp [complete,List.all_eq_true] at ver
  obtain ⟨⟨⟨order,unique⟩,all⟩,checked⟩ := ver
  refine ⟨own,same,saved,log,checked,unique,order,?_⟩
  intro s member
  have h := all s member
  obtain ⟨_,_,_,_,_,_,_,_,eq,ne,_⟩ := admission s h
  exact ⟨eq,ne,graded s h⟩


-- Inputs of the single registered calibration job. Planned task 004 has
-- neither a compiled driver nor a validated fixture, even at one turn.
@[coder_level 1] def selected (turns : Nat) : Job :=
  ⟨⟨.validated,true,true,decide (0 < turns ∧ turns ≤ 30)⟩,1,1,turns,60,false⟩

@[coder_level 1] def planned : Job := ⟨⟨.planned,false,false,true⟩,4,1,1,60,false⟩

@[coder_level 1] inductive Reply | patch | final deriving DecidableEq

-- One successful tool invocation repairs the candidate. Only the final
-- message ends the ACP exchange. In this script every returned response is
-- measured and successfully posted; there are no failed provider attempts.
@[coder_level 2] def script (j : Job) : List Reply :=
  if register j false then [.patch,.final].take j.turns else []

@[coder_level 3] def play (j : Job) (base policy : Nat) : Slot :=
  let replies := script j
  let ids := (List.range replies.length).map Nat.succ
  let repaired := replies.contains .patch
  let ended := replies.contains .final
  let tools := if repaired then [1] else []
  let c : Completion := ⟨register j false,ended,ended && repaired,ended && repaired,ended⟩
  ⟨j,policy,base+policy,c,⟨true,ids,ids,ids,ids,tools,tools,!ids.isEmpty,true,
    grade c == 1⟩,repaired⟩

@[coder_level 3] def batch (n base : Nat) := (List.range 4).map (play (selected n) base)

@[coder_level 3] theorem shared (n base : Nat) (s : Slot) (h : s ∈ batch n base) :
    s.job = selected n ∧ s.session = base + s.policy ∧
    (accepted s → s.job.entry.status = .validated ∧ s.job.entry.driver ∧
      s.job.entry.pinned ∧ s.job.entry.withinLimits) := by
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
  refine ⟨rfl,rfl,fun ok => ?_⟩
  obtain ⟨v,d,pin,b,_⟩ := admission _ ok
  exact ⟨v,d,pin,b⟩

@[coder_level 3] theorem limited (base p : Nat) :
    let s := play (selected 1) base p
    accepted s ∧ s.repaired ∧ grade s.completion = 2 ∧ ¬s.trace.passed ∧
      s.trace.charged = [1] ∧ ¬s.completion.scored := by
  exact ⟨rfl,rfl,rfl,by change ¬false = true; decide,rfl,by change ¬false = true; decide⟩

@[coder_level 1] inductive Event | begin | results | ready | removed | empty deriving DecidableEq

@[coder_level 2] structure Disposal where
  work : Bool := true
  saved : Bool := false
  events : List Event := [.begin]

-- Calls in this schedule can persist results and journal events. The two
-- changes are tested against sealed evidence *before* publishing submissions.
@[coder_level 3] def teardown (slots : List Slot) (d : Disposal) (owned same : Bool) : Disposal :=
  let logged := {d with events := d.events ++ [.results]}
  if !complete slots then logged else
  if !d.work then {logged with events := logged.events ++ [.empty]} else
  if remove slots ⟨owned,true,same,true,true⟩ then
    ⟨false,true,logged.events ++ [.ready,.removed]⟩
  else logged

@[coder_level 3] theorem refusal (slots : List Slot) (d : Disposal) (owned same : Bool)
    (bad : ¬(owned ∧ same)) :
    (teardown slots d owned same).work = d.work ∧
    (teardown slots d owned same).saved = d.saved := by
  simp only [teardown]
  repeat' first | exact ⟨rfl,rfl⟩ | split
  rename_i del
  obtain ⟨o,s,_⟩ := custody slots _ del
  exact (bad ⟨o,s⟩).elim

-- Cleanup may be retried with new ownership/identity checks. A transition
-- from live scratch to deleted must have used a single passing check, not
-- the union of partial successes across attempts.
@[coder_level 2] def step (slots : List Slot) (d : Disposal) (checks : Bool × Bool) :=
  teardown slots d checks.1 checks.2

@[coder_level 3] theorem removed (slots : List Slot) (d : Disposal) (checks : List (Bool × Bool))
    (live : d.work) (gone : (checks.foldl (step slots) d).work = false) :
    (true,true) ∈ checks ∧ remove slots ⟨true,true,true,true,true⟩ ∧
    (checks.foldl (step slots) d).saved := by
  induction checks generalizing d with
  | nil => simp [live] at gone
  | cons pair rest ih =>
    let first := step slots d pair
    by_cases alive : first.work
    · obtain ⟨earlier,ok,saved⟩ := ih first alive gone
      exact ⟨List.mem_cons_of_mem _ earlier,ok,saved⟩
    have both : pair = (true,true) := by
      apply Classical.byContradiction; intro missing
      have bad : ¬(pair.1 ∧ pair.2) := fun h => missing (Prod.ext h.1 h.2)
      exact alive ((refusal slots d _ _ bad).1.trans live)
    subst pair
    have auth : remove slots ⟨true,true,true,true,true⟩ := by
      apply Classical.byContradiction; intro deny
      simp [first,step,teardown,live,deny] at alive
    have keep (t : Disposal) (log : t.saved) (xs : List (Bool × Bool)) :
        (xs.foldl (step slots) t).saved := by
      induction xs generalizing t with
      | nil => exact log
      | cons x xs more =>
        apply more
        simp only [step,teardown]
        repeat' first | exact log | rfl | split
    refine ⟨List.mem_cons_self,auth,keep first ?_ rest⟩
    have ok := (cleanup_safe _ auth).2.1
    have ready : complete slots := (Bool.and_eq_true_iff.mp ok).1
    simp [first,step,teardown,ready,live,auth]

@[coder_level 3] def comparable (m n : Nat) :=
  complete (batch m 0) && complete (batch n 4) && (selected m).turns == (selected n).turns

@[coder_level 4] theorem witnesses :
    complete (batch 2 0) ∧ complete (batch 1 4) ∧ ¬comparable 2 1 ∧
    remove (batch 1 4) ⟨true,true,true,true,true⟩ ∧
    (play (selected 2) 0 0).trace.passed ∧ ¬register (selected 2) true ∧
    ¬register planned false ∧ ¬register (selected 31) false := by decide

@[coder_level 4] def row (s : Slot) : List Nat :=
  let j := s.job
  let c := s.completion
  let a := s.trace
  let replies := script j
  let checks := if c.scored then List.replicate 14 c.probes else []
  let reads := (replies.map fun r => if r == .patch then 0 else 1024).sum
  [s.policy,j.task,j.version,j.turns,j.timeout,(allowed j.entry).toNat,(!j.live).toNat,
   if c.ended then 1 else 2,c.ended.toNat,c.ended.toNat,grade c,
   if c.scored then 1+c.publicTests.toNat else 0,checks.length,checks.count true,
   a.requests.length,a.charged.length,(a.requests == a.charged).toNat,a.tools.length,
   (s.policy != 0).toNat,(recorded a).toNat,(accounted a).toNat,
   replies.length * 3000,reads,0,replies.length * 30,0,(accepted s).toNat,s.repaired.toNat]

@[coder_level 4] def controls : List Nat :=
  let a := batch 2 0
  let b := batch 1 4
  let changed := teardown a {} true false
  let foreign := teardown a changed false true
  let done := teardown a foreign true true
  let again := teardown a done true true
  let order := again.events == [.begin,.results,.results,.results,.ready,.removed,.results,.empty]
  [4,((a ++ b).map Slot.session).eraseDups.length] ++
    [!register (selected 2) true,!changed.saved,changed.work,!foreign.saved,foreign.work,
     !again.work,again.saved,order,complete a,complete b,!comparable 2 1,
     !register planned false,!register (selected 31) false].map Bool.toNat

end Coder.System.Trial

open Coder.System.Trial in
@[coder_level 4] def Coder.trialCustody := ((batch 2 0 ++ batch 1 4).map row) ++ [controls]
