import Coder.System.Levels
import Coder.Sigil.Session
import Coder.Sigil.Provider

/-! 07.30. A host selects the dispatcher, not the program or the saved chat.
The positive comparison assumes distinct call IDs, successful reservation and
journal writes, and only the fixed local write/read in a fresh directory. -/
namespace Coder.SigilWorkspace

@[coder_level 0] inductive Grant | none | fixture | workspace deriving DecidableEq

-- `reviewed` means exact reviewed bytes; `oneHost` excludes mixed selectors.
@[coder_level 1] structure Print extends SigilSession.Request where
  printTask : Bool := true
  resume : Bool := false
  continueChat : Bool := false
  worktree : Bool := false
  subcommand : Bool := false
  fork : Bool := false

@[coder_level 1] inductive Host | session | loopback (enabled : Bool) | agent (request : Print)

@[coder_level 1] def grant : Host → Grant
  | .session => .none
  | .loopback enabled => if enabled then .fixture else .none
  | .agent r =>
    if r.reviewed && r.bash && !r.editorTools && r.full && r.responses && r.oneHost &&
        (0 < r.limit && r.limit ≤ 65536) && r.printTask && !r.resume && !r.continueChat &&
        !r.worktree && !r.subcommand && !r.fork then .workspace else .none

-- A frame may omit workspace.shell?; even a declaring child then has no shell.
@[coder_level 1] def attenuate (parent : Grant) (declared : Bool) : Grant :=
  if declared then parent else .none

@[coder_level 1] theorem workspace_iff (h : Host) (declared : Bool) :
    attenuate (grant h) declared = .workspace ↔ declared = true ∧ ∃ r, h = .agent r ∧
      r.reviewed ∧ r.bash ∧ ¬r.editorTools ∧ r.full ∧ r.responses ∧ r.oneHost ∧
      0 < r.limit ∧ r.limit ≤ 65536 ∧ r.printTask ∧ ¬r.resume ∧ ¬r.continueChat ∧
      ¬r.worktree ∧ ¬r.subcommand ∧ ¬r.fork := by
  cases h with
  | session => cases declared <;> simp [grant, attenuate]
  | loopback b => cases b <;> cases declared <;> simp [grant, attenuate]
  | agent r => cases declared <;> simp [grant, attenuate, and_assoc]

@[coder_level 1] theorem fixture_iff (h : Host) (declared : Bool) :
    attenuate (grant h) declared = .fixture ↔ declared = true ∧ h = .loopback true := by
  cases h <;> cases declared <;> simp [grant, attenuate] <;> split <;> simp_all

@[coder_level 2] theorem no_escalation (parent : Grant) (frames : List Bool) :
    frames.foldl attenuate parent = if false ∈ frames then .none else parent := by
  induction frames generalizing parent with
  | nil => simp
  | cons d ds ih => cases d <;> simp [ih, attenuate]

-- Recheck the same dispatcher at execution. Losing authority or changing
-- dispatcher after the offer cannot turn an old reservation into a launch.
@[coder_level 1] def dispatch (offered live : Grant) : Grant :=
  if offered = live then live else .none

@[coder_level 1] theorem recheck (offered live : Grant) : dispatch offered live = .workspace ↔
    offered = .workspace ∧ live = .workspace := by
  cases offered <;> cases live <;> decide

@[coder_level 0] inductive Call | write | read | unknown | malformed | incompleteWrite deriving DecidableEq
@[coder_level 0] inductive Output | wrote | read (found : Bool) | skipped deriving DecidableEq

@[coder_level 0] def Output.exitCode : Output → Bool
  | .skipped => false
  | _ => true

@[coder_level 1] def runnable : Call → Bool
  | .write | .read => true
  | _ => false

-- This is the workspace projection only. The fixture cannot run these calls.
@[coder_level 1] def perform (g : Grant) (file : Bool) (c : Call) : Output :=
  match g, c with
  | .workspace, .write => .wrote
  | .workspace, .read => .read file
  | _, _ => .skipped

@[coder_level 2] def ordered (g : Grant) (file : Bool) : List Call → List Output
  | [] => []
  | c :: cs =>
    let out := perform g file c
    out :: ordered g (file || out == .wrote) cs

-- Every start gets an ordered result. In particular a skipped slot is not a
-- shell completion and does not prevent a later complete call from running.
@[coder_level 2] theorem ordered_exits (g : Grant) (file : Bool) (cs : List Call) :
    (ordered g file cs).map Output.exitCode =
      cs.map (fun c => g == .workspace && runnable c) := by
  induction cs generalizing file with
  | nil => rfl
  | cons c cs ih =>
    simp only [ordered, List.map_cons, ih]
    cases g <;> cases c <;> rfl

@[coder_level 3] theorem journal_counts (g : Grant) (file : Bool) (cs : List Call) :
    ((ordered g file cs).map Output.exitCode).foldl Journal.record {} =
      ⟨cs.length, if g = .workspace then (cs.filter runnable).length else 0⟩ := by
  rw [ordered_exits, Journal.completed_prefix]
  cases g <;> simp [List.count_eq_length_filter, List.filter_map, Function.comp_def]

@[coder_level 2] theorem written_iff (g : Grant) (file : Bool) (cs : List Call) :
    .wrote ∈ ordered g file cs ↔ g = .workspace ∧ .write ∈ cs := by
  induction cs generalizing file with
  | nil => simp [ordered]
  | cons c cs ih => cases g <;> cases c <;> simp [ordered, perform, ih]

@[coder_level 2] theorem read_after_write (file : Bool) (middle rest : List Call) :
    (ordered .workspace file (.write :: middle ++ .read :: rest)).drop (middle.length + 1) =
      .read true :: ordered .workspace true rest := by
  suffices ∀ xs : List Call, (ordered .workspace true (xs ++ .read :: rest)).drop xs.length =
      .read true :: ordered .workspace true rest by
    simpa [ordered, perform] using this middle
  intro xs
  induction xs with
  | nil => rfl
  | cons c cs ih => simpa [ordered] using ih

-- Below threshold, with no retries or titles, one completed response gives
-- one posting. IDs are session ordinals, not per-process ordinals.
@[coder_level 3] def ledger (n : Nat) := ((List.range n).map SigilProvider.usage).foldl Accounting.record {}

@[coder_level 3] theorem usage_totals (n : Nat) :
    let l := ledger n
    l.calls = n ∧ l.input = 40 * n ∧ l.output = 2 * n ∧ l.complete ∧
      l.cached = (if n = 0 then 0 else 8) := by
  induction n with
  | zero => decide
  | succ n ih =>
    have next : ledger (n+1) = Accounting.record (ledger n) (SigilProvider.usage n) := by
      simp [ledger, List.range_succ]
    simp only [next, Accounting.record, SigilProvider.usage]
    dsimp only at ih
    split <;> simp_all <;> omega

@[coder_level 0] inductive Item
  | beginTask | calls (cs : List Call) | result (out : Output) | continuation
  | answer | followup | resumedAnswer
  deriving DecidableEq

@[coder_level 0] structure Request where
  key : Nat
  input : List Item
  tools : Grant

@[coder_level 1] structure Trace where
  key : Nat
  status : Agent.Status
  wire : List Request
  history : List Item
  starts : List Call
  ends : List Output
  usage : Accounting.Ledger

-- A batch is one outer reply for turn control only. Physical effects come
-- from the ordered slots above, not from Agent.Turn's single-tool counters.
def first (graph : Bool) (key : Nat) (oneTurn : Bool) (cs : List Call) : Trace :=
  let limit := if oneTurn then 1 else 65536
  let offered := if graph then attenuate (grant (.agent {bash := true, limit})) true
    else if BashGrants.enabled (fun _ => none) ⟨key,key,false,.allow⟩ then .workspace else .none
  let outs := ordered (dispatch offered offered) false cs
  let cutoff := cs.contains .incompleteWrite
  let script : List Agent.Reply := [if cutoff then .incomplete else .bash, .answer]
  let allow := offered == .workspace
  let t := if graph then script.foldl (SigilCoder.advance limit allow) ({} : Agent.Turn)
    else Agent.run limit allow script
  let saved := [.beginTask, Item.calls cs] ++ outs.map Item.result ++
    (if cutoff then [.continuation] else [])
  let requests : List Request := [⟨key,[.beginTask],offered⟩, ⟨key,saved,offered⟩]
  ⟨key, t.status, requests.take t.calls, saved ++ (if t.status = .done then [.answer] else []),
    cs, outs, ledger t.calls⟩

-- The second invocation has only the session key and saved history, never
-- the first invocation's authority. No tool slots are replayed.
@[coder_level 3] def resume (graph : Bool) (s : Trace) : Trace :=
  let key := s.key
  let offered := if graph then attenuate (grant .session) true
    else if BashGrants.enabled (fun _ => none) ⟨key,key,false,.inheritGrant⟩ then .workspace else .none
  let input := s.history ++ [.followup]
  {s with
    status := .done, wire := s.wire ++ [⟨key,input,offered⟩],
    history := input ++ [.resumedAnswer],
    usage := Accounting.record s.usage (SigilProvider.usage s.usage.calls)}

@[coder_level 3] theorem retained (graph : Bool) (s : Trace) :
    let next := resume graph s
    next.wire = s.wire ++ [⟨s.key,s.history ++ [.followup],.none⟩] ∧
    next.history = s.history ++ [.followup,.resumedAnswer] ∧
    next.starts = s.starts ∧ next.ends = s.ends ∧ next.usage.calls = s.usage.calls + 1 := by
  cases graph <;> simp [resume, attenuate, grant, BashGrants.enabled, Accounting.record]

-- A fresh process continues the posting sequence, not the warm first read.
@[coder_level 3] theorem resume_usage (graph : Bool) (s : Trace) (n : Nat) (prior : s.usage = ledger n) :
    (resume graph s).usage = ledger (n + 1) := by
  change Accounting.record s.usage (SigilProvider.usage s.usage.calls) = _
  rw [prior, (usage_totals n).1]
  simp [ledger, List.range_succ]

theorem native_agreement (key : Nat) (oneTurn : Bool) (cs : List Call) :
    let g := first true key oneTurn cs
    let n := first false key oneTurn cs
    g = n ∧ resume true g = resume false n := by
  have same : first true key oneTurn cs = first false key oneTurn cs := by
    cases oneTurn <;> simp only [first, SigilCoder.history_agrees] <;> rfl
  dsimp only
  rw [same]
  exact ⟨rfl, rfl⟩

theorem turn_limit (key : Nat) (cs : List Call) :
    let t := first true key true cs
    t.status = .exhausted ∧ t.wire.length = 1 ∧ t.ends = ordered .workspace false cs ∧
    .answer ∉ t.history := by
  simp only [first, SigilCoder.history_agrees]
  by_cases cut : Call.incompleteWrite ∈ cs <;>
    simp [cut, Agent.run, Agent.step, Agent.nextStatus, grant, attenuate, dispatch]

-- A print process returns failure on exhaustion. This differs from the
-- symbolic replay status code, and from the journal's stopped_max_turns.
@[coder_level 0] def printExit (s : Agent.Status) := if s = .done then 0 else 1

def row (oneTurn : Bool) (cs : List Call) : List Nat :=
  let s := first true 0 oneTurn cs
  let counts := (s.ends.map Output.exitCode).foldl Journal.record {}
  let next := resume true s
  let tools := next.wire.getLast?.map (·.tools) |>.getD .none
  -- One graph exit marker per invocation, including TurnLimit.
  let markers := [s.status, next.status].filter (· != .running)
  [printExit s.status, s.wire.length, s.starts.length, counts.tools, counts.bash,
   (s.ends.contains .wrote).toNat, s.usage.calls, (tools != .none).toNat, next.usage.calls,
   markers.length, next.usage.cached]

def cases := [row false [.write,.read], row false [.write,.unknown,.read],
  row false [.malformed,.write], row false [.incompleteWrite], row true [.write]]

theorem predictions : cases = [
    [0,2,2,2,2,1,2,0,3,2,8], [0,2,3,3,2,1,2,0,3,2,8], [0,2,2,2,1,1,2,0,3,2,8],
    [0,2,1,1,0,0,2,0,3,2,8], [1,1,1,1,1,1,1,0,2,2,8]] := by decide

end Coder.SigilWorkspace

def Coder.sigilWorkspace := SigilWorkspace.cases
