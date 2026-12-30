import Coder.System.Levels
import Coder.Sigil.Hosts
import Coder.Sigil.Lease
import Coder.Sigil.Workspace
import Coder.TraceDelta

/-! 07.31. One trusted standalone directory, successful writes and direct,
non-streaming Full Responses answers. The selected controller is reviewed;
one turn suffices, with no retries, hooks, compaction or tools. Process IDs
are fresh. A kill releases the OS lease but does not undo the input save. -/
namespace Coder.SigilStandalone
open SigilLease (History)

@[coder_level 0] structure Launch where
  pid : Nat
  graph : Bool
  message : Option Nat
  deriving DecidableEq

@[coder_level 0] def Launch.mode (l : Launch) : SigilHosts.Mode := if l.graph then .graph else .native

@[coder_level 3] def Launch.tools (l : Launch) : Bool :=
  if l.graph then SigilWorkspace.grant .session != .none
  else BashGrants.enabled (fun _ => none) ⟨0,0,false,.inheritGrant⟩

@[coder_level 0] structure Request where
  input : History
  tools : Bool
  deriving DecidableEq

@[coder_level 0] inductive Meta | fresh | running | idle | done deriving DecidableEq
@[coder_level 0] inductive Status | replied | done deriving DecidableEq

@[coder_level 1] structure State where
  file : Option Nat := none  -- task.md
  saved : History := []
  metadata : Meta := .fresh
  result : Option Nat := none  -- log/result.md
  postings : Nat := 0
  markers : Nat := 0
  live : Option Launch := none  -- only the lease holder has a selector
  wire : List Request := []     -- external observations, not replay input
  json : Option Status := none
  deriving DecidableEq

@[coder_level 1] def input (s : State) : Option Nat → Option History
  | some p => some (s.saved ++ [.user p])
  | none => if s.saved.isEmpty then s.file.map (fun p => [.user p]) else some s.saved

@[coder_level 3] def start (s : State) (l : Launch) : Startup.Result × State :=
  match Startup.openTask s.live.isSome true with
  | .accepted =>
    match input s l.message with
    | none => (.invalid, s)
    | some items => (.accepted, {s with
        saved := items, metadata := .running, live := some l,
        wire := s.wire ++ [⟨items,l.tools⟩], json := none})
  | denied => (denied, s)

@[coder_level 3] theorem lease_isolation (s : State) (l : Launch) (held : s.live.isSome) :
    start s l = (.busy, s) := by
  simp [start, Startup.openTask, held]

@[coder_level 1] def kill (s : State) : State := {s with live := none}

-- Only a decoded response posts usage. A message replies on stdout, but
-- only a non-message completion publishes a new standalone result file.
@[coder_level 3] def finish (s : State) (pid answer : Nat) : State :=
  match s.live with
  | none => s
  | some l =>
    let turn := SigilHosts.engine l.mode [.answer]
    if pid = l.pid ∧ turn.status = .done then
      {s with
        live := none, saved := s.saved ++ [.assistant answer],
        postings := s.postings + turn.calls,
        markers := s.markers + (SigilHosts.logExit l.mode .endTurn).length,
        json := some (if l.message.isSome then .replied else .done),
        metadata := if l.message.isSome then .idle else .done,
        result := if l.message.isSome then s.result else some answer}
    else s

def invoke (s : State) (l : Launch) (answer : Nat) : State :=
  match start s l with
  | (.accepted, running) => finish running l.pid answer
  | (_, unchanged) => unchanged

theorem result_persistence (s : State) (free : s.live = none) (pid prompt answer : Nat)
    (graph : Bool) :
    let after := invoke s ⟨pid,graph,some prompt⟩ answer
    after.result = s.result ∧ after.json = some .replied ∧ after.metadata = .idle ∧
    after.live = none ∧ after.saved = s.saved ++ [.user prompt,.assistant answer] ∧
    after.postings = s.postings + 1 := by
  simp [invoke, start, Startup.openTask, free, input, finish, SigilHosts.tool_free]

-- Trace deltas are between adjacent physical requests, including retries
-- after a kill. Reconstruct each input from the preceding input and suffix.
@[coder_level 2] def verified (n : Nat) (prev : History) : List Request → Bool
  | [] => true
  | r :: rs =>
    let d := TraceDelta.encode n prev r.input
    TraceDelta.valid d && (prev.take d.keep ++ TraceDelta.added prev r.input == r.input) &&
      verified d.n r.input rs

@[coder_level 2] theorem trace_replay (wire : List Request) (n : Nat) (prev : History) :
    verified n prev wire = true := by
  induction wire generalizing n prev with
  | nil => rfl
  | cons r rs ih =>
    have replay : prev.take (TraceDelta.encode n prev r.input).keep ++
        TraceDelta.added prev r.input = r.input := TraceDelta.exact_replay prev r.input
    simp [verified, TraceDelta.accepted, replay, ih]

def lifecycle (graph : Bool) : List State :=
  let first := invoke {file := some 10} ⟨1,graph,none⟩ 11
  let next := invoke first ⟨2,graph,some 20⟩ 21
  let last := invoke next ⟨3,false,some 30⟩ 31
  [first,next,last]

theorem lifecycle_order (graph : Bool) :
    let a : History := [.user 10]
    let b := a ++ [.assistant 11,.user 20]
    let c := b ++ [.assistant 21,.user 30]
    let states := lifecycle graph
    states.map (·.wire.length) = [1,2,3] ∧
    states.map (fun s => s.wire.getLast?) =
      [some ⟨a,false⟩,some ⟨b,false⟩,some ⟨c,false⟩] ∧
    states.map (·.result) = [some 11,some 11,some 11] ∧
    states.map (·.markers) = [graph.toNat,2 * graph.toNat,2 * graph.toNat] := by
  cases graph <;> exact ⟨rfl,rfl,rfl,rfl⟩

@[coder_level 1] structure Contest where
  owner : State
  code : Startup.Result
  held : State
  restarted : State
  done : State

def contest (graph : Bool) (prompt loser answer : Nat) : Contest :=
  let owner := (start {} ⟨1,graph,some prompt⟩).2
  let (code, held) := start owner ⟨2,graph,some loser⟩
  let restarted := (start (kill held) ⟨3,graph,none⟩).2
  ⟨owner,code,held,restarted,finish restarted 3 answer⟩

theorem restart (graph : Bool) (prompt loser answer late : Nat) :
    let t := contest graph prompt loser answer
    let req : Request := ⟨[.user prompt],false⟩
    t.code = .busy ∧ t.held = t.owner ∧
    t.held = {
      saved := req.input, metadata := .running, wire := [req],
      live := some ⟨1,graph,some prompt⟩} ∧
    t.restarted = {t.held with live := some ⟨3,graph,none⟩, wire := [req,req]} ∧
    finish t.restarted 1 late = t.restarted ∧
    t.done = {
      saved := [.user prompt,.assistant answer], metadata := .done,
      result := some answer, postings := 1, markers := graph.toNat,
      wire := [req,req], json := some .done} := by
  cases graph <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

-- Compare the entire settled projection except the graph-only journal.
@[coder_level 0] def common (s : State) := {s with markers := 0}

theorem native_agreement (prompt loser answer : Nat) :
    (lifecycle true).map common = (lifecycle false).map common ∧
    common (contest true prompt loser answer).done = common (contest false prompt loser answer).done :=
  ⟨rfl,rfl⟩

-- Posting ordinals, not sends or process starts, select measured reads
-- (eight, then measured zero) in the shared 40-input, 2-output fixture.
@[coder_level 3] def row (s : State) (i : Nat) : List Nat :=
  let r := s.wire.getLast?.getD ⟨[],false⟩
  let usage := SigilWorkspace.ledger s.postings
  [i,s.wire.length,r.input.count (.user 10),r.input.count (.user 20),r.input.count (.user 30),
   r.tools.toNat,s.markers,usage.calls,usage.cached,(s.json == some .replied).toNat,
   (s.metadata == .idle).toNat,(s.result == some 11).toNat]

@[coder_level 3] def leaseRow (t : Contest) : List Nat :=
  let s := t.done
  let r := s.wire.getLast?.getD ⟨[],false⟩
  let usage := SigilWorkspace.ledger s.postings
  [SigilLease.exitCode t.code,(t.held == t.owner).toNat,s.wire.length,
   r.input.count (.user 10),r.input.count (.user 20),r.tools.toNat,usage.calls,usage.cached,
   s.markers,(s.result == some 11).toNat]

end Coder.SigilStandalone

open Coder.SigilStandalone in
def Coder.sigilTask : List (List Nat) := (lifecycle true).zipIdx.map fun (s,i) => row s i

open Coder.SigilStandalone in
def Coder.sigilTaskLease : List (List Nat) := [leaseRow (contest true 10 20 11)]

theorem Coder.SigilStandalone.predictions :
    Coder.sigilTask = [[0,1,1,0,0,0,1,1,8,0,0,1], [1,2,1,1,0,0,2,2,8,1,1,1],
      [2,3,1,1,1,0,2,3,8,1,1,1]] ∧
    Coder.sigilTaskLease = [[2,1,2,1,0,0,1,8,1,1]] := ⟨rfl,rfl⟩
