import Coder.System.Levels
import Coder.Sigil.Standalone
import Coder.Sigil.TerminalAgent
import Coder.Spending

/-! 07.32. Admitted Full sessions, completed local provider replies, successful
writes and no transport retries. The provider selector matches the task.
Text IDs retain identity and order, not the process-specific environment. -/
namespace Coder.SigilWire
open SigilLease (History)
open SigilStandalone (Launch Request)

@[coder_level 0] inductive Provider | chat | anthropic
@[coder_level 0] inductive Schedule | restart | blank | refusal | invalid

-- Measured counters only. Chat's prompt already includes the hits. Messages
-- supplies uncached input and a creation total, with a nested duration split.
@[coder_level 0] inductive Report
  | chat (prompt cached completion : Nat)
  | anthropic (input read created fiveMin oneHour output : Nat)

@[coder_level 0] def report : Provider → Nat → Report
  | .chat, 0 => .chat 40 8 2
  | .anthropic, 0 => .anthropic 28 8 4 1 3 2
  | .chat, .succ _ => .chat 40 0 2
  | .anthropic, .succ _ => .anthropic 40 0 0 0 0 2

-- The duration detail partitions the writes; it is not additional input.
-- No rate or tier is assumed. The ledger exposes only the aggregate writes.
@[coder_level 0] def Report.counts : Report → Pricing.Counts
  | .chat prompt cached _ => ⟨prompt,cached,0,0⟩
  | .anthropic input read created _ hour _ => ⟨input + read + created,read,created,hour⟩

@[coder_level 0] def Report.call (r : Report) : Accounting.Call :=
  let output := match r with | .chat _ _ n | .anthropic _ _ _ _ _ n => n
  {input := r.counts.input, cached := r.counts.cached, output, counted := true}

@[coder_level 0] theorem anthropic_split (input read created short hour output : Nat)
    (split : short + hour = created) :
    Pricing.split (Report.anthropic input read created short hour output).counts =
      some [input,read,short,hour] := by
  have valid : read + created ≤ input + read + created ∧ hour ≤ created := by omega
  have plain : input + read + created - read - created = input := by omega
  have five : created - hour = short := by omega
  rw [Pricing.valid_split (Report.anthropic input read created short hour output).counts valid]
  simp only [Report.counts, plain, five]

@[coder_level 0] def Report.parts : Report → List Nat
  | .chat prompt cached _ => [prompt - cached,cached,0,0]
  | .anthropic input read _ short hour _ => [input,read,short,hour]

@[coder_level 3] theorem normalization (p : Provider) (i : Nat) :
    let r := report p i
    r.call = SigilProvider.usage i ∧ Pricing.split r.counts = some r.parts ∧
    r.counts.written = (match p, i with | .anthropic, 0 => 4 | _, _ => 0) := by
  cases p <;> cases i <;> exact ⟨rfl,rfl,rfl⟩

@[coder_level 0] inductive Reason | stop | endTurn | contentFilter | refusal | unsupported
@[coder_level 0] inductive Status | done | replied | stoppedRefusal | error
@[coder_level 0] inductive Exit | success | refused | invalidReply

-- Only the regular finish reasons expose the text (none denotes a blank).
def decode : Provider → Reason → Except Status Unit
  | .chat, .stop | .anthropic, .endTurn => .ok ()
  | .chat, .contentFilter | .anthropic, .refusal => .error .stoppedRefusal
  | _, _ => .error .error

@[coder_level 2] structure Trace where
  saved : History := []
  wire : List Request := []
  posts : List Report := []
  results : List Status := []

@[coder_level 3] def Trace.ledger (t : Trace) := (t.posts.map Report.call).foldl Accounting.record {}

@[coder_level 0] def Status.exit : Status → Exit
  | .done | .replied => .success
  | .stoppedRefusal => .refused
  | .error => .invalidReply

def Trace.exits (t : Trace) (graph : Bool) : List Exit :=
  if graph then t.results.map Status.exit else []

@[coder_level 0] def Trace.close (t : Trace) (status : Status) := {t with results := t.results ++ [status]}

-- Each completed physical exchange posts before decoding, including invalid
-- and refused envelopes. Only a blank can consume the next scripted reply.
@[coder_level 3] def exchange (p : Provider) (l : Launch) (t : Trace) (turn : Agent.Turn) :
    List (Reason × Option Nat) → Trace
  | [] => t
  | (reason,text) :: rest =>
    let sent := {t with
      wire := t.wire ++ [⟨t.saved,l.tools⟩], posts := t.posts ++ [report p t.posts.length]}
    match decode p reason with
    | .error status => sent.close status
    | .ok _ =>
      let next := SigilProvider.advance l.graph turn (if text.isSome then .answer else .empty)
      match next.status with
      | .running => exchange p l sent next rest
      | .done =>
        let done := {sent with saved := sent.saved ++ text.toList.map SigilLease.Message.assistant}
        done.close (if l.message.isSome then .replied else .done)
      | _ => sent.close .error

@[coder_level 3] def invoke (p : Provider) (l : Launch) (t : Trace) (rs : List (Reason × Option Nat)) :=
  match SigilStandalone.input {file := some 10, saved := t.saved} l.message with
  | none => t
  | some items => exchange p l {t with saved := items} {} rs

@[coder_level 4] def run (graph : Bool) (p : Provider) (s : Schedule) : Trace :=
  let start := invoke p ⟨1,graph,none⟩ {}
  let ok := match p with | .chat => Reason.stop | .anthropic => .endTurn
  match s with
  | .restart => invoke p ⟨2,graph,some 20⟩ (start [(ok,some 11)]) [(ok,some 21)]
  | .blank => start [(ok,none),(ok,some 11)]
  | .refusal =>
    let reason := match p with | .chat => Reason.contentFilter | .anthropic => .refusal
    start [(reason,some 99)]
  | .invalid => start [(.unsupported,some 99)]

@[coder_level 4] theorem native_agreement (p : Provider) (s : Schedule) : run true p s = run false p s := by
  cases p <;> cases s <;> rfl

-- Trace deltas are over requests, not saved answers. In particular a blank
-- retries the original user input, with no assistant item or new graph exit.
@[coder_level 4] theorem histories (p : Provider) (graph : Bool) :
    let a : History := [.user 10]
    let b := a ++ [.assistant 11,.user 20]
    let resumed := run graph p .restart
    let retry := run graph p .blank
    resumed.wire = [⟨a,false⟩,⟨b,false⟩] ∧ resumed.saved = b ++ [.assistant 21] ∧
    resumed.results = [.done,.replied] ∧ retry.wire = [⟨a,false⟩,⟨a,false⟩] ∧
    retry.saved = a ++ [.assistant 11] ∧ retry.results = [.done] ∧
    resumed.posts = [report p 0, report p 1] ∧ retry.posts = resumed.posts := by
  cases p <;> cases graph <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- Chat prepends instructions as a message; Messages carries them in a
-- separate system field. Neither changes the persisted conversation.
@[coder_level 0] def payload (p : Provider) (r : Request) : String × List String × Bool :=
  let roles := r.input.map fun msg => match msg with
    | .user _ => "user"
    | .assistant _ => "assistant"
  match p with
  | .chat => ("/chat/completions", "system" :: roles, r.tools)
  | .anthropic => ("/v1/messages", roles, r.tools)

@[coder_level 4] theorem role_order (graph : Bool) :
    (run graph .chat .restart).wire.map (payload .chat) =
      [("/chat/completions",["system","user"],false),
       ("/chat/completions",["system","user","assistant","user"],false)] ∧
    (run graph .anthropic .restart).wire.map (payload .anthropic) =
      [("/v1/messages",["user"],false),("/v1/messages",["user","assistant","user"],false)] := by
  cases graph <;> exact ⟨rfl,rfl⟩

@[coder_level 3] theorem rejection (p : Provider) (l : Launch) (t : Trace) (reason : Reason) (status : Status)
    (bad : decode p reason = .error status) (text : Option Nat) (rest : List (Reason × Option Nat)) :
    exchange p l t {} ((reason,text) :: rest) = {t with
      wire := t.wire ++ [⟨t.saved,l.tools⟩], posts := t.posts ++ [report p t.posts.length],
      results := t.results ++ [status]} := by
  simp only [exchange, bad, Trace.close]

@[coder_level 4] theorem settlement (p : Provider) (s : Schedule) (graph : Bool) :
    let t := run graph p s
    t.ledger = SigilWorkspace.ledger t.wire.length ∧ t.ledger.priced = false ∧
    SigilStandalone.verified 0 [] t.wire = true := by
  cases p <;> cases s <;> cases graph <;> exact ⟨rfl,rfl,SigilStandalone.trace_replay _ _ _⟩

@[coder_level 4] def row (p : Provider) (s : Schedule) : List Nat :=
  let t := run true p s
  let usage := t.ledger
  [p.ctorIdx,s.ctorIdx,t.wire.length,usage.calls,usage.input,usage.cached,
   (t.posts.map fun r => r.counts.written).sum,usage.output,(t.exits true).length,
   (t.results.getLast?.getD .error).ctorIdx,(t.wire.filter (·.tools)).length]

end Coder.SigilWire

open Coder.SigilWire in
@[coder_level 4] def Coder.sigilWire : List (List Nat) :=
  [Provider.chat,.anthropic].flatMap fun p =>
    [Schedule.restart,.blank,.refusal,.invalid].map (row p)

-- At this boundary the transport has assembled a completed stream. The
-- Rust test independently drives deltas and checks the original wire trace.
open Coder.SigilWire in
@[coder_level 4] def Coder.sigilWireStreams : List (List Nat) :=
  [Provider.chat,.anthropic].flatMap fun p => [Schedule.restart,.blank].map (row p)

@[coder_level 4] theorem Coder.SigilWire.predictions : Coder.sigilWire = [
    [0,0,2,2,80,8,0,4,2,1,0], [0,1,2,2,80,8,0,4,1,0,0],
    [0,2,1,1,40,8,0,2,1,2,0], [0,3,1,1,40,8,0,2,1,3,0],
    [1,0,2,2,80,8,4,4,2,1,0], [1,1,2,2,80,8,4,4,1,0,0],
    [1,2,1,1,40,8,4,2,1,2,0], [1,3,1,1,40,8,4,2,1,3,0]] := rfl

/-! Two ordered Responses calls in one batch. The first writes once then
blocks; Escape returns an interrupted shell result without an exit code.
The second slot keeps its reservation placeholder. Tool execution counts
are external observations, never instructions for the next process. -/
namespace Coder.SigilTtyCap
open SigilHosts (Mode Stop logExit)
open SigilTerminalAgent (fresh reload engine)

@[coder_level 0] inductive Item
  | user (id : Nat) | call (id : Nat) | output (id : Nat) (slot : Journal.Slot)
  | interrupted | answer (id : Nat)
  deriving DecidableEq

@[coder_level 0] structure Request where
  key : Nat
  input : List Item
  tools : Bool

-- Quotes and caps are supplied in Accounting's nanodollars. Billing IDs are
-- session-local ordinals, assigned before tool dispatch and kept on cancel.
@[coder_level 0] abbrev Posting := Nat × Accounting.Call

@[coder_level 0] def quoted (i amount : Nat) : Posting :=
  (i + 1, {SigilProvider.usage i with charge := some amount, quote := amount})

@[coder_level 3] structure State where
  key : Nat
  saved : List Item := []
  wire : List Request := []
  pending : Option Posting := none
  posts : List Posting := []
  first : Journal.State := {permission := false}
  second : Journal.State := {permission := false}
  starts : List Nat := []
  ends : List Nat := []
  composer : Draft.State := {}
  stops : List Stop := []

@[coder_level 2] def State.ledger (s : State) := (s.posts.map Prod.snd).foldl Accounting.record {}

@[coder_level 3] def State.admit (s : State) (limit : Nat) :=
  let l := s.ledger
  Spending.policy (some limit) (Accounting.publish l.priced (l.cost + l.extra))

-- The engine selects one outer tool turn. The two independent durable slots,
-- not the outer turn's run counter, determine which effects are possible.
@[coder_level 3] def start (m : Mode) (key draft : Nat) (g : BashGrants.Grants) : State :=
  let s : State := {key}
  let allow := (fresh m key g).active
  if s.admit 20000000 = .allow then
    let input := [Item.user 10]
    let sent := {s with wire := [⟨key,input,allow⟩], saved := input}
    if (engine m allow [.bash]).runs = 1 then
      let reserved := Journal.step {permission := allow} .reserve
      let running := Journal.step reserved .launch
      {sent with
        pending := some (quoted 0 20000000), saved := input ++ [.call 1,.call 2],
        first := running, second := reserved, starts := [1],
        composer := Draft.enter (running.slot == .launched) [.text draft]}
    else sent
  else s

-- Interrupt before the next dispatch. Only the active tool gets an end
-- event. Consuming the pending stamp rules out a second settlement.
@[coder_level 3] def escape (s : State) : State :=
  match s.pending with
  | none => s
  | some stamp =>
    let first := Journal.step s.first .record
    let second := Journal.step s.second (.resume false)
    {s with
      first, second, ends := s.ends ++ [1], pending := none, posts := s.posts ++ [stamp],
      saved := s.saved ++ [.output 1 first.slot,.output 2 second.slot,.interrupted],
      composer := {draft := Draft.restore s.composer}, stops := s.stops ++ [.cancelled]}

-- Only an admitted print can append the new prompt. The terminal composer
-- is not durable input. The reload explicitly selects a tool-free host.
@[coder_level 3] def admitted (m : Mode) (g : BashGrants.Grants) (s : State) (prompt : Nat) : State :=
    let allow := (reload m s.key (fresh m s.key g).grants).active
    let input := s.saved ++ [.user prompt]
    let sent := {s with
      composer := {}, wire := s.wire ++ [⟨s.key,input,allow⟩],
      saved := input, posts := s.posts ++ [quoted s.posts.length 10000000]}
    if (engine m allow [.answer]).status = .done then
      {sent with saved := input ++ [.answer 31], stops := s.stops ++ [.endTurn]}
    else sent

@[coder_level 3] def restart (m : Mode) (g : BashGrants.Grants) (s : State) (limit prompt : Nat) : State :=
  if s.admit limit = .allow then admitted m g s prompt else s

@[coder_level 0] structure Schedule where
  stopped : State
  denied : State
  resumed : State

@[coder_level 4] def run (m : Mode) (key draft : Nat) (g : BashGrants.Grants) : Schedule :=
  let stopped := escape (start m key draft g)
  let denied := restart m g stopped 20000000 20
  ⟨stopped,denied,restart m g denied 30000000 30⟩

@[coder_level 3] theorem interruption (m : Mode) (key draft : Nat) (g : BashGrants.Grants) :
    let busy := start m key draft g
    let s := escape busy
    busy.composer.queued = [.text draft] ∧ busy.composer.outbound = [] ∧
    busy.pending = some (quoted 0 20000000) ∧ busy.second.slot = .pending ∧
    s.composer.draft = [.text draft] ∧ s.composer.queued = [] ∧
    s.starts = [1] ∧ s.ends = [1] ∧ s.first.executions = 1 ∧ s.second.executions = 0 ∧
    s.posts = busy.pending.toList ∧ s.pending = none ∧ escape s = s := by
  cases m <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- Admission depends only on the settled ledger. Normalize that ledger
-- before projecting any of the transcript or execution fields.
@[coder_level 3] theorem limits (s : State) (one : s.posts = [quoted 0 20000000]) :
    s.admit 20000000 = .reached ∧ s.admit 30000000 = .allow := by
  simp only [State.admit, State.ledger, one]
  exact ⟨rfl,rfl⟩

@[coder_level 4] theorem schedule (m : Mode) (key draft : Nat) (g : BashGrants.Grants) :
    let stopped := escape (start m key draft g)
    run m key draft g = ⟨stopped,stopped,admitted m g stopped 30⟩ := by
  have one : (escape (start m key draft g)).posts = [quoted 0 20000000] := by cases m <;> rfl
  have h := limits _ one
  simp only [run, restart, h.1, h.2, reduceCtorEq, ↓reduceIte]

@[coder_level 3] theorem no_relaunch (m : Mode) (key draft : Nat) (g : BashGrants.Grants)
    (events : List Journal.Event) :
    let s := (run m key draft g).resumed
    (events.foldl Journal.step s.first).executions ≤ 1 ∧
    (events.foldl Journal.step s.second).executions = 0 := by
  have bound := Journal.at_most_once true ([.reserve,.launch,.record] ++ events)
  rw [List.foldl_append] at bound
  have tail := Journal.no_replay {permission := true, slot := .pending} (Or.inl rfl) false events
  rw [schedule]
  cases m <;> exact ⟨bound,tail⟩

theorem cap_denial (m : Mode) (g : BashGrants.Grants) (s : State) (limit prompt : Nat)
    (blocked : s.admit limit ≠ .allow) : restart m g s limit prompt = s := by
  simp [restart, blocked]

@[coder_level 4] theorem raised_cap_recovery (m : Mode) (key draft : Nat) (g : BashGrants.Grants) :
    let r := run m key draft g
    let held : List Item := [.user 10,.call 1,.call 2,.output 1 .saved,
      .output 2 .interrupted,.interrupted]
    let next := held ++ [.user 30]
    r.stopped.saved = held ∧ r.stopped.admit 20000000 = .reached ∧
    r.denied = r.stopped ∧ r.denied.admit 30000000 = .allow ∧
    r.resumed.wire = [⟨key,[.user 10],true⟩,⟨key,next,false⟩] ∧
    r.resumed.saved = next ++ [.answer 31] ∧
    r.resumed.posts = [quoted 0 20000000,quoted 1 10000000] ∧
    r.resumed.stops = [.cancelled,.endTurn] ∧
    r.resumed.ledger.calls = 2 ∧ r.resumed.ledger.cached = 8 := by
  rw [schedule]
  have one : (escape (start m key draft g)).posts = [quoted 0 20000000] := by cases m <;> rfl
  have h := limits _ one
  cases m <;> exact ⟨rfl,h.1,rfl,h.2,rfl,rfl,rfl,rfl,rfl,rfl⟩

@[coder_level 4] theorem native_agreement (key draft : Nat) (g : BashGrants.Grants) :
    run .graph key draft g = run .native key draft g ∧
    ((run .graph key draft g).resumed.stops.flatMap (logExit .graph)) =
      [.loopbackFailure,.success] ∧
    ((run .native key draft g).resumed.stops.flatMap (logExit .native)) = [] := by
  rw [schedule, schedule]
  exact ⟨rfl,rfl,rfl⟩

@[coder_level 4] def row : List Nat :=
  let r := run .graph 1 12 (fun _ => none)
  let s := r.resumed
  let requests := s.wire.drop r.denied.wire.length
  let input := requests.flatMap Request.input
  let outputs := input.filter fun item => match item with | .output _ _ => true | _ => false
  [r.stopped.composer.draft.count (.text 12),s.starts.length,s.ends.length,
   s.first.executions,s.second.executions,r.denied.wire.length - r.stopped.wire.length,
   requests.length,(requests.filter (·.tools)).length,input.count (.user 12),outputs.length,
   s.ledger.calls,s.ledger.cached,(s.stops.flatMap (logExit .graph)).length]

end Coder.SigilTtyCap

@[coder_level 4] def Coder.sigilTtyCap : List (List Nat) := [SigilTtyCap.row]

@[coder_level 4] theorem Coder.SigilTtyCap.predictions : Coder.sigilTtyCap = [[1,1,1,1,0,0,1,0,0,2,2,8,2]] := rfl
