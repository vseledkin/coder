import Coder.System.Levels
import Coder.Binding
import Coder.Startup
import Coder.Sigil.Hosts
import Coder.Sigil.Workspace

/-! 07.30.3. Authorized ACP, Full, below threshold, no retries or titles.
Each key identifies a chat and its fixed disposable cwd. Each connection has
an explicit Bash grant; a registration means the host also authorized the
one editor-owned name. The MCP call goes through Bash, not a second schema.
Model only completed Responses envelopes and successful journal writes.
Histories omit timing notes, progress chunks and generated tool IDs. -/
namespace Coder.SigilEditor
open SigilHosts (Mode Stop logExit)

@[coder_level 0] inductive Command | write (marker : Nat) | counter | hold
@[coder_level 0] inductive Output | wrote | count (n : Nat) | interrupted
@[coder_level 0] inductive Item
  | user (id : Nat) | call (cmd : Command) | output (out : Output)
  | interrupted | answer (id : Nat)

@[coder_level 0] abbrev History := List Item

-- Live ACP notifications only. Replaying history is not a fresh execution.
@[coder_level 0] inductive Update | start | finish (out : Output) | text (id : Nat) | result (stop : Stop)

@[coder_level 1] structure Connection where
  owner : Nat
  registered : Bool
  calls : Nat := 0
  renew : Bool := false
  rotations : Nat := 0

@[coder_level 1] structure Pending where
  input : History
  output : Output

@[coder_level 2] structure Chat where
  live : Option Connection := none
  binding : Binding.History := .ordinary
  saved : History := []
  pending : Option Pending := none
  replay : History := []
  updates : List Update := []
  writes : List (Nat × Nat) := []  -- observed (cwd, marker), even before shell exit
  busy : Nat := 0

-- The private launch configuration is opaque. Only ownership of the named
-- binding is remembered. A contender cannot replace it between prompts.
@[coder_level 3] def acquire (s : Chat) (peer : Nat) (config : Option Nat) : Chat :=
  match Startup.openTask s.live.isSome true with
  | .accepted =>
    let marker := if config.isSome then Binding.Marker.active else .unrelated
    {s with
      live := some ⟨peer,config.isSome,0,false,0⟩, replay := s.saved,
      binding := Binding.remember s.binding marker}
  | _ => {s with busy := s.busy + 1}

@[coder_level 1] theorem busy_unchanged (s : Chat) (held : s.live.isSome) (peer : Nat) (config : Option Nat) :
    acquire s peer config = {s with busy := s.busy + 1} := by
  simp [acquire, Startup.openTask, held]

@[coder_level 1] def target (s : Chat) (c : Connection) :=
  Binding.resolve s.binding (if c.registered then .active else .unrelated)

@[coder_level 3] theorem server_owned (s : Chat) (peer config : Nat) (free : s.live = none)
    (later : List Binding.Marker) (current : Binding.Marker) :
    let loaded := acquire s peer (some config)
    loaded.live = some ⟨peer,true,0,false,0⟩ ∧ loaded.binding = .owned ∧
    Binding.resolve (later.foldl Binding.remember loaded.binding) current ≠ .globalServer := by
  simp only [acquire, free, Option.isSome_none, Startup.openTask, Bool.false_eq_true,
    ↓reduceIte, Option.isSome_some]
  exact ⟨trivial, by simp [Binding.remember],
    Binding.ownership_survives _ .active (Or.inr (Or.inl rfl)) later current⟩

@[coder_level 1] inductive Action
  | connect (config : Option Nat) | disconnect
  | launch (prompt : Nat) (cmd : Command)
  | cancel | complete (answer : Nat) | direct (prompt answer : Nat)

@[coder_level 0] structure Event where
  key : Nat
  peer : Nat
  action : Action

@[coder_level 0] abbrev Controller := List Agent.Reply → Agent.Turn

@[coder_level 3] def engine : Mode → Controller
  | .native => Agent.run 65536 true
  | .graph => fun rs => rs.foldl (SigilCoder.advance 65536 true) {}

-- A step returns the input of its one decoded provider response, if any.
-- Launch and completion are separate: other chats can run in between.
@[coder_level 0] abbrev Step := Chat × Option History

@[coder_level 3] def launch (s : Chat) (c : Connection) (cwd prompt : Nat) (cmd : Command) : Step :=
  let input : History := s.saved ++ [.user prompt]
  let started (out : Output) : Chat := {s with
    pending := some ⟨input ++ [.call cmd], out⟩, updates := s.updates ++ [.start]}
  match cmd with
  | .hold => (started .interrupted, some input)
  | .write m => ({started .wrote with writes := s.writes ++ [(cwd,m)]}, some input)
  | .counter =>
    if target s c = .editor then
      let next := if c.renew then 1 else c.calls + 1
      let renewed := {c with calls := next, renew := false, rotations := c.rotations + c.renew.toNat}
      ({started (.count next) with live := some renewed}, some input)
    else (s, none)

@[coder_level 1] def answer (s : Chat) (input : History) (text : Nat) : Step :=
  ({s with
    saved := input ++ [.answer text], pending := none,
    updates := s.updates ++ [.text text, .result .endTurn]}, some input)

@[coder_level 3] def act (ctrl : Controller) (cwd : Nat) (s : Chat) (c : Connection) (a : Action) : Step :=
  match s.pending, a with
  | none, .disconnect => ({s with live := none}, none)
  | none, .launch prompt cmd =>
    if (ctrl [.bash]).runs = 1 then launch s c cwd prompt cmd else (s, none)
  | none, .direct prompt text =>
    if (ctrl [.answer]).status = .done then answer s (s.saved ++ [.user prompt]) text
    else (s, none)
  | some p, .complete text =>
    if (ctrl [.bash,.answer]).status = .done then
      answer {s with updates := s.updates ++ [.finish p.output]} (p.input ++ [.output p.output]) text
    else (s, none)
  | some p, .cancel =>
    ({s with
      live := some {c with renew := c.registered},
      pending := none, saved := p.input ++ [.output .interrupted, .interrupted],
      updates := s.updates ++ [.finish .interrupted, .result .cancelled]}, none)
  | _, _ => (s, none)

@[coder_level 3] def route (ctrl : Controller) (key : Nat) (s : Chat) (e : Event) : Step :=
  if e.key ≠ key then (s, none) else
  match e.action, s.live with
  | .connect config, _ => (acquire s e.peer config, none)
  | a, some c => if e.peer = c.owner then act ctrl key s c a else (s, none)
  | _, _ => (s, none)

@[coder_level 0] structure Request where
  cacheKey : Nat
  input : History
  bash : Bool

@[coder_level 3] structure Trace where
  chat : Chat := {}
  wire : List Request := []
  usage : Accounting.Ledger := {}

@[coder_level 3] def step (ctrl : Controller) (key : Nat) (t : Trace) (e : Event) : Trace :=
  let (chat, sent) := route ctrl key t.chat e
  match sent with
  | none => {t with chat}
  | some input => ⟨chat, t.wire ++ [⟨key,input,true⟩],
      Accounting.record t.usage (SigilProvider.usage t.usage.calls)⟩

def run (mode : Mode) (key : Nat) (es : List Event) : Trace :=
  es.foldl (step (engine mode) key) {}

@[coder_level 3] theorem native_agreement (key : Nat) (es : List Event) :
    run .graph key es = run .native key es := by
  have same : engine .graph = engine .native := funext (SigilCoder.history_agrees 65536 true)
  rw [run, run, same]

-- Only the addressed chat is changed, even if another shell is running.
@[coder_level 2] theorem chat_isolation (mode : Mode) (key : Nat) (e : Event) (other : e.key ≠ key)
    (before after : List Event) :
    run mode key (before ++ e :: after) = run mode key (before ++ after) := by
  simp [run, List.foldl_append, step, route, other]

@[coder_level 2] theorem private_config (mode : Mode) (key peer x y : Nat) (before after : List Event) :
    run mode key (before ++ ⟨key,peer,.connect (some x)⟩ :: after) =
    run mode key (before ++ ⟨key,peer,.connect (some y)⟩ :: after) := by
  simp [run, List.foldl_append, step, route, acquire]

-- Cancellation closes one live tool without another request, posting or
-- rollback. Neither a late completion nor another cancel can settle it twice.
@[coder_level 2] theorem cancel_once (mode : Mode) (key : Nat) (t : Trace) (c : Connection) (p : Pending)
    (owner : t.chat.live = some c) (running : t.chat.pending = some p) (late : Nat) :
    let next := step (engine mode) key t ⟨key,c.owner,.cancel⟩
    next.chat.saved = p.input ++ [.output .interrupted,.interrupted] ∧
    next.chat.updates = t.chat.updates ++ [.finish .interrupted,.result .cancelled] ∧
    next.chat.writes = t.chat.writes ∧ next.wire = t.wire ∧ next.usage = t.usage ∧
    step (engine mode) key next ⟨key,c.owner,.complete late⟩ = next ∧
    step (engine mode) key next ⟨key,c.owner,.cancel⟩ = next := by
  simp [step, route, owner, act, running]

@[coder_level 3] theorem resume (mode : Mode) (key peer prompt text : Nat) (t : Trace) (cfg : Option Nat)
    (free : t.chat.live = none) (idle : t.chat.pending = none) :
    let loaded := step (engine mode) key t ⟨key,peer,.connect cfg⟩
    let done := step (engine mode) key loaded ⟨key,peer,.direct prompt text⟩
    loaded.chat.replay = t.chat.saved ∧ done.chat.saved = t.chat.saved ++ [.user prompt,.answer text] ∧
    done.wire = t.wire ++ [⟨key,t.chat.saved ++ [.user prompt],true⟩] ∧
    done.chat.writes = t.chat.writes ∧ done.chat.updates = t.chat.updates ++ [.text text,.result .endTurn] ∧
    done.usage = Accounting.record t.usage (SigilProvider.usage t.usage.calls) := by
  have ok : (engine mode [.answer]).status = .done := by cases mode <;> rfl
  simp [step, route, acquire, Startup.openTask, free, idle, act, ok, answer]

-- One posting per decoded request, indexed across reloads. The first has
-- eight measured reads and all later reports measure zero; none is priced.
@[coder_invariant, coder_level 3] def Valid (key : Nat) (t : Trace) : Prop :=
  t.usage = SigilWorkspace.ledger t.wire.length ∧
  ∀ r ∈ t.wire, r.cacheKey = key ∧ r.bash

@[coder_level 3] theorem accounting (mode : Mode) (key : Nat) (es : List Event) : Valid key (run mode key es) := by
  suffices ∀ t, Valid key t → Valid key (es.foldl (step (engine mode) key) t) from
    this {} ⟨rfl, by simp⟩
  induction es with
  | nil => exact fun _ h => h
  | cons e es ih =>
    intro t h
    apply ih
    obtain ⟨prior, keys⟩ := h
    unfold step
    cases route (engine mode) key t.chat e with
    | mk chat sent =>
      cases sent with
      | none => exact ⟨prior, keys⟩
      | some input =>
        constructor
        · simp only [prior, (SigilWorkspace.usage_totals t.wire.length).1]
          simp [SigilWorkspace.ledger, List.range_succ]
        · intro r hr
          rcases List.mem_append.mp hr with h | h
          · exact keys r h
          · cases List.mem_singleton.mp h; exact ⟨rfl, rfl⟩

@[coder_level 3] theorem usage_totals (mode : Mode) (key : Nat) (es : List Event) :
    let t := run mode key es
    let n := t.wire.length
    t.usage.calls = n ∧ t.usage.input = 40 * n ∧ t.usage.output = 2 * n ∧
    t.usage.complete ∧ t.usage.cached = (if n = 0 then 0 else 8) := by
  dsimp only
  rw [(accounting mode key es).1]
  exact SigilWorkspace.usage_totals _

-- Only the lease holder may release, cancel, or advance the worker.
@[coder_level 1] theorem owner_only (mode : Mode) (key peer : Nat) (t : Trace) (c : Connection)
    (owner : t.chat.live = some c) (other : peer ≠ c.owner) (a : Action)
    (notLoad : ∀ cfg, a ≠ .connect cfg) :
    step (engine mode) key t ⟨key,peer,a⟩ = t := by
  cases a <;> simp_all [step, route]

-- One call to the registered name and a successful answer. The second
-- request carries this worker's next output, not the previous tool result.
@[coder_level 3] theorem broker_prompt (mode : Mode) (key peer n prompt text : Nat) (t : Trace)
    (owner : t.chat.live = some ⟨peer,true,n,false,0⟩) (idle : t.chat.pending = none) :
    let started := step (engine mode) key t ⟨key,peer,.launch prompt .counter⟩
    let done := step (engine mode) key started ⟨key,peer,.complete text⟩
    let input := t.chat.saved ++ [.user prompt]
    let followup := input ++ [.call .counter,.output (.count (n+1))]
    done.chat.live = some ⟨peer,true,n+1,false,0⟩ ∧ done.chat.pending = none ∧
    done.chat.saved = followup ++ [.answer text] ∧
    done.wire = t.wire ++ [⟨key,input,true⟩,⟨key,followup,true⟩] ∧
    done.chat.updates = t.chat.updates ++ [.start,.finish (.count (n+1)),.text text,.result .endTurn] := by
  have go : (engine mode [.bash]).runs = 1 := by cases mode <;> rfl
  have ok : (engine mode [.bash,.answer]).status = .done := by cases mode <;> rfl
  simp [step, route, owner, idle, act, go, ok, launch, target, Binding.resolve, answer]

@[coder_level 3] theorem refresh (mode : Mode) (key peer cfg : Nat) (t : Trace) (c : Connection)
    (owner : t.chat.live = some c) (idle : t.chat.pending = none) :
    let dropped := step (engine mode) key t ⟨key,c.owner,.disconnect⟩
    let loaded := step (engine mode) key dropped ⟨key,peer,.connect (some cfg)⟩
    dropped.chat.live = none ∧ loaded.chat.live = some ⟨peer,true,0,false,0⟩ ∧
    loaded.chat.saved = t.chat.saved ∧ loaded.chat.replay = t.chat.saved ∧
    loaded.wire = t.wire ∧ loaded.usage = t.usage := by
  simp [step, route, owner, act, idle, acquire, Startup.openTask]

@[coder_level 0] def Trace.starts (t : Trace) := (t.chat.updates.filter fun
  | .start => true | _ => false).length

@[coder_level 0] def Trace.ends (t : Trace) := t.chat.updates.filterMap fun
  | .finish out => some out | _ => none

@[coder_level 0] def Trace.stops (t : Trace) := t.chat.updates.filterMap fun
  | .result stop => some stop | _ => none

-- Observe only the new output at the end of each followup on the wire.
@[coder_level 0] def Trace.counts (t : Trace) := t.wire.filterMap fun r =>
  match r.input.getLast? with
  | some (.output (.count n)) => some n
  | _ => none

-- Editor 1 holds A open after its write; the B answer precedes cancellation.
-- Editor 2 then loads A with a fresh, explicit Bash grant.
@[coder_level 0] def concurrent : List Event := [
  ⟨1,1,.connect none⟩, ⟨2,1,.connect none⟩, ⟨1,1,.launch 10 (.write 1)⟩,
  ⟨2,1,.launch 20 (.write 2)⟩, ⟨2,1,.complete 21⟩, ⟨1,1,.cancel⟩,
  ⟨1,1,.disconnect⟩, ⟨2,1,.disconnect⟩, ⟨1,2,.connect none⟩, ⟨1,2,.direct 30 31⟩]

theorem before_cancel (mode : Mode) :
    let events := concurrent.take 5
    let a := run mode 1 events
    let b := run mode 2 events
    a.chat.writes = [(1,1)] ∧ a.chat.updates = [.start] ∧ a.chat.pending.isSome ∧
    b.chat.writes = [(2,2)] ∧ b.stops = [.endTurn] ∧ b.chat.pending = none := by
  cases mode <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem shell_order (mode : Mode) :
    let a := run mode 1 concurrent
    let b := run mode 2 concurrent
    let held : History := [.user 10,.call (.write 1),.output .interrupted,.interrupted]
    let wrote : History := [.user 20,.call (.write 2),.output .wrote]
    a.chat.writes = [(1,1)] ∧ b.chat.writes = [(2,2)] ∧
    a.chat.updates = [.start,.finish .interrupted,.result .cancelled,.text 31,.result .endTurn] ∧
    b.chat.updates = [.start,.finish .wrote,.text 21,.result .endTurn] ∧
    a.chat.replay = held ∧ a.chat.saved = held ++ [.user 30,.answer 31] ∧
    a.wire = [⟨1,[.user 10],true⟩,⟨1,held ++ [.user 30],true⟩] ∧
    b.chat.saved = wrote ++ [.answer 21] ∧
    b.wire = [⟨2,[.user 20],true⟩,⟨2,wrote,true⟩] := by
  cases mode <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

def editorRow :=
  let a := run .graph 1 concurrent
  let b := run .graph 2 concurrent
  let stops := a.stops ++ b.stops
  let offered := a.wire.getLast?.any (·.bash)
  [a.wire.length, b.wire.length, a.starts, a.ends.length, b.starts, b.ends.length,
   a.usage.calls, b.usage.calls, a.stops.count .cancelled, stops.count .endTurn,
   offered.toNat, (stops.flatMap (logExit .graph)).length, a.usage.cached + b.usage.cached]

-- Peer 2 attempts an overlapping load. Peer 3 re-registers the same name
-- after peer 1 disconnects, so it gets a fresh worker but the same history.
@[coder_level 0] def binding : List Event := [
  ⟨1,1,.connect (some 7)⟩, ⟨1,1,.launch 10 .counter⟩, ⟨1,1,.complete 11⟩,
  ⟨1,2,.connect none⟩, ⟨1,1,.launch 20 .counter⟩, ⟨1,1,.complete 21⟩,
  ⟨1,1,.disconnect⟩, ⟨1,3,.connect (some 7)⟩,
  ⟨1,3,.launch 30 .counter⟩, ⟨1,3,.complete 31⟩]

theorem broker_order (mode : Mode) :
    let t := run mode 1 binding
    let prior : History := [.user 10,.call .counter,.output (.count 1),.answer 11,
      .user 20,.call .counter,.output (.count 2),.answer 21]
    t.chat.replay = prior ∧ t.chat.saved = prior ++ [.user 30,.call .counter,.output (.count 1),.answer 31] ∧
    t.chat.busy = 1 ∧ t.chat.live = some ⟨3,true,1,false,0⟩ ∧ t.counts = [1,2,1] ∧
    t.ends = [.count 1,.count 2,.count 1] := by
  cases mode <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

def mcpRow :=
  let t := run .graph 1 binding
  t.counts ++ [t.chat.busy, t.wire.length, t.ends.length, t.stops.count .endTurn,
    t.usage.calls, (t.stops.flatMap (logExit .graph)).length]

-- The lease survives a cancellation, but a registered worker does not.
-- Observe replacement at the next counter call (no intervening prompt).
@[coder_level 3] theorem renew_after_cancel (mode : Mode) (key peer n rotations : Nat)
    (p : Pending) (t : Trace) (running : t.chat.pending = some p)
    (owner : t.chat.live = some ⟨peer,true,n,false,rotations⟩) :
    let stopped := step (engine mode) key t ⟨key,peer,.cancel⟩
    let started := step (engine mode) key stopped ⟨key,peer,.launch 12 .counter⟩
    stopped.chat.live = some ⟨peer,true,n,true,rotations⟩ ∧
    started.chat.live = some ⟨peer,true,1,false,rotations+1⟩ ∧
    started.chat.binding = t.chat.binding := by
  have go : (engine mode [.bash]).runs = 1 := by cases mode <;> rfl
  simp [step, route, act, owner, running, go, launch, target, Binding.resolve]

@[coder_level 0] def reset : List Event := [
  ⟨1,1,.connect (some 7)⟩, ⟨1,1,.launch 10 .counter⟩, ⟨1,1,.complete 11⟩,
  ⟨1,1,.launch 20 .hold⟩, ⟨1,1,.cancel⟩,
  ⟨1,1,.launch 30 .counter⟩, ⟨1,1,.complete 31⟩]

def resetRow :=
  let t := run .graph 1 reset
  t.counts ++ [t.stops.count .cancelled, (t.chat.live.map (·.rotations)).getD 0,
    t.wire.length, t.usage.calls, (t.stops.flatMap (logExit .graph)).length]

theorem reset_prediction : resetRow = [1,1,1,1,5,5,3] := rfl

theorem predictions : editorRow = [2,2,1,1,1,1,2,2,1,2,1,3,16] ∧
    mcpRow = [1,2,1,1,6,3,3,6,3] := ⟨rfl,rfl⟩

end Coder.SigilEditor

def Coder.sigilEditor := [SigilEditor.editorRow]
def Coder.sigilEditorMcp := [SigilEditor.mcpRow]
def Coder.sigilEditorReset := [SigilEditor.resetRow]
