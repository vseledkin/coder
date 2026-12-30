import Coder.System.Levels
import Coder.Sigil.Hosts
import Coder.Sigil.ManualSession
import Coder.Sigil.Workspace

/-! 07.30.4. An admitted, fresh full-screen chat with explicit Bash, Full and
non-streaming Responses. Successful local writes, no retries, steering, titles
or automatic compaction. IDs distinguish synthetic prompts and shell payloads.
The local effect log is an observer, not part of the saved conversation. -/
namespace Coder.SigilTerminalAgent
open SigilHosts (Mode Stop logExit)
open BashGrants (Chat Grants Selection)

-- Eligibility here means permission to use the *native grant store*, not
-- permission to run a shell. The graph has only the live terminal choice.
@[coder_level 0] def persistent : Mode → Bool | .native => true | .graph => false

@[coder_level 1] def select (g : Grants) (s : Selection) : Chat :=
  ⟨BashGrants.write g s, BashGrants.enabled g s⟩

@[coder_level 1] def fresh (m : Mode) (key : Nat) (g : Grants) :=
  select g ⟨key,key,persistent m,.allow⟩

@[coder_level 1] def tools (m : Mode) (key : Nat) (c : Chat) (on : Bool) :=
  BashGrants.menu c key key (persistent m) true true (some on)

-- Resume with --session-program, or --no-bash for the native control.
@[coder_level 1] def reload (m : Mode) (key : Nat) (g : Grants) :=
  select g (match m with
    | .graph => SigilSession.graphSelection key key false
    | .native => ⟨key,key,true,.revoke⟩)

@[coder_level 1] theorem menu_change (m : Mode) (key : Nat) (c : Chat) (on : Bool) :
    (tools m key c on).active = on ∧
    tools .graph key c on = ⟨c.grants,on⟩ := by
  obtain ⟨g,active⟩ := c
  cases m <;> cases on <;> cases active <;> exact ⟨rfl,rfl⟩

@[coder_level 2] theorem grant_isolation (key : Nat) (g : Grants) (picks : List Bool) :
    let initial := fresh .graph key g
    let last := picks.foldl (tools .graph key) initial
    initial.active ∧ last.grants = g ∧ last.active = picks.getLast?.getD true ∧
    reload .graph key last.grants = ⟨g,false⟩ := by
  have changes (c : Chat) : picks.foldl (tools .graph key) c =
      ⟨c.grants,picks.getLast?.getD c.active⟩ := by
    induction picks generalizing c with
    | nil => rfl
    | cons on rest ih =>
      rw [List.foldl_cons, (menu_change .graph key c on).2, ih]
      cases rest <;> rfl
  dsimp only
  rw [changes]
  exact ⟨rfl,rfl,rfl,rfl⟩

@[coder_level 0] inductive Item
  | shell (id : Nat) | user (id : Nat) | call (hold : Bool)
  | wrote | interruptedOutput | interrupted | answer (id : Nat)
  deriving DecidableEq

@[coder_level 0] inductive Effect | localShell (id : Nat) | start | write | finish
  deriving DecidableEq

@[coder_level 0] structure Request where
  key : Nat
  input : List Item
  bash : Bool

@[coder_level 1] structure Trace where
  key : Nat
  saved : List Item := []
  wire : List Request := []
  usage : Accounting.Ledger := {}
  effects : List Effect := []
  running : Bool := false
  composer : Draft.State := {}
  stops : List Stop := []
  compact : List SigilManualSession.Outcome := []

-- /compact visits the manual entry once; the empty chat needs no provider.
@[coder_level 1] def emptyCompact (key : Nat) : Trace :=
  {key, compact := [SigilManualSession.command false none]}

-- Both commands exit successfully while idle. Only a shareable result is
-- delivered to context. Neither shell is a model tool or provider turn.
@[coder_level 3] def Trace.shell (t : Trace) (allow hidden : Bool) (id : Nat) : Trace :=
  let env : Manual.Field → Bool := fun
    | .granted => allow | .available => true | .privateMode => hidden | _ => false
  let shared := Manual.deliver ⟨env,true,false⟩ == some .context
  if Manual.allows env Manual.runGuard then
    {t with
      effects := t.effects ++ [.localShell id],
      saved := if shared then t.saved ++ [.shell id] else t.saved}
  else t

@[coder_level 3] theorem private_shell (t : Trace) (id : Nat) :
    t.shell true true id = {t with effects := t.effects ++ [.localShell id]} ∧
    t.shell true false id = {t with
      effects := t.effects ++ [.localShell id], saved := t.saved ++ [.shell id]} ∧
    t.shell false false id = t := ⟨rfl,rfl,rfl⟩

@[coder_level 2] def engine (m : Mode) (allow : Bool) (rs : List Agent.Reply) : Agent.Turn :=
  match m with
  | .native => Agent.run 65536 allow rs
  | .graph => rs.foldl (SigilCoder.advance 65536 allow) {}

-- Every request here has one decoded envelope, including the Bash call
-- whose shell will be interrupted. Posting ordinals span the restart.
@[coder_level 3] def Trace.post (t : Trace) (allow : Bool) (input : List Item) : Trace :=
  {t with
    wire := t.wire ++ [⟨t.key,input,allow⟩],
    usage := Accounting.record t.usage (SigilProvider.usage t.usage.calls)}

@[coder_level 3] def Trace.launch (t : Trace) (m : Mode) (allow hold : Bool) (prompt : Nat) : Trace :=
  let input := t.saved ++ [.user prompt]
  let turn := engine m allow [.bash]
  let sent := t.post allow input
  if turn.runs = 1 then
    {sent with
      saved := input ++ [.call hold], running := true,
      effects := t.effects ++ [.start,.write]}
  else sent

@[coder_level 3] def Trace.answer (t : Trace) (m : Mode) (allow : Bool) (prior : List Agent.Reply)
    (input : List Item) (text : Nat) : Trace :=
  let sent := t.post allow input
  if (engine m allow (prior ++ [.answer])).status = .done then
    {sent with saved := input ++ [.answer text], stops := t.stops ++ [.endTurn]}
  else sent

@[coder_level 3] def Trace.direct (t : Trace) (m : Mode) (allow : Bool) (prompt text : Nat) :=
  t.answer m allow [] (t.saved ++ [.user prompt]) text

@[coder_level 3] def Trace.finish (t : Trace) (m : Mode) (allow : Bool) (text : Nat) : Trace :=
  if t.running then
    let done : Trace := {t with running := false, effects := t.effects ++ [.finish]}
    done.answer m allow [.bash] (t.saved ++ [.wrote]) text
  else t

@[coder_level 3] def Trace.queue (t : Trace) (draft : Nat) : Trace :=
  {t with composer := Draft.enter t.running [.text draft]}

@[coder_level 3] def Trace.escape (t : Trace) : Trace :=
  if t.running then
    {t with
      running := false, effects := t.effects ++ [.finish],
      saved := t.saved ++ [.interruptedOutput,.interrupted], stops := t.stops ++ [.cancelled],
      composer := {draft := Draft.restore t.composer}}
  else t

@[coder_level 3] theorem cancel_once (t : Trace) (busy : t.running) (draft late : Nat) (m : Mode) (allow : Bool) :
    let queued := t.queue draft
    let done := queued.escape
    queued.composer.queued = [.text draft] ∧ queued.composer.outbound = [] ∧
    done.composer.draft = [.text draft] ∧ done.composer.queued = [] ∧
    done.saved = t.saved ++ [.interruptedOutput,.interrupted] ∧
    done.effects = t.effects ++ [.finish] ∧ done.stops = t.stops ++ [.cancelled] ∧
    done.usage = t.usage ∧ done.wire = t.wire ∧ done.escape = done ∧
    done.finish m allow late = done := by
  have waiting : (t.queue draft).composer = {queued := [.text draft]} := by
    simp only [Trace.queue, busy]
    rfl
  exact ⟨congrArg Draft.State.queued waiting, congrArg Draft.State.outbound waiting, by
    simp [Trace.queue, Trace.escape, Trace.finish, busy, Draft.restore_exact]⟩

-- IDs 1 and 2 stand for the private and shared command plus output.
def transitions (m : Mode) (key : Nat) (g : Grants) : Trace × Chat :=
  let c := fresh m key g
  let localRuns := ((emptyCompact key).shell c.active true 1).shell c.active false 2
  let first := (localRuns.launch m c.active false 10).finish m c.active 11
  let off := tools m key c false
  let second := first.direct m off.active 20 21
  let on := tools m key off true
  (second.direct m on.active 30 31, on)

theorem shell_order (m : Mode) (key : Nat) (g : Grants) :
    let t := (transitions m key g).1
    let first : List Item := [.shell 2,.user 10]
    let followup := first ++ [.call false,.wrote]
    let off := followup ++ [.answer 11,.user 20]
    let on := off ++ [.answer 21,.user 30]
    t.compact = [.unchanged] ∧ t.effects = [.localShell 1,.localShell 2,.start,.write,.finish] ∧
    t.wire = [⟨key,first,true⟩,⟨key,followup,true⟩,⟨key,off,false⟩,⟨key,on,true⟩] ∧
    t.saved = on ++ [.answer 31] ∧ t.stops = [.endTurn,.endTurn,.endTurn] := by
  cases m <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

def interrupt (m : Mode) (key : Nat) (g : Grants) (draft : Nat) : Trace :=
  let c := fresh m key g
  let started := Trace.launch {key} m c.active true 10
  (started.queue draft).escape

-- Clear the recovered draft before quitting. Reload from the same saved
-- history and receipts, but choose authority again, not from the old UI.
def resume (m : Mode) (key : Nat) (g : Grants) (draft : Nat) : Trace :=
  let stopped := interrupt m key g draft
  let cleared := {stopped with composer := {}}
  let c := reload m key (fresh m key g).grants
  cleared.direct m c.active 30 31

theorem resume_history (m : Mode) (key : Nat) (g : Grants) (draft : Nat) :
    let stopped := interrupt m key g draft
    let t := resume m key g draft
    let held : List Item := [.user 10,.call true,.interruptedOutput,.interrupted]
    stopped.saved = held ∧ stopped.composer.draft = [.text draft] ∧
    stopped.effects = [.start,.write,.finish] ∧ t.effects = stopped.effects ∧
    t.wire = [⟨key,[.user 10],true⟩,⟨key,held ++ [.user 30],false⟩] ∧
    t.saved = held ++ [.user 30,.answer 31] ∧ t.stops = [.cancelled,.endTurn] ∧
    t.usage = Accounting.record stopped.usage (SigilProvider.usage 1) := by
  cases m <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- Compare normalized observations, not native grant files or graph-only markers.
theorem native_agreement (key draft : Nat) (g : Grants) :
    (transitions .graph key g).1 = (transitions .native key g).1 ∧
    interrupt .graph key g draft = interrupt .native key g draft ∧
    resume .graph key g draft = resume .native key g draft := ⟨rfl,rfl,rfl⟩

@[coder_level 3] def Counted (t : Trace) : Prop :=
  let n := t.wire.length
  t.usage.calls = n ∧ t.usage.input = 40 * n ∧ t.usage.output = 2 * n ∧
    t.usage.complete ∧ t.usage.cached = 8

@[coder_level 3] theorem usage_totals (m : Mode) (key draft : Nat) (g : Grants) :
    Counted (transitions m key g).1 ∧ Counted (interrupt m key g draft) ∧
    Counted (resume m key g draft) := by
  cases m <;> exact ⟨SigilWorkspace.usage_totals 4, SigilWorkspace.usage_totals 1,
    SigilWorkspace.usage_totals 2⟩

@[coder_level 0] def Trace.offered (t : Trace) (n : Nat) := (t.wire[n]?.any (·.bash)).toNat

@[coder_level 0] def Trace.markers (t : Trace) (m : Mode) := (t.stops.flatMap (logExit m)).length

@[coder_level 0] def Trace.manualMarkers (t : Trace) : Mode → Nat
  | .graph => t.compact.length
  | .native => 0

def ttyRow :=
  let result := transitions .graph 1 (fun _ => none)
  let t := result.1
  let c := result.2
  let input := (t.wire.head?.map Request.input).getD []
  [t.offered 0,t.offered 1,t.offered 2,t.offered 3,
   (input.contains (.shell 2)).toNat,(input.contains (.shell 1)).toNat,
   t.effects.count .start,t.effects.count .finish,(t.effects.contains .write).toNat,
   t.usage.calls,t.usage.cached,t.markers .graph,t.manualMarkers .graph,(c.grants 1).isSome.toNat]

def cancelRow :=
  let stopped := interrupt .graph 1 (fun _ => none) 12
  let t := resume .graph 1 (fun _ => none) 12
  [t.offered 0,stopped.composer.draft.count (.text 12),t.effects.count .start,
   t.effects.count .finish,t.effects.count .write,t.stops.count .cancelled,t.offered 1,
   (t.wire.any fun r => r.input.contains (.user 12)).toNat,
   t.usage.calls,t.usage.cached,t.markers .graph]

theorem predictions : ttyRow = [1,1,0,1,1,0,1,1,1,4,8,3,1,0] ∧
    cancelRow = [1,1,1,1,1,1,0,0,2,8,2] := ⟨rfl,rfl⟩

end Coder.SigilTerminalAgent

def Coder.sigilTty := [SigilTerminalAgent.ttyRow]
def Coder.sigilTtyCancel := [SigilTerminalAgent.cancelRow]
