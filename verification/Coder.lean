import Coder.System
import Coder.Scope
import Coder.ScopeStream
import Coder.ScopeProducer
import Coder.ScopeDispatch
import Coder.ScopeCatalog
import Coder.ScopeNavigation
import Coder.ScopeActivity
import Coder.ScopeAttach
import Coder.ScopeTelemetry
import Coder.ScopeHub
import Coder.ScopeWorkspace
import Coder.ScopeInspector
import Coder.Release
import Coder.ContextState
import Coder.ContextPolicies
import Coder.CoreContext
import Coder.MemoryTrial
import Coder.TraceDelta
import Coder.Trajectory
import Coder.TaskRegistry
import Coder.EvidencePool
import Coder.ControlPool
import Coder.BuildReuse
import Coder.UsageRepair
import Coder.SchedulerRepair
import Coder.ConfigMigration
import Coder.Pareto
import Coder.WorkPlanner
import Coder.Sigil.Consistency
import Coder.Sigil.Goal
import Coder.Sigil.Compaction
import Coder.Sigil.Replay
import Coder.Sigil.Frames
import Coder.Sigil.Full
import Coder.Sigil.Loopback
import Coder.Sigil.Recovery
import Coder.Sigil.Tools
import Coder.Sigil.Repair
import Coder.Sigil.History
import Coder.Sigil.Provider
import Coder.Sigil.ToolCut
import Coder.Sigil.Projection
import Coder.Sigil.Steered
import Coder.Sigil.Queue
import Coder.Sigil.Disconnect
import Coder.Sigil.Storage
import Coder.Sigil.Intent
import Coder.Sigil.Persistence
import Coder.Sigil.Progress
import Coder.Sigil.Joint
import Coder.Sigil.Authority
import Coder.Sigil.Workspace
import Coder.Sigil.WorkspaceGuard
import Coder.Sigil.Editor
import Coder.Sigil.EditorGuard
import Coder.Sigil.Standalone
import Coder.Sigil.StandaloneGuard
import Coder.Sigil.Protocol
import Coder.Sigil.Wire
import Coder.Sigil.TerminalAgent
import Coder.Sigil.TerminalGuard
import Coder.Sigil.Overhead
import Coder.Sigil.Lease
import Coder.Sigil.PublishCut
import Coder.Sigil.Session
import Coder.Sigil.Spending
import Coder.Sigil.Hosts
import Coder.Sigil.Manual
import Coder.Sigil.ManualSession
import Coder.Sigil.Checkpoint
import Coder.Selection
import Coder.Trust
import Coder.Attachments
import Coder.Vim
import Coder.Progress
import Coder.PromptReload
import Coder.Choice
import Coder.Imports
import Coder.Worktree
import Coder.Product
import Coder.Interactive
import Coder.Faults
import Coder.Retry
import Coder.Retention
import Coder.Paste
import Coder.Summary
import Coder.Pricing
import Coder.ProviderCache
import Coder.CacheReplay
import Coder.Adaptive
import Coder.Continuation
import Coder.CheckpointRisk
import Coder.TierCrossing
import Coder.WriteDefaults
import Coder.SessionEconomics
import Coder.Billing
import Coder.Terminal
import Coder.Rendering
import Coder.Accounting
import Coder.ImageBoundary
import Coder.Playback
import Coder.Pairs
import Coder.ContextUI
import Coder.Framing
import Coder.Pagination
import Coder.ToolResult
import Coder.Followup
import Coder.Transcript
import Coder.Steering
import Coder.Hooks
import Coder.Manual
import Coder.Draft
import Coder.Switch
import Coder.Preferences
import Coder.SharedVoice
import Coder.Voice
import Coder.Login
import Coder.Connection
import Coder.Launch
import Coder.Invocation
import Coder.BashGrants
import Coder.Binding
import Coder.Startup
import Coder.SessionFiles
import Coder.Discovery
import Coder.AgentPicker
import Coder.Catalog
import Coder.Design
import Coder.Effort

/- Each receipt includes the input where it varies. Exact list equality
   checks the case inventory, order, multiplicity and all projected results. -/
namespace Coder

@[coder_level 0] private def codes (s : String) : List Nat := s.toList.map Char.toNat

@[coder_level 2] def imageOwners := Attachments.runs
def vimCounts := Vim.runs
@[coder_level 2] def progressNotes := Progress.requests
def promptReload := PromptReload.runs
def ptyGeometry := Terminal.ptyGeometry
def hookLists := Hooks.runs
def launchConflicts := Invocation.runs
@[coder_level 2] def bashGrants := BashGrants.runs
@[coder_level 2] def toolsRepair := BashGrants.repairRuns
@[coder_level 2] def toolsMenu := BashGrants.menuRuns
def shellReadiness := Manual.readiness
def choicePackets := Choice.packets
def primaryChoice := Choice.runs
@[coder_level 2] def timedNotes := Progress.timed
@[coder_level 2] def uniqueUsage := Imports.runs
def ignoredPaths := Worktree.runs
@[coder_level 4] def productRuns := Product.runs
@[coder_level 4] def terminalJourney := Product.Interactive.runs
def replyFaults := Faults.runs
def heartbeatDeadlines := Retry.Heartbeat.runs
def heartbeatRecovery := Retry.Heartbeat.recovery
@[coder_level 2] def retryLayers := Retry.runs
@[coder_level 0] def fixtureOrder := EvidencePool.fixtureOrder
@[coder_level 0] def evidencePool := EvidencePool.runs
def controlPool := ControlPool.runs
def folderTrust := Trust.runs
@[coder_level 2] def loginCallbacks := Login.runs
def conversionPairs := Connection.conversionRuns
def historyGuard := Connection.Continuity.runs
@[coder_level 2] def agentPicker := AgentPicker.runs
@[coder_level 3] def modelSwitch := Connection.Picker.runs
@[coder_level 2] def terminalSwitch := Connection.terminalRuns
@[coder_level 3] def switchPrices := SessionEconomics.migration
@[coder_level 2] def providerSwitch := Connection.providerRuns
def codexLifecycle := Login.Codex.lifecycle
def codexLogin := Login.Codex.runs
@[coder_level 3] def sessionFiles := SessionFiles.runs
@[coder_level 2] def taskStart := Startup.taskRuns
@[coder_level 0] def traceResume := TraceDelta.resume
@[coder_level 0] def traceEdits := TraceDelta.edits
def sessionSelection := Selection.removals
def sessionExports := Selection.exports
@[coder_level 2] def gcLocks := Retention.locks
def gcTraces := Retention.traces
@[coder_level 2] def snapshotPath := Retention.snapshot
def pasteEdits := Paste.edits
def pasteDispatch := Paste.dispatch
@[coder_level 3] def pasteDelivery := Paste.delivery
def summaryModes := Summary.modes
def summaryText := Summary.streamed
@[coder_level 2] def thinkingFrames := Summary.thinkingFrames
@[coder_level 0] def activityRows := Terminal.activityRows
def activityDelay := Terminal.activityDelay
@[coder_level 2] def frameWrites := Terminal.frameWrites
@[coder_level 2] def scrollAnchor := Rendering.Scroll.runs
def scrollNotices := Rendering.Scroll.notices
@[coder_level 0] def scrollRetention := Rendering.Scroll.retention
@[coder_level 2] def streamCache := Rendering.streamCache
@[coder_level 2] def previewHold := Rendering.previewHold
def contextGutter := Rendering.contextGutter
@[coder_level 2] def sessionEconomics :=
  SessionEconomics.trace ++ SessionEconomics.ratios ++ SessionEconomics.display ++
  SessionEconomics.footerSamples ++ SessionEconomics.compactFooter
@[coder_level 2] def legacyLedger := SessionEconomics.legacyLedger
@[coder_level 2] def compactionTotals := SessionEconomics.compactionTotals
@[coder_level 2] def economicRecovery := SessionEconomics.recovery
@[coder_level 2] def summaryRecovery := SessionEconomics.summaryRecovery
@[coder_level 3] def summaryReplay := Billing.replayRows
@[coder_level 3] def summaryAdmission := Billing.admission
@[coder_level 2] def pendingBilling := Billing.pendingRows
@[coder_level 2] def forkBilling := Billing.forkRows
def noticeRows := Rendering.noticeRows

open Pricing in
@[coder_level 3] def cachePrices : List (List Nat) :=
  let usage := fun read written extended => some (Counts.mk 10 read written extended)
  let flat : List Int := [10000,1000,1000,2000,10000]
  let credit : List Int := [10000,-9000,1000,2000,10000]
  let five := usage 5 0 0
  let plain := usage 0 0 0
  let overlap := usage 9 2 0
  let full := usage 8 2 1
  let cases := [
    observed five flat, observed five credit,
    observed (usage 0 3 0) [10000,1000,-20000,-40000,10000],
    observed overlap flat, observed (usage 11 0 0) flat,
    observed (usage 5 2 3) flat, observed full flat,
    observed overlap flat (some 30000), observed full flat (some 50000),
    observed plain [-100,1000,1000,2000,10000],
    observed plain [10000,1000,1000,2000,-50000],
    observed five [], observed five credit,
    observed (usage 5 2 1) [10000,1000,1000,-10000,10000],
    observed plain [0,1000,1000,2000,0],
    -- Chat fallback, separate Anthropic counts, then three invalid counters.
    observed five flat, observed (usage 5 2 0) flat,
    observed none flat, observed none flat, observed none flat]
  cases.zipIdx.map fun (row, i) => i :: row

open Pricing in
@[coder_level 0] def catalogRates : List (List Nat) :=
  let cases : List (Option (List Int)) :=
    [some [1,-1,1,2], some [1,0,-1,2], none, some [1,0,1,2]]
  cases.zipIdx.map fun (rates, i) => [i, (rates.any approved).toNat]

open Accounting in
@[coder_level 2] def partialUsage : List (List Nat) :=
  let exchange : List Call := [{}, metered ⟨50,none,0,0,4,[10000,1000,12500,25000,50000]⟩]
  let first := exchange.foldl record {}
  let flags := exchange.map fun c => c.counted.toNat
  [row first ++ flags, row (exchange.foldl record first) ++ flags ++ flags]

open Accounting in
def usageQuotes : List (List Nat) :=
  [40000000,1000000].map fun quote =>
    row (record {} {metered ⟨1000,none,0,0,100,[10000,1000,12500,25000,50000]⟩ with quote}) ++ [quote]

open Accounting in
def roundedUsage : List (List Nat) :=
  [row (record {} (metered ⟨3,none,0,0,0,[100,10,125,250,500]⟩))]

open Accounting in
@[coder_level 2] def usageReports : List (List Nat) :=
  let cases : List Call := [{counted := true, charge := some 0},
    {charge := some 420000000}, {input := 8, output := 2, counted := true},
    {input := 8}, {}]
  cases.zipIdx.map fun (c,i) =>
    [i, c.counted.toNat, c.charge.isSome.toNat] ++ views (saved (record {} c))

open Accounting in
def savedUsage : List (List Nat) :=
  let cases := [legacy, reject .known legacy, reject .cost legacy, reject .extra legacy,
    reject .counted legacy, reject .input legacy, reject .output legacy,
    fun f => if f = .input then none else legacy f,
    fun f => if f = .cost then none else legacy f]
  cases.zipIdx.map fun (m,i) => i :: views m

-- A list of possible path endings per prompt, after resolving file identity.
-- Quoted names end at their closing quote. The last pair in the initial
-- group resolves two spellings of the same file to a single image.
open ImageBoundary in
def imageMentions : List (List Nat) :=
  let first : List (List String) :=
    [[], [], [], [], [""], [" here"], ["", ""], [""], [""], [""]]
  let tails := [".bak", ".bak", "?width=200", "/child", ".example", ".", "?!",
    ", please", ":8080", "#fragment", "-other", ")", "\u202fbackup", "\u00a0backup",
    "?width=200", ""]
  (first ++ tails.map (fun t => [t])).zipIdx.map fun (xs, i) =>
    [i, (xs.filter (fun t => endsName Char.isWhitespace t.toList)).length]

open ImageBoundary in
def finder : List (List Nat) :=
  let cases := [("link https://example.invalid", "", "/shot.png"),
    ("backup ", "/shot.png", ".bak"), ("see ", "/", "Screenshot.png"),
    ("look ", "/Screenshot\\", " 界.png"), ("read ", "\"/Screenshot", ".png\""),
    ("check ", "/Screenshot.png", ""), ("review ", "", "/Screenshot.png")]
  cases.zipIdx.map fun ((left,a,b), i) =>
    let resolved := fun s => s == "/shot.png".toList || s == "/Screenshot.png".toList ||
      s == "/Screenshot\\ 界.png".toList || s == "\"/Screenshot.png\"".toList
    let selected := (candidate Char.isWhitespace left.toList [a.toList,b.toList] resolved).toNat
    [i, selected, selected, selected]

@[coder_level 0] def fileCompletion : List (List Nat) :=
  let names := ["tabbed\tname.png","linebreak\nname.png","unicode中文.png",
    "backslash\\name.png","quoted\"name.png","mixed'\"name.png","folder name/a@b.png",
    "mixed'\"name.png"]
  names.map fun name =>
    let chars := name.toList
    let path := if chars.contains '"' && !chars.contains '\'' then ['\''] ++ chars ++ ['\'']
      else if chars.any (fun c => " \n\t\\\"".toList.contains c) then
        ['"'] ++ (chars.flatMap fun c => if c == '"' then ['\\', c] else [c]) ++ ['"']
      else chars
    [1,1] ++ ('@' :: path).map Char.toNat

open Draft in
@[coder_level 2] def busyDrops : List (List Nat) :=
  let files := [Part.file 'f'.toNat, Part.file 's'.toNat]
  let busy := enter true files
  let sent := enter false (restore busy)
  [0,1,2,3,4,5,7,11].map fun width =>
    if width == 1 then [width, busy.queued.length, 0, 0] else
    let images := sent.outbound.filterMap path
    [width, busy.queued.length, (historyText busy.draft).length, images.length] ++
      images ++ [sent.draft.length]

open Draft in
def attachmentLabels : List (List Nat) :=
  let number := fresh (· == 1) 1 1
  let sent := enter false [.clipboard 1, .file number]
  [40,1023,1024,1536,1048575,1048576,1310720,1835008].map fun size =>
    [size, (sent.outbound.filter image).length, (number == 1).toNat] ++ codes (label size)

open Terminal in
@[coder_level 0] def splitReports : List (List Nat) :=
  let wires := [("\x1b[?997;2n",1), ("\x1b[?2031;2$y",4),
    ("\x1b]11;rgb:ffff/ffff/ffff\x1b\\",1), ("\x1b]11;rgb:0/0/0\x07",0)]
  wires.zipIdx.flatMap fun ((raw,v), index) =>
    let wire := codes raw
    (List.range (wire.length + 1)).map fun i =>
      let events := [Event.keys (codes "hi"), .reply v,
        .keys (afterSplit wire (codes "界\r") i)]
      [index,i,0] ++ events.flatMap reports ++ events.flatMap keys

open Terminal in
@[coder_level 0] def pastedReports : List (List Nat) :=
  let literal := "hello\x1b[?997;2n\x1b]11;rgb:f/f/f\x07\nworld"
  let wire := "\x1b[?2031;2$y\x1b]11;rgb:ffff/ffff/ffff\x1b\\\x1b[200~" ++
    literal ++ "\x1b[201~\x1b[?997;1n!"
  let events := [Event.reply 4, .reply 1, .paste (codes literal), .reply 0, .keys (codes "!")]
  let captures := events.flatMap pasted
  (List.range wire.length).map fun i =>
    [i+1,0] ++ events.flatMap reports ++ captures.map List.length ++
      [(captures == [codes literal]).toNat] ++ events.flatMap keys

open Terminal in
@[coder_level 0] def terminalKeys : List (List Nat) :=
  -- Key codes, modifiers, then the zero-based column and row of a mouse press.
  let events := [Event.reply 1, .keys [27,0,'界'.toNat,0,'p'.toNat,4,13,1],
    .keys [1003,2-1,3-1], .keys [127,0,1001,0,1002,4]]
  [0 :: (events.flatMap reports ++ events.flatMap keys)]

open Terminal in
def firstMessage : List (List Nat) :=
  let hey := codes "hey"
  let rgb := codes "\x1b]11;rgb:0/0/0"
  let scheme := codes "\x1b[?997;2"
  let resume := fun (wire before : List Nat) (extra : Nat) (endKey : Bool) =>
    let f : Fragment := ⟨wire.length + extra, some wire.length, endKey, true, true⟩
    (wire ++ before ++ hey).drop ((cut f).getD 0)
  let prompts := [hey,afterSplit (codes "\x1b]11;rgb:ffff/ffff/ffff\x07") hey 3,
    afterSplit (codes "\x1b]11;rgb:f/f/f\x1b\\") hey 4, resume rgb [] 0 false,
    resume (codes "\x1b[?2031;2$") [] 0 true, resume scheme [] 0 true,
    resume rgb (codes "note ") 0 true, resume rgb [] 0 true,
    resume rgb (codes "abc") 3 false, resume scheme (codes "123") 3 true,
    resume (codes "\x1b]11;rgb:0000/0000/0000") [] 0 false]
  -- Count the first user message and any Ctrl+G that would open an editor.
  prompts.zipIdx.map fun (p,i) => [i,1,p.count 7] ++ p

-- On a light terminal, measure dark theme, light theme and background query.
open Terminal in
def terminalThemes : List (List Nat) :=
  [none, some Theme.dark, some Theme.light, some Theme.auto].map fun saved =>
    let (light, query) := startupTheme saved true
    [(!light).toNat, light.toNat, query.toNat]

open Terminal in
def terminalModes : List (List Nat) :=
  [0,1,2,3,4,9].map fun n =>
    let initial := ([n,2].foldl learn none).getD 0
    [n,1,(owns initial).toNat,(subscribed initial).toNat,(owns initial).toNat]


open Agent Reply in
@[coder_level 0] def agentCases : List (Bool × Nat × List Reply) :=
  [(false, 1, [answer]),
   (true, 3, [empty, empty, answer]),
   (false, 4, [empty, empty, empty]),
   (true, 1, [cutoff]),
   (true, 2, [cutoff, answer]),
   (false, 2, [bash, answer]),
   (true, 2, [bash, answer]),
   (true, 2, [incomplete, answer]),
   (true, 3, [bash, incomplete, bash]),
   (true, 6, [empty, empty, bash, empty, empty, answer])]

@[coder_level 2] def agent : List (List Nat) := agentCases.map fun (allow, limit, rs) =>
  let exchanges := rs.map fun r => Design.Exchange.mk false (some r)
  let t := (exchanges.foldl (Design.step limit allow) (Design.start false)).turn
  [allow.toNat, limit] ++ rs.map (·.ctorIdx) ++ [t.status.ctorIdx, t.calls, t.tools, t.runs]

open Journal in
@[coder_level 2] def recovery : List (List Nat) :=
  let events : List Event := [.reserve, .launch, .resume false]
  let slot := events.foldl step {permission := true}
  let prior : Ledger := ⟨1, record {} false, 1⟩
  let pending := checkpoint prior [true]
  let fork := recover prior pending
  let parent := recover prior pending
  let next := {parent with replies := parent.replies + 1, generation := parent.generation + 1}
  let attempts := [
    recover prior ⟨prior.generation, none, none⟩, fork, parent,
    recover next ⟨pending.generation, some 91, some 70⟩]
  (List.range 3).flatMap fun api =>
    attempts.zipIdx.map fun (s, i) =>
      [api, i, slot.permission.toNat, (slot.slot == .interrupted).toNat, slot.executions,
       s.totals.tools, s.totals.bash, s.replies + 1]

open Playback in
@[coder_level 2] def playback : List (List Nat) :=
  let matrix := [none, some 0].flatMap fun start =>
    [none, some 0, some 1].flatMap fun stop =>
      [none, some 0, some 1].map fun name =>
        [Event.start ⟨0, start, 0⟩, .output ⟨stop, name, 1⟩, .output ⟨start, some 0, 2⟩]
  let cuts := boundaries.map fun k =>
    [Event.start ⟨0, some 0, 0⟩, .mark k, .output ⟨some 0, some 0, 1⟩]
  (matrix ++ cuts).zipIdx.map fun (es, i) =>
    let results := (es.foldl step {}).paired.map Prod.snd
    [i, results.length] ++ (List.replicate 3 [results.count 1, results.count 2]).flatten

open Playback in
@[coder_level 2] def terminalPlayback : List (List Nat) :=
  [some 0, none].zipIdx.map fun (id, i) =>
    let events := [Event.start ⟨1, id, 0⟩, .mark "interrupt", .mark "user",
      .start ⟨2, id, 0⟩, .output ⟨id, some 0, 2⟩]
    let pairs := (events.foldl step {}).paired
    [i, (!(pairs.map Prod.fst).contains 1).toNat, (pairs.contains (2, 2)).toNat, pairs.length]

open Playback in
def legacyPlayback : List (List Nat) :=
  let cases := [(1, []), (1, [1]), (2, [1,2]), (2, [2,1]), (2, [1]), (2, [1,1]), (1, [1,2,1])]
  cases.zipIdx.map fun ((copies, candidates), i) =>
    let chosen := restore copies candidates
    let hits := fun n => if chosen == some n then copies else 0
    i :: (List.replicate 3 [copies, copies, hits 1, hits 1, hits 2, hits 2]).flatten

open Journal in
@[coder_level 2] def handoff : List (List Nat) :=
  let prior : Ledger := ⟨1, record {} false, 1⟩
  let saved := recover prior (checkpoint prior [true])
  let completed := [Event.reserve, .launch, .record, .resume true].foldl step {permission := true}
  let stopped := [Event.reserve, .launch, .resume true].foldl step {permission := true}
  let editor := [0, (completed.slot == .saved).toNat, (stopped.slot == .saved).toNat]
  let after := fun n =>
    [(stopped.slot == .interrupted).toNat, saved.replies + n, saved.totals.tools, saved.totals.bash]
  (List.range 3).flatMap fun api =>
    [false, true].map fun first =>
      [api, first.toNat] ++ (if first then editor else []) ++ after 1 ++
      (if first then [] else editor) ++ after 2 ++ [completed.executions, stopped.executions]

open Playback in
@[coder_level 2] def journalFiles : List (List Nat) :=
  let events := [Event.start ⟨1, none, 0⟩, .output ⟨none, none, 1⟩,
    .start ⟨2, none, 0⟩, .output ⟨none, none, 2⟩, .start ⟨3, none, 0⟩, .mark "interrupt"]
  let results := (events.foldl step {}).paired.map Prod.snd
  -- The first path resolves to a regular session file and the second is a link.
  let visible := results.filter (· == 1)
  [[visible.length, results.length - visible.length, visible.count 2, results.count 3]]

@[coder_level 3] def tls : List (List Nat) :=
  let s := Design.step 1 true (Design.start true) ⟨true, none⟩
  -- TLS record type 22 and handshake type 1, followed by a responsive /status.
  [List.replicate s.connection.attempts [22, 1] |>.flatten,
   [(s.connection.phase == .ready).toNat, s.turn.calls]]

@[coder_level 2] def fallback : List (List Nat) :=
  let first := Transport.step (Transport.start none true) .submit
  let retry := Transport.step first .reject
  let second := Transport.step (Transport.step retry .answer) .submit
  -- GET on upgrade, POST otherwise.
  [[first, retry, second].map fun s => if s.phase == .socket then 0 else 1]

def effort : List (List Nat) := (List.range (2 ^ Effort.ranks.length)).map Effort.casesFor

def effortSources := Effort.sourceCases

-- The listing, not the fitting rank, supplies the labels. Select the last menu entry.
def effortPicker : List (List Nat) := [7,6,5].map fun count =>
  let reported := List.range' 1 count
  let menu := (Effort.resolve 1 {provider := some reported}).2
  menu ++ [menu.getLast?.getD 0]

end Coder

open Coder.Startup in
@[coder_level 2] def Coder.startup : List (List Nat) :=
  [false, true].flatMap fun busy =>
  [false, true].flatMap fun valid =>
  [false, true].map fun json =>
    let result := openTask busy valid
    let disk := commit ⟨false, false⟩ true result
    [busy.toNat, valid.toNat, json.toNat, result.ctorIdx,
     disk.diagnostic.toNat, (!disk.data).toNat]

open Coder.Startup in
@[coder_level 2] def Coder.ownership : List (List Nat) :=
  (List.range 4).flatMap fun i =>
  (List.range 4).map fun k =>
    let n := i + 1
    let probes := (List.range (n+1)).map fun j =>
      (available ((List.replicate j Action.release).foldl step (beginLease n k))).toNat
    let next := (List.replicate k Action.closeCopy).foldl step (beginLease 1 k)
    [n,k] ++ probes ++ [(available next).toNat, (available (step next .release)).toNat]

open Coder.Startup in
def Coder.pickerActions : List (List Nat) :=
  [true, false].flatMap fun busy =>
  [false, true].map fun confirmed =>
    let moved := moveToTrash busy confirmed
    [busy.toNat, confirmed.toNat, (!moved).toNat, moved.toNat, (!moved).toNat]

open Coder.Discovery in
def Coder.pickerScope : List (List Nat) :=
  [0, 1].flatMap fun switched =>
  [0, 1].flatMap fun relogin =>
  [0, 1, 2].map fun outcome =>
    let listed := if outcome = 0 then none else if outcome = 1 then some [] else some [1]
    let active := (switched, relogin)
    [switched, relogin, outcome, (suggestions (0, 0) (0, 0) none).length,
     (suggestions (0, 0) active listed).length]

open Coder.Discovery in
def Coder.discovery : List (List Nat) :=
  [false, true].flatMap fun gateway =>
  [Protocol.messages, .chat, .responses].flatMap fun p =>
  [Credential.absent, .named, .disabled].map fun key =>
    let (endpoint, header) := listRoute gateway p key
    [gateway.toNat, p.ctorIdx, key.ctorIdx, (endpoint == .shared).toNat,
     (header == .bearer).toNat, (header == .apiKey).toNat, (endpoint == .anthropic).toNat]

open Coder.Binding in
def Coder.bindings : List (List Nat) :=
  [History.ordinary, .unrelated, .owned].flatMap fun h =>
  [Marker.missing, .invalid, .unrelated, .removed, .active].map fun m =>
    [h.ctorIdx, m.ctorIdx, (resolve h m).ctorIdx]

open Coder.Launch in
def Coder.launch : List (List Nat) :=
  [some Mode.terminal, some .printContinue, some .printResume, none].flatMap fun mode =>
  [false, true].flatMap fun chat =>
  [false, true].map fun task =>
    let xs := [Session.mk 3 false true true, ⟨2, true, task, false⟩, ⟨1, true, chat, true⟩]
    let selected := match mode with
      | some m => latest m xs
      | none => (picker xs).head?
    [((mode.map Mode.ctorIdx).getD 3), chat.toNat, task.toNat, (selected.map Session.id).getD 0]

open Coder.Preferences in
@[coder_level 2] def Coder.preferences : List (List Nat) :=
  [false, true].flatMap fun interactive =>
  [false, true].flatMap fun model =>
  [false, true].map fun effort =>
    let flags : Flags := ⟨if model then some 1 else none, if effort then some 1 else none⟩
    let initial : State := {saved := ⟨0, 0⟩}
    let first := step (step initial (.resume flags)) .submit
    let last := if interactive then step first .submit else first
    let next := active (step last (.resume {}))
    [interactive.toNat, model.toNat, effort.toNat, (active last).model, (active last).effort,
     last.saved.model, last.saved.effort, next.model, next.effort]

open Coder.Preferences in
@[coder_level 2] def Coder.choices : List (List Nat) :=
  let initial : State := {saved := ⟨0, 0⟩}
  let cases : List (Flags × Event) :=
    [(⟨some 1, none⟩, .chooseEffort 1), (⟨none, some 1⟩, .chooseModel 1)]
  cases.map fun (flags, pick) =>
    let final := [Event.resume flags, pick, .submit].foldl step initial
    [(active final).model, (active final).effort, final.saved.model, final.saved.effort]

open Coder.Preferences in
@[coder_level 2] def Coder.refresh : List (List Nat) :=
  let initial : State := {saved := ⟨0, 0⟩}
  let events := [Event.resume ⟨some 1, some 1⟩, .refresh initial.saved, .submit]
  let final := events.foldl step initial
  [[(active final).model, (active final).effort], [final.saved.model, final.saved.effort]]

open Coder.Preferences Coder.Switch in
@[coder_level 3] def Coder.branch : List (List Nat) :=
  [false, true].flatMap fun fresh =>
  [false, true].flatMap fun populated =>
  [false, true].map fun overridden =>
    let flags : Flags := if overridden then ⟨some 1, some 1⟩ else {}
    let initial : State := {saved := ⟨0, 0⟩, flags, messages := populated.toNat}
    let dest := move initial ⟨0, 0⟩ flags (if fresh then .fresh else .fork)
    let current := dest.current
    [fresh.toNat, populated.toNat, overridden.toNat, dest.created.toNat, current.messages,
     (active current).model, (active current).effort, current.saved.model, current.saved.effort]

open Coder.Switch Coder.Agent in
@[coder_level 3] def Coder.budgets : List (List Nat) :=
  [(2, some 1), (1, some 2), (1, none)].flatMap fun (prior, target) =>
  [none, some 1, some 2].map fun cli =>
    let budget := select ⟨cli, some prior⟩ target
    let turn := run (limit budget) false [.cutoff, .answer]
    [prior, target.getD 0, cli.getD 0, turn.calls, (turn.status == .exhausted).toNat]

open Coder.Draft in
@[coder_level 2] def Coder.drafts : List (List Nat) :=
  [false, true].flatMap fun shell =>
  [false, true].flatMap fun file =>
  [false, true].flatMap fun clip =>
  [false, true].flatMap fun busy =>
  [false, true].map fun recover =>
    let xs := [Part.text 0] ++ (if file then [.file 1] else []) ++
              (if clip then [.clipboard 2] else []) ++ [.text 3]
    let first := enter busy xs
    let prepared := (if shell then [Part.output 4] else []) ++ restore first
    let sent := enter false prepared
    let final := if recover then enter false (restore sent) else sent
    let history := historyText final.outbound
    let wire := final.outbound.map (expand id)
    [file.toNat, clip.toNat, busy.toNat, recover.toNat, (!first.queued.isEmpty).toNat,
     (!first.draft.isEmpty).toNat, (final.outbound.filter image).length,
     (final.outbound.contains (.clipboard 2)).toNat, (history.contains (.file 1)).toNat,
     (history.contains (.clipboard 2)).toNat, shell.toNat,
     (wire.count (.text 4)), (history.contains (.output 4)).toNat]

open Coder.Draft in
def Coder.navigation : List (List Nat) :=
  let rows := [[Part.text 1], [Part.text 2]]
  [false, true].flatMap fun hasClip =>
  (List.range 16).map fun bits =>
    let initial : HistoryView :=
      {visible := [.text 0] ++ if hasClip then [.clipboard 1] else []}
    let (_, result) := (List.range 4).foldl (fun (atRow, view) i =>
      let next := if bits.testBit i then min rows.length (atRow + 1) else atRow - 1
      let row := if next == 0 then none else rows[next - 1]?
      (next, browse view row)) (0, initial)
    [hasClip.toNat, bits, (result.visible.contains (.text 1)).toNat,
     (result.visible.contains (.text 2)).toNat, (result.visible.contains (.clipboard 1)).toNat]

open Coder.Manual in
def Coder.shellSelection : List (List Nat) :=
  [false, true].flatMap fun bash =>
  [false, true].flatMap fun sh =>
  [false, true].map fun filtered =>
    let shell := select bash sh
    [bash.toNat, sh.toNat, filtered.toNat, (bash || sh).toNat,
     (shell == some Interpreter.bash).toNat, (shell == some Interpreter.sh).toNat,
     (login shell filtered).toNat, (shell.isSome && !filtered).toNat, shell.isSome.toNat]

open Coder.Manual in
def Coder.manual : List (List Nat) :=
  -- Answer (0), tool (1), committed (2), resubmit (3), delete (4) or mixed batch (5).
  [(false, false, false, 0), (false, true, false, 0),
   (true, true, false, 1), (true, false, false, 1),
   (true, false, true, 1), (true, false, false, 2),
   (true, false, false, 0), (true, false, false, 3),
   (true, false, false, 4), (true, false, false, 5)].map fun (grant, hidden, stop, boundary) =>
    let env : Field → Bool := fun
      | .granted => grant
      | .available => true
      | .privateMode => hidden
      | .killed | .cancelled => stop
    let result := deliver ⟨env, !stop, boundary != 2⟩
    let sent := result.isSome && boundary != 4
    let followUp := boundary == 5 || (boundary != 1 && (!sent || result != some Destination.queue))
    [grant.toNat, hidden.toNat, stop.toNat, boundary, (allows env runGuard).toNat,
     sent.toNat, sent.toNat, 0, followUp.toNat, (boundary == 1).toNat]

open Coder.Steering in
@[coder_level 2] def Coder.steering : List (List Nat) :=
  -- Ordinary answer, tool, disconnect, two continuations, Escape or refusal.
  let cases : List (Nat × Nat) := (List.range 8).map (fun i => (i, 0)) ++
    [(7, 1), (5, 2), (7, 3), (7, 4), (5, 5)]
  cases.map fun (mask, ending) =>
    let acks := (List.range 3).flatMap fun i =>
      (if ending == 3 && i == 2 then [Event.next] else []) ++ [Event.ack (mask.testBit i)]
    let s := run ([Event.send, Event.send, Event.send] ++ acks ++ (if ending == 1 then [] else [Event.next]))
    let success := ending != 2 && ending != 4
    let batches := if success then s.prior else []
    let queued := returned s success
    let calls := 1 + batches.length + (success && !queued.isEmpty).toNat
    let delivered := batches.zipIdx.flatMap fun (ids, k) => ids.flatMap fun i => [i, k + 1]
    -- Refusal ends a completed exchange, restoring only the unconsumed messages.
    let automatic := success && ending != 5
    let replies := [(success && ending != 1).toNat, (batches.length == 2).toNat,
                    (automatic && !batches.isEmpty).toNat, 0]
    let checkpoints := 1 + (ending != 1 && !queued.isEmpty).toNat
    [mask, ending, calls] ++ replies ++ delivered ++
      (queued.flatMap fun i => [i, if automatic then 0 else 2]) ++ [checkpoints]

open Coder.Agent Coder.Followup in
@[coder_level 3] def Coder.followups : List (List Nat) :=
  [1, 2, 3].flatMap fun limit =>
    [Reply.answer, .cutoff, .bash, .answer].zipIdx.map fun (first, kind) =>
      let cap := if kind == 3 then some 1 else none
      let cents := if limit == 3 then none else some limit
      let prior := admit (run limit true [first]) cap cents
      let plan := dispatch prior.status [0, 1]
      let final := resume limit true prior [0, 1] [.cutoff, .answer]
      let calls := final.calls + (if plan.fresh then prior.calls else 0)
      [limit, kind, calls, 1 + plan.fresh.toNat, (!plan.restored.isEmpty).toNat,
        (final.status == .done).toNat] ++ List.replicate (calls - prior.calls) plan.prompts.length

open Coder.Transcript in
def Coder.transcript : List (List Nat) :=
  (List.range 16).flatMap fun mask =>
    let rows : List Row := [(1, mask.testBit 0), (5, false), (2, mask.testBit 1),
                            (3, mask.testBit 2), (6, false), (4, mask.testBit 3)]
    [false, true].map fun success =>
      let marked := if success then [] else pending 0 rows
      [mask, success.toNat] ++ scan 0 marked (rows.map Prod.fst)

open Coder.Steering in
def Coder.withdrawal : List (List Nat) :=
  (List.range 16).map fun mask =>
    let rows := (List.range 4).map fun i => (i + 1, mask.testBit i)
    let (out, pending) := pop rows.reverse
    let draft := out.toList.map Prod.fst
    [mask, draft.headD 0] ++ pending.reverse.map Prod.fst ++ draft

def Coder.toolOutcomes := ToolResult.observed

@[coder_level 2] def Coder.toolPages := Pagination.observed

def Coder.earlyReply := Framing.observed

def Coder.framing : List (List Nat) :=
  let ping := "{\"op\":\"ping\"}\n".toList
  let cases : List (Nat × Nat) := [(0, 0), (0, 120), (6, 120), (ping.length - 1, 120)]
  cases.map fun (cut, delay) =>
    let line := Framing.read 5000 [(0, ping.take cut), (delay, ping.drop cut)]
    [cut, delay, (line == some ping).toNat]

-- ACP, run-session and print. A zero charge here denotes absent usage.
-- The override case sets a lower config cap and raises it via the CLI.
def Coder.spending : List (List Nat) :=
  [0, 1, 2].flatMap fun client =>
    let cases : List (Nat × Nat) := [(1, 2), (1, 3), (1, 0), (1, 1), (0, 0), (2, 2), (3, 1)]
    cases.map fun (setting, charge) =>
      let cap := if setting = 0 then none else some 2
      let spent := if charge = 0 then none else some charge
      let s := Spending.submit cap ⟨spent, []⟩ ⟨1, none⟩
      let saved := s.prompts.length
      let sent := (Spending.policy cap spent == .allow).toNat
      [client, setting, charge, sent, sent, 1 + sent, saved, saved,
        if client = 1 then 0 else saved, if client = 0 then saved else 0]

-- Five malformed limits, then invalid cost, invalid protection amount,
-- invalid known flag, intact cost without a turn counter and lost metadata.
def Coder.spendingData : List (List Nat) :=
  let invalid := (List.range 5).map fun i => [i, 0, 0, 1]
  let totals : List (Option Nat) := [none, none, none, some 2, none]
  invalid ++ totals.zipIdx.map fun (spent, i) =>
    let decision := Spending.policy (some 2) spent
    let sent := (decision == .allow).toNat
    let s := Spending.submit (some 2) ⟨spent, []⟩ ⟨1, none⟩
    [i + 5, sent, sent, (decision == .unknown).toNat, s.prompts.length]

namespace Coder
open Compaction

-- Responses, Chat Completions and Messages start with the same saved meter.
-- A rejected summary, a missing quote and a malformed payload are distinct
-- wire cases. Both an HTTP failure and a silent stream can end without a reply.
@[coder_level 0] def summaryCases : List (List Part) :=
  let rejected := Part.reply (some 2) false
  let missing := Part.reply none false
  let full := Part.reply (some 2) true
  let half := Part.reply (some 1) true
  [[rejected], [missing], [rejected], [full], [.reply (some 1) false],
   [full, half], [half, half], [.reply (some 2) false 1], [.failed], [.interrupted],
   [half], [half, missing]]

-- Probe the last allowed input and the next token for each active policy.
def priceCompaction : List (List Nat) :=
  let limits := [
    priceLimit 1000000 16384 (some 100000) none,
    priceLimit 1048576 16384 (some 200000) none,
    priceLimit 500000 16384 (some 200000) none,
    priceLimit 1000000 16384 (some 512000) none,
    priceLimit 1050000 16384 (some 272000) none,
    priceLimit 1050000 16384 (some 272000) none,
    priceLimit 272000 16384 none none,
    priceLimit 1000000 16384 none none,
    priceLimit 1050000 16384 none none,
    priceLimit 1050000 16384 (some 272000) (some 450000),
    priceLimit 1050000 8000 (some 272000) none]
  limits.zipIdx.flatMap fun (limit, i) =>
    [limit, limit + 1].map fun n => [i, n, (decide (n > limit)).toNat]

-- Compare actual terminal cells after resolving global and per-model settings.
@[coder_level 3] def priceRuler : List (List Nat) :=
  let cases : List (Nat × Bool × Option Nat) := [
    (16384, true, none), (16384, true, some 100000), (16384, true, some 450000),
    (16384, false, none), (0, true, none), (32768, true, none),
    (16384, true, some 500000), (16384, true, some 1050000),
    (16384, true, some 260000), (0, true, some 100000), (1, true, some 1)]
  cases.zipIdx.flatMap fun ((reserve, enabled, threshold), i) =>
    [40, 81, 100, 121].map fun width =>
      let cells := width - 12
      let r := ContextUI.ruler 1050000 cells 272000 reserve enabled threshold
      -- Every track cell, including the divider, carries a horizontal stroke.
      -- The divider's leading edge is measured in half cells.
      [i, cells, r.limit, r.marker, r.red, r.reserveStart, r.reserveEnd, cells, 2 * r.marker]

-- The narrow case uses abbreviated labels. A very early reserve
-- moves usage to the right, preserving both values.
@[coder_level 3] def rulerLabels : List (List Nat) :=
  let cases : List (Nat × Bool × Option Nat) := [
    (16384, true, none), (16384, true, some 450000),
    (16384, false, none), (0, true, none), (16384, true, some 50000)]
  cases.zipIdx.flatMap fun ((reserve, enabled, threshold), i) =>
    let widths := if i = 4 then [40, 81, 100, 121] else [81, 100, 121]
    widths.flatMap fun width =>
      let r := ContextUI.ruler 1050000 (width - 12) 272000 reserve enabled threshold
      let label := if width = 40 then "16k res" else "16k reserve"
      let usage := if width = 40 then [(0, "0 (0%)"), (809, "809 (<1%)")]
                   else [(0, "0 used (0%)"), (809, "809 used (<1%)")]
      usage.map fun (used, text) =>
        let s := ContextUI.slots width (4 + r.reserveStart) (4 + r.reserveEnd) text.length
          (if reserve = 0 then 0 else label.length)
        [i, width, used, 0, s.reserve, s.used]

def sourceTrust := Catalog.trustCases
@[coder_level 3] def resolvedCatalog := Catalog.openai.map Catalog.resolution
@[coder_level 3] def windowRuler := ContextUI.windowCases
def goalRule := ContextUI.goalCases

@[coder_level 3] def compaction : List (List Nat) :=
  (List.range 3).flatMap fun api =>
    summaryCases.zipIdx.map fun (parts, i) =>
      let b := parts.foldl (step (some 2)) {meter := ⟨1, 1, some 71, 0, true⟩}
      let decision := Spending.policy (some 2) b.meter.spent
      let sent := decision == .allow
      let status := match decision with | .allow => 1 | .reached => 2 | .unknown => 3
      let m := if sent then account b.meter (some 1) (.main (some 42)) else b.meter
      let archives := (Compaction.replace b true true [] [1]).length
      [api, i, b.attempts, sent.toNat, b.meter.calls - 1, archives, status, m.turns, m.calls,
       m.context.getD 0, m.known.toNat, m.subtotal]

-- The same settlement model predicts the independent tool-free task runs.
@[coder_level 3] def sigilWireSummaries := compaction

-- These replies carry both token counts or neither. On disk an absent
-- measurement is stored as zero, with usage_complete marking the gap.
@[coder_level 3] def unusable : List (List Nat) :=
  (List.range 3).flatMap fun api =>
    [some 2, none, some 2].zipIdx.map fun (charge, i) =>
      let input := charge.map (fun _ => 18)
      let m := account ⟨0, 0, none, 0, true⟩ charge (.main input)
      let decision := Spending.policy (some 2) m.spent
      let next := Spending.submit (some 2) ⟨m.spent, []⟩ ⟨1, none⟩
      [api, i, m.calls, m.turns, m.context.isSome.toNat, m.context.getD 0,
       m.known.toNat, m.subtotal, (decision == .allow).toNat, next.prompts.length]

-- Message identifiers are the ordered labels captured in the next request.
-- Each scenario begins after one main reply. A rejected HTTP request
-- contributes no new model reply.
@[coder_level 2] private def historyRow (valid unchanged smaller : Bool) (old candidate : List Nat) : List Nat :=
  let b := step none {meter := ⟨1, 1, none, 0, true⟩} (.reply none valid)
  let m := account b.meter none (.main none)
  let archives := Compaction.replace b unchanged smaller [] [1]
  [m.turns, m.calls, archives.length] ++ Compaction.replace b unchanged smaller old candidate

@[coder_level 2] def overflow : List (List Nat) :=
  [historyRow true true true [2, 1] [0, 1]]

@[coder_level 2] def discarded : List (List Nat) :=
  [historyRow true false true [0] [3, 2],   -- concurrent edit
   historyRow false true true [1, 2] [4, 2], -- tool call
   historyRow false true true [1, 2] [5, 2], -- incomplete
   historyRow true true false [1, 2] [6, 2]] -- larger than original

end Coder

namespace Coder
open Pairs

@[coder_level 0] private def label : Journal.Slot → Nat
  | .saved => 1
  | .interrupted => 2
  | _ => 0

-- Each identifier occurs once per user exchange. Read out in call order,
-- regardless of the order in which results arrived.
@[coder_level 2] private def paired (mask : Nat) : List Journal.Slot :=
  let column := fun id =>
    (scan (exchange (mask.testBit id) ++ exchange (mask.testBit (id + 2)))).slots
  ((column 0).zip (column 1)).flatMap fun (a, b) => [a, b]

@[coder_level 2] def pairs : List (List Nat) :=
  (List.range 3).flatMap fun api =>
    (List.range 16).map fun mask =>
      let slots := paired mask
      let missing := slots.count .interrupted
      let note := (missing > 0 : Bool).toNat
      [api, mask] ++ slots.map label ++ [note] ++ (slots.map reopen).map label ++
        [note, note, missing, 0]

@[coder_level 2] def pairEdits : List (List Nat) :=
  (List.range 3).map fun api =>
    let slots := (paired 2).take 2
    [api] ++ slots.map label ++ [(slots.contains .interrupted).toNat]

@[coder_level 2] def legacyRepair : List (List Nat) :=
  let s := scan (exchange false)
  let count := s.slots.count .interrupted
  let m := Compaction.account ⟨1, 1, none, 0, true⟩ (some 1) (.main (some 100))
  [[count, (count > 0 : Bool).toNat, 0, 0, m.calls, 11 + m.context.getD 0]]

@[coder_level 3] def duplicateCalls : List (List Nat) :=
  (List.range 3).map fun api =>
    let m := Compaction.account ⟨0, 0, none, 0, true⟩ (some 2) (.main (some 18))
    let calls := Pairs.dispatch [] [0, 0]
    let sent := Spending.policy (some 2) m.spent == .allow
    [api, m.calls, calls.length, m.subtotal, calls.length, sent.toNat]

-- A completed old batch, a new task, then parallel native calls. The first
-- assistant boundary is eligible. Result rows and continuations are not.
@[coder_level 0] private def nativeBoundary (pending result assistant continuation : Bool) : Boundary
  | .pending => pending
  | .result => result
  | .user => false
  | .assistant => assistant
  | .continuation => continuation

@[coder_level 2] def toolGroups : List (List Nat) :=
  (List.range 3).flatMap fun api =>
    (List.range 5).map fun scenario =>
      let duplicate := scenario == 4
      let prior := scan (exchange true ++ if duplicate then [.result] else [])
      let candidates := [nativeBoundary false false true false,
                         nativeBoundary true false true true,
                         nativeBoundary true true false false,
                         nativeBoundary true true false false]
      let compact := prior.discarded == 0 && (choose candidates).isSome
      let all := paired (3 + 4 * (scenario % 4))
      let tail := all.drop 2
      let retained := if compact then tail else paired 15
      let extra := prior.discarded
      let kept := (!compact).toNat
      [api, scenario, 2 * compact.toNat, compact.toNat, kept, kept, retained.length,
       retained.count .saved + extra, retained.count .interrupted] ++
        if compact then all.map label else []

end Coder

-- Compare the TUI's actual hit tests after redrawing a streamed link.
def Coder.linkClicks : List (List Nat) :=
  [false, true].flatMap fun enabled =>
  [false, true].flatMap fun selecting =>
  [false, true].flatMap fun moved =>
  [false, true].map fun changed =>
    [enabled, selecting, moved, changed,
     Terminal.followLink enabled selecting moved changed].map Bool.toNat
