import Coder.System.ToolOrigin
import Coder.System.Issue

/-! Borrowed terminal, fixed reviewed Full graph, one complete Bash call,
active goal, direct Responses. Model the guards through the last pre-spawn
sample, not spawn success. File reads and non-guard operations succeed.
The ownership epoch is ghost information, not part of the host comparison. -/
namespace Coder.System.TerminalRecheck
open SigilTerminalGuard (Identity admit live)
open ToolOrigin (selected offered checked)

-- Different kinds of identity are not interchangeable. Route labels represent
-- the direct provider/base/key-name/auth fingerprint (not model or bearer).
@[coder_level 1] structure Site where
  binding : Ownership.Binding
  path : Nat
  connection : Nat
  route : Nat
  request : SigilTerminalGuard.Request
  saved : BashGrants.Grants
  picks : List Bool
  frames : List Bool

-- Successful directory stats and saved-record read. `cwd` is the argument
-- to check_launch; `canonical` is the separate current-directory sample.
@[coder_level 1] structure Paths where
  path : Nat
  directory : LockIdentity.Identity
  cwd : Nat
  workspace : LockIdentity.Identity
  canonical : Nat
  savedSid : Nat
  savedCwd : Nat
  savedConnection : Nat
  savedRoute : Nat
  savedAgent : Bool

-- The four coarse labels use the inode component; the guard below additionally
-- compares both devices. No lock-descriptor equality is inferred from either.
@[coder_level 1] def pin (p : Site) : Identity :=
  ⟨p.binding.root.record,p.binding.root.directory.ino,p.binding.workspace.directory.ino,p.connection⟩

@[coder_level 1] def seen (x : Paths) : Identity :=
  ⟨x.savedSid,x.directory.ino,x.workspace.ino,x.savedConnection⟩

@[coder_level 2] def host (p : Site) (a b : Identity) : ToolOrigin.Host :=
  ⟨p.request,pin p,a,b,p.saved,p.picks,p.frames⟩

@[coder_level 2] def initial (p : Site) := host p (pin p) (pin p)

-- Only the WorkspaceGoal slice: interactive, no ACP, task or check directory.
-- The same live menu choice supplies control.allow_bash throughout the turn.
@[coder_level 2] def launch (p : Site) (x : Paths) : Bool :=
  live (selected (initial p)).active (pin p) (seen x) == .workspace &&
    x.path == p.path && x.directory.dev == p.binding.root.directory.dev &&
    x.cwd == p.binding.workspace.cwd && x.canonical == x.cwd &&
    x.workspace.dev == p.binding.workspace.directory.dev && x.savedCwd == x.cwd &&
    x.savedRoute == p.route

@[coder_level 2] def Matches (p : Site) (x : Paths) : Prop :=
  (selected (initial p)).active = true ∧ x.path = p.path ∧
  x.directory = p.binding.root.directory ∧ x.cwd = p.binding.workspace.cwd ∧
  x.workspace = p.binding.workspace.directory ∧ x.canonical = x.cwd ∧
  x.savedSid = p.binding.root.record ∧ x.savedCwd = x.cwd ∧
  x.savedConnection = p.connection ∧ x.savedRoute = p.route

@[coder_level 2] theorem paths_iff (p : Site) (x : Paths) : launch p x = true ↔ Matches p x := by
  have fields (a b : LockIdentity.Identity) : a = b ↔ a.dev = b.dev ∧ a.ino = b.ino := by
    cases a; cases b; simp
  simp only [launch,Matches,Bool.and_eq_true,beq_iff_eq,fields,live]
  split <;> simp [pin,seen] at * <;> grind

-- Inputs to each Local.apply. Action equality is not path equality.
@[coder_level 0] inductive Grant | denied | fixture | goal | workspace | workspaceGoal
  deriving DecidableEq

@[coder_level 1] structure Check where
  action : Grant
  sid : Nat
  connection : Nat
  route : Nat
  agent : Bool
  paths : Paths
  epoch : Nat

-- Active goal and Full policy stay fixed under the borrow before Perform.
-- The in-memory agent bit must equal live allow_bash; the saved bit need not.
@[coder_level 2] def validate (p : Site) (x : Check) : Bool :=
  x.action == .workspaceGoal && x.sid == p.binding.root.record &&
  x.route == p.route && x.connection == p.connection &&
  x.agent == (selected (initial p)).active && launch p x.paths

@[coder_level 2] theorem validated (p : Site) (x : Check) : validate p x = true ↔
    x.action = .workspaceGoal ∧ x.sid = p.binding.root.record ∧ x.route = p.route ∧
    x.connection = p.connection ∧ x.agent = true ∧ Matches p x.paths := by
  simp only [validate,Bool.and_eq_true,beq_iff_eq,paths_iff,Matches]; grind

@[coder_level 2] theorem aligned {p : Site} {x : Check} (ok : validate p x = true) :
    seen x.paths = pin p := by
  obtain ⟨_,_,_,_,_,_,_,d,_,w,_,sid,_,conn,_⟩ := (validated p x).mp ok
  simp [seen,pin,d,w,sid,conn]

-- No tool entry for cancellation at the first per-call poll. A late
-- cancellation is sampled inside shell.execute, after tool_start instead.
@[coder_level 0] inductive Poll | clear | entry | afterHook | final
  deriving DecidableEq

@[coder_level 1] structure Samples where
  reserve : Check
  perform : Check
  before : Paths
  final : Paths
  stop : Poll := .clear

@[coder_level 0] inductive Result where
  | outside | reserveRejected | performRejected | interrupted | goalStopped
  | entryCancelled | firstRefusal | hookCancelled | lastRefusal | lastCancelled | spawnGate
  deriving DecidableEq

-- For a well formed command and a successful hook, these are the checks
-- inside shell.call, not more Local.permissions invocations.
@[coder_level 2] def shell (p : Site) (x : Samples) : Result :=
  if x.stop = .entry then .entryCancelled
  else if !launch p x.before then .firstRefusal
  else if x.stop = .afterHook then .hookCancelled
  else if !launch p x.final then .lastRefusal
  else if x.stop = .final then .lastCancelled
  else .spawnGate

@[coder_level 2] theorem shell_iff (p : Site) (x : Samples) : shell p x = .spawnGate ↔
    x.stop = .clear ∧ Matches p x.before ∧ Matches p x.final := by
  rw [← paths_iff,← paths_iff]
  cases t : x.stop <;> simp [shell,t] <;> grind

@[coder_level 2] structure Turn where
  config : Session.Config
  state : Session.State
  receipt : Session.Receipt
  id : Nat

-- Upstream profile conditions, not extra Rust grant comparisons. This is
-- exactly the singleton name offer; there is no pre-Perform batch effect.
@[coder_level 3] def accepted (p : Site) (t : Turn) : Bool :=
  admit p.request && (pin p).session == t.config.owner && p.request.limit == t.config.limit &&
    t.state.pending && t.state.goal.status == .active && decide (false ∉ p.frames) &&
    SigilGoal.accepts (ToolOrigin.tools (initial p) t.state) [.shell]

@[coder_level 2] def sampled (p : Site) (x : Samples) :=
  host p (seen x.reserve.paths) (seen x.perform.paths)

@[coder_level 3] def ordered (p : Site) (t : Turn) (x : Samples) :=
  GoalBatch.run t.state.goal t.receipt.amount (ToolOrigin.release (sampled p x) == .workspace)
    {} [.shell t.id]

@[coder_level 3] theorem join {p : Site} {t : Turn} {x : Samples} (a : accepted p t)
    (r : validate p x.reserve) (e : validate p x.perform) :
    checked (sampled p x) t.config t.state t.receipt [.shell t.id] = some (ordered p t x) := by
  simp only [accepted,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at a
  obtain ⟨⟨⟨⟨⟨⟨adm,owner⟩,lim⟩,pend⟩,active⟩,decl⟩,names⟩ := a
  simp only [ordered,sampled,aligned r,aligned e]
  change checked (initial p) _ _ _ _ = _
  simp [checked,initial,host,ToolOrigin.name,adm,owner,lim,pend,active,decl] at names ⊢
  exact names

@[coder_level 3] def run (p : Site) (t : Turn) (x : Samples) : Result :=
  if !accepted p t then .outside
  else if !validate p x.reserve then .reserveRejected
  else if !validate p x.perform then .performRejected
  else if t.state.cancelled then .interrupted
  else if t.id ∈ (ordered p t x).launches then shell p x
  else .goalStopped

-- `launches` in this join denotes *entry to shell.call*, never a child.
@[coder_level 3] theorem dispatch_iff {p : Site} {t : Turn} {x : Samples} (a : accepted p t)
    (r : validate p x.reserve) (e : validate p x.perform) :
    t.id ∈ (ordered p t x).launches ↔ (GoalBatch.preview t.state.goal t.receipt.amount {}).status = .active := by
  have hit := join a r e
  obtain ⟨rel,_,all,_⟩ := ToolOrigin.no_upgrade hit
  have yes := rel.trans (all t.id (by simp))
  simp [ordered,GoalBatch.run,GoalBatch.perform,SigilGoal.mayRun,yes]
  split <;> simp_all

@[coder_level 3] theorem gate_iff (p : Site) (t : Turn) (x : Samples) :
    run p t x = .spawnGate ↔ accepted p t ∧ validate p x.reserve ∧ validate p x.perform ∧
      t.state.cancelled = false ∧ (GoalBatch.preview t.state.goal t.receipt.amount {}).status = .active ∧
      x.stop = .clear ∧ Matches p x.before ∧ Matches p x.final := by
  by_cases a : accepted p t = true
  · by_cases r : validate p x.reserve = true
    · by_cases e : validate p x.perform = true
      · have iff := shell_iff p x
        simp [run,a,r,e,dispatch_iff a r e]; grind
      · simp [run,a,r,e]
    · simp [run,a,r]
  · simp [run,a]

-- A successful final guard recovers the actual decoded origin and all four
-- binding checks. No epoch equality is in this invariant.
@[coder_level 3, coder_invariant] def Safe (p : Site) (t : Turn) (x : Samples) : Prop :=
  run p t x = .spawnGate →
    p.request.bash ∧ t.config.owner = p.binding.root.record ∧
    p.picks.getLast?.getD true = true ∧ false ∉ p.frames ∧
    t.state.pending ∧ t.state.cancelled = false ∧ x.stop = .clear ∧
    (GoalBatch.preview t.state.goal t.receipt.amount {}).status = .active ∧
    (∀ y ∈ [x.reserve,x.perform], y.action = .workspaceGoal ∧ y.sid = p.binding.root.record ∧
      y.route = p.route ∧ y.connection = p.connection ∧ y.agent = true) ∧
    ∀ m ∈ [x.reserve.paths,x.perform.paths,x.before,x.final], Matches p m

@[coder_level 3] theorem safe (p : Site) (t : Turn) (x : Samples) : Safe p t x := by
  intro reached
  obtain ⟨a,r,e,clear,preview,poll,b,f⟩ := (gate_iff p t x).mp reached
  have origin := ToolOrigin.origin (join a r e) t.id ((dispatch_iff a r e).mpr preview)
  obtain ⟨_,bash,owner,_,pending,_,_,on,decl,_⟩ := origin
  obtain ⟨ar,sr,rr,cr,mr,pr⟩ := (validated _ _).mp r
  obtain ⟨ae,se,re,ce,me,pe⟩ := (validated _ _).mp e
  refine ⟨bash,owner.symm,on,decl,pending,clear,poll,preview,?_,?_⟩
  · intro y mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact ⟨ar,sr,rr,cr,mr⟩
    · exact ⟨ae,se,re,ce,me⟩
  · intro m mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl|rfl <;> assumption

-- A pending tail is not an observed launch. `returned` means the agent
-- consumed a skipped outcome, not that the subsequent checkpoint succeeded.
@[coder_level 0] inductive Tail | outside | absent | retained | placeholder | returned | atGate
  deriving DecidableEq

@[coder_level 1] structure Effects where
  tail : Tail
  started : Bool := false
  enteredShell : Bool := false
  hookStage : Bool := false
  header : Bool := false
  deriving DecidableEq

@[coder_level 1] def effects : Result → Effects
  | .outside => {tail := .outside}
  | .reserveRejected => {tail := .absent}
  | .performRejected => {tail := .retained}
  | .interrupted => {tail := .placeholder}
  | .goalStopped => {tail := .returned,started := true}
  | .entryCancelled | .firstRefusal => ⟨.returned,true,true,false,false⟩
  | .hookCancelled => ⟨.returned,true,true,true,false⟩
  | .lastRefusal | .lastCancelled => ⟨.returned,true,true,true,true⟩
  | .spawnGate => ⟨.atGate,true,true,true,true⟩

-- Local counters at this cut, not a durable posting or the eventual exit.
@[coder_level 2] def counts (before : Journal.Totals) (v : Result) :=
  if (effects v).tail = .returned then Journal.record before false else before

@[coder_level 2] theorem tally (prior : Journal.Totals) (v : Result) :
    (counts prior v).tools = prior.tools + (decide ((effects v).tail = .returned)).toNat ∧
    (counts prior v).bash = prior.bash ∧ ((effects v).header → (effects v).hookStage) ∧
    ((effects v).enteredShell → (effects v).started) := by
  cases v <;> exact ⟨rfl,rfl,by decide,by decide⟩

@[coder_level 3] theorem rejected {p : Site} {t : Turn} {x : Samples} (a : accepted p t) :
    ((effects (run p t x)).tail = .absent ↔ validate p x.reserve = false) ∧
    ((effects (run p t x)).tail = .retained ↔ validate p x.reserve ∧ validate p x.perform = false) ∧
    ((effects (run p t x)).tail = .placeholder ↔
      validate p x.reserve ∧ validate p x.perform ∧ t.state.cancelled) := by
  simp only [run,a,Bool.not_true,Bool.false_eq_true,↓reduceIte]
  unfold shell
  repeat' split
  all_goals simp [effects] <;> grind

@[coder_level 3] theorem moved {p : Site} {t : Turn} {x : Samples} (a : accepted p t) :
    (x.reserve.paths.directory ≠ p.binding.root.directory → run p t x = .reserveRejected) ∧
    (validate p x.reserve → x.perform.paths.directory ≠ p.binding.root.directory →
      run p t x = .performRejected) := by
  have miss (y : Check) (h : y.paths.directory ≠ p.binding.root.directory) : validate p y = false := by
    apply Bool.eq_false_iff.mpr
    intro ok
    exact h ((validated p y).mp ok).2.2.2.2.2.2.2.1
  exact ⟨fun h => by simp [run,a,miss _ h],fun r h => by simp [run,a,r,miss _ h]⟩

-- The policy monitor describes the held binding, not fresh OS evidence.
-- It is compared only at validated samples, never consulted by `run`.
@[coder_level 2] def monitor (p : Site) (x : Check) : Ownership.Selection :=
  ⟨p.binding,0,x.epoch,some (x.route,(selected (initial p)).active)⟩

@[coder_level 3] theorem projection {p : Site} {x : Check} (ok : validate p x) :
    Ownership.authority (monitor p x) = some ⟨p.binding,x.epoch,p.route,true⟩ := by
  obtain ⟨_,_,route,_,_,on,_⟩ := (validated p x).mp ok
  simp [monitor,Ownership.authority,route,on]

@[coder_level 3] theorem same_iff {p : Site} {a b : Check}
    (r : validate p a) (e : validate p b) :
    Ownership.authority (monitor p b) = Ownership.authority (monitor p a) ↔ b.epoch = a.epoch := by
  rw [projection r]
  constructor
  · intro h; exact (Ownership.authorized h).2.symm
  · intro eq; rw [projection e,eq]

-- Allow the saved metadata bit to change as well. This is NOT a local
-- session switch or a disable of the live menu during a borrowed turn.
@[coder_level 1] def renew (a : Check) (disk : Bool) : Check :=
  {a with epoch := a.epoch+1,paths := {a.paths with savedAgent := disk}}

@[coder_level 3] theorem rotation (p : Site) (t : Turn) (x : Samples) (disk : Bool)
    (r : validate p x.reserve) :
    let a := monitor p x.reserve
    let b := renew x.reserve disk
    monitor p b = Ownership.rotate a a.policy ∧
    Ownership.authority (monitor p b) ≠ Ownership.authority a ∧
    validate p b = true ∧
    run p t {x with perform := b} = run p t {x with perform := x.reserve} := by
  intro a b
  have fresh : validate p b = true := r
  exact ⟨rfl,fun eq => Nat.succ_ne_self _ ((same_iff r fresh).mp eq),fresh,rfl⟩

-- Hold every other check fixed and move the directory at the second
-- sample only. The classified validation failure is exact even if the
-- subsequent cancellation poll would have failed too.
@[coder_level 3] theorem replace_iff {p : Site} {t : Turn} {x : Samples}
    (a : accepted p t) (r : validate p x.reserve) (disk : Bool) (d : LockIdentity.Identity) :
    let b := renew x.reserve disk
    let changed := {x with perform := {b with paths := {b.paths with directory := d}}}
    changed.perform.epoch = x.reserve.epoch + 1 ∧
    ((effects (run p t changed)).tail = .retained ↔ d ≠ p.binding.root.directory) ∧
    (d = p.binding.root.directory → run p t changed = run p t {x with perform := x.reserve}) := by
  intro b changed
  have bound : x.reserve.paths.directory = p.binding.root.directory :=
    ((validated p x.reserve).mp r).2.2.2.2.2.2.2.1
  refine ⟨rfl,?_,?_⟩
  · rw [(rejected (x := changed) a).2.1]
    by_cases eq : d = p.binding.root.directory
    · have good : validate p changed.perform = true := by
        unfold changed; rw [eq,← bound]; exact r
      simp [good,eq]
    · have no : validate p changed.perform = false := by
        apply Bool.eq_false_iff.mpr
        intro ok; exact eq ((validated _ _).mp ok).2.2.2.2.2.2.2.1
      simp [no,eq]; exact r
  · intro eq
    unfold changed; rw [eq,← bound]
    exact (rotation p t x disk r).2.2.2

-- Early cancellation can leave the reserved placeholder yet still permit
-- ordinary posting of the already acquired receipt. This is not recovery
-- after validation failure. A singleton Bash produces no goal status update.
@[coder_level 3] theorem cancel {p : Site} {t : Turn} {x : Samples} (a : accepted p t)
    (r : validate p x.reserve) (e : validate p x.perform) :
    let stop := {t.state with cancelled := true}
    let usage := {t.receipt with update := Goal.Update.progress}
    let done := Session.posted t.config stop usage
    Session.step t.config t.state .cancel = some stop ∧
    run p {t with state := stop} x = .interrupted ∧
    Session.step t.config stop (.post (Session.fresh t.config t.state) usage) = some done ∧
    done.bill.calls = t.state.bill.calls + 1 ∧ Session.ticket t.config done = none := by
  intro stop usage done
  have accepted' : accepted p {t with state := stop} = true := a
  have wait : t.state.pending = true := by
    simp only [accepted,Bool.and_eq_true] at a
    exact a.1.1.1.2
  exact ⟨rfl,by simp [run,accepted',r,e,stop],Session.settle_after_cancel t.config t.state wait usage⟩

-- At this cut `enteredShell` and the corresponding GoalBatch occurrence
-- are both true. Neither implies that the command reached spawn.
@[coder_level 3] theorem refusal {p : Site} {t : Turn} {x : Samples}
    (denied : run p t x = .firstRefusal ∨ run p t x = .lastRefusal) :
    checked (sampled p x) t.config t.state t.receipt [.shell t.id] = some (ordered p t x) ∧
    t.id ∈ (ordered p t x).launches ∧ t.state.cancelled = false ∧
    (effects (run p t x)).enteredShell ∧
    (counts {} (run p t x)).tools = 1 ∧ (counts {} (run p t x)).bash = 0 ∧
    ((effects (run p t x)).header ↔ run p t x = .lastRefusal) := by
  have guards : accepted p t ∧ validate p x.reserve ∧ validate p x.perform ∧
      t.state.cancelled = false ∧ t.id ∈ (ordered p t x).launches := by
    unfold run at denied
    grind
  obtain ⟨a,r,e,c,ran⟩ := guards
  refine ⟨join a r e,ran,c,?_⟩
  rcases denied with h|h <;> rw [h] <;> decide

@[coder_level 3] theorem shell_cut {p : Site} {t : Turn} {x : Samples}
    (a : accepted p t) (r : validate p x.reserve) (e : validate p x.perform)
    (clear : t.state.cancelled = false)
    (go : (GoalBatch.preview t.state.goal t.receipt.amount {}).status = .active) :
    run p t x = shell p x ∧
    (x.stop = .clear →
      (run p t x = .firstRefusal ↔ ¬Matches p x.before) ∧
      (run p t x = .lastRefusal ↔ Matches p x.before ∧ ¬Matches p x.final)) := by
  have hit : run p t x = shell p x := by simp [run,a,r,e,clear,(dispatch_iff a r e).mpr go]
  refine ⟨hit,fun poll => ?_⟩
  rw [hit,← paths_iff,← paths_iff]
  cases u : launch p x.before <;> cases v : launch p x.final <;> simp [shell,poll,u,v]

namespace Controls

@[coder_level 1] def site (saved : BashGrants.Grants) : Site :=
  let owner : Ownership.Binding :=
    ⟨⟨1,2,⟨3,4⟩⟩,⟨5,(Session.fixture 100).owner,⟨6,7⟩⟩,⟨8,9⟩,⟨6,10⟩,11,12⟩
  ⟨owner,13,14,15,{SigilTerminalGuard.valid with limit := (Session.fixture 100).limit},
    saved,[],[true]⟩

@[coder_level 1] def point : Check :=
  ⟨.workspaceGoal,17,14,15,true,⟨13,⟨6,7⟩,2,⟨3,4⟩,2,17,2,14,15,true⟩,16⟩

-- The saved metadata changes but the live agent and command origin do not.
@[coder_level 1] def stable : Samples :=
  let next := renew point false
  ⟨point,next,next.paths,next.paths,.clear⟩

@[coder_level 1] def replaced : Paths := {stable.final with directory := ⟨18,7⟩}

@[coder_level 2] def turn : Turn :=
  let c := Session.fixture 100
  let s := Session.initial c
  ⟨c, Session.dispatched s ⟨63,[Session.fresh c s]⟩,Session.measured .progress,19⟩

@[coder_level 2] theorem pending : Reachable (Session.machine turn.config) turn.state ∧
    turn.state.pending = true ∧ turn.state.cancelled = false := by
  let c := Session.fixture 100
  let s := Session.initial c
  have reach : Reachable (Session.machine c) s := by
    exact .start ⟨rfl,by simp [c,Session.fixture,Session.Admissible,Option.mem_def]⟩
  exact ⟨Reachable.next (e := Session.Event.send (Session.fresh c s)) reach rfl,rfl,rfl⟩

-- Counterexample to inferring equality of logical grants from gate success.
-- Compare against a directory replacement with the very same epoch change.
@[coder_level 4] theorem contrast (saved : BashGrants.Grants) :
    let p := site saved
    let a := monitor p stable.reserve
    let b := monitor p stable.perform
    let movedCheck := {stable.perform with paths := replaced}
    Reachable (Session.machine turn.config) turn.state ∧ accepted p turn ∧
    b = Ownership.rotate a a.policy ∧ Ownership.authority b ≠ Ownership.authority a ∧
    stable.reserve.epoch ≠ stable.perform.epoch ∧ stable.perform.paths.savedAgent = false ∧
    run p turn stable = .spawnGate ∧
    movedCheck.epoch = stable.perform.epoch ∧
    movedCheck.paths.directory.ino = stable.perform.paths.directory.ino ∧
    movedCheck.paths.directory.dev ≠ stable.perform.paths.directory.dev ∧
    run p turn {stable with perform := movedCheck} = .performRejected ∧
    run p turn {stable with reserve := {point with paths := replaced}} = .reserveRejected ∧
    run p turn {stable with before := replaced} = .firstRefusal ∧
    run p turn {stable with final := replaced} = .lastRefusal := by
  intro p a b movedCheck
  have diff := (rotation p turn stable false rfl).2.1
  exact ⟨pending.1,rfl,rfl,diff,by decide,rfl,rfl,rfl,rfl,by decide,rfl,rfl,rfl,rfl⟩

@[coder_level 4] theorem boundaries (saved : BashGrants.Grants) :
    let p := site saved
    let stopped := {turn with state := {turn.state with cancelled := true}}
    let late := {stable with final := replaced}
    let done := Session.posted turn.config stopped.state turn.receipt
    Reachable (Session.machine turn.config) stopped.state ∧
    run p stopped stable = .interrupted ∧
    run p stopped {stable with perform := {stable.perform with paths := replaced}} = .performRejected ∧
    Reachable (Session.machine turn.config) done ∧ done.bill.calls = turn.state.bill.calls + 1 ∧
    Session.ticket turn.config done = none ∧
    run p turn {stable with stop := .entry} = .entryCancelled ∧
    run p turn {late with stop := .afterHook} = .hookCancelled ∧
    run p turn {late with stop := .final} = .lastRefusal ∧
    run p turn {stable with stop := .final} = .lastCancelled ∧
    (effects (run p turn late)) = ⟨.returned,true,true,true,true⟩ ∧
    (counts {} (run p turn late)) = ⟨1,0⟩ ∧
    run p {turn with receipt := {turn.receipt with output := none}} stable = .goalStopped ∧
    run {p with picks := [false]} turn stable = .outside := by
  intro p stopped late done
  obtain ⟨stop,interrupted,post,bill,off⟩ := cancel (p := p) (t := turn) (x := stable) rfl rfl rfl
  have live : Reachable (Session.machine turn.config) stopped.state :=
    Reachable.next (e := Session.Event.cancel) pending.1 stop
  exact ⟨live,interrupted,rfl,Reachable.next (e := Session.Event.post (Session.fresh turn.config turn.state) turn.receipt)
    live post,bill,off,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

@[coder_level 3] theorem binding (saved : BashGrants.Grants) :
    let p := site saved
    let e := stable.perform
    let d := e.paths
    run p turn {stable with perform := {e with action := .workspace}} = .performRejected ∧
    run p turn {stable with perform := {e with agent := false}} = .performRejected ∧
    run p turn {stable with perform := {e with route := 22}} = .performRejected ∧
    run p turn {stable with perform := {e with connection := 23}} = .performRejected ∧
    run p turn {stable with perform := {e with paths := {d with savedConnection := 23}}} = .performRejected ∧
    run p turn {stable with perform := {e with paths := {d with savedRoute := 22}}} = .performRejected ∧
    run p turn {stable with final := {d with workspace := ⟨3,24⟩}} = .lastRefusal ∧
    run p turn {stable with final := {d with canonical := 25}} = .lastRefusal := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Controls
end Coder.System.TerminalRecheck
