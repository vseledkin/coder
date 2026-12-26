/- Local v2 host. Numbers stand for opaque identities, not wire spellings.
   The ledger belongs to one CODER_HOME; launch is only a picker shortcut. -/
namespace Coder.Phone

structure Route where
  workspace : Nat
  session : Nat
  deriving DecidableEq

structure Handle where
  path : Nat
  identity : Nat
  deriving DecidableEq

structure Session where
  request : Nat
  handle : Handle
  route : Route
  jobs : List Nat := []

structure Host where
  launch : Nat
  clock : Nat := 0
  sessions : List Session := []

def reopen (h : Host) (launch elapsed : Nat) : Host :=
  {h with launch, clock := h.clock + elapsed}

theorem noExpiry (h : Host) (launch elapsed : Nat) :
    (reopen h launch elapsed).sessions = h.sessions := rfl

def prior (h : Host) (request : Nat) := h.sessions.find? (·.request == request)

-- Reconciliation precedes fresh allocation. A path alone cannot authorize a
-- new session after the directory at that path has been replaced.
def create (h : Host) (request : Nat) (handle : Handle) (current : Nat) :
    Host × Option Session :=
  match prior h request with
  | some s => (h, if s.handle = handle then some s else none)
  | none =>
    if handle.identity = current then
      let s : Session := {request, handle, route := ⟨handle.path, h.sessions.length + 1⟩}
      ({h with sessions := s :: h.sessions}, some s)
    else (h, none)

theorem freshSession (h : Host) (request : Nat) (handle : Handle)
    (fresh : prior h request = none) :
    (create h request handle handle.identity).1.sessions.length = h.sessions.length + 1 := by
  simp [create, fresh]

theorem idempotent (h : Host) (request : Nat) (handle : Handle) (current : Nat) :
    create (create h request handle current).1 request handle current =
      create h request handle current := by
  cases hp : prior h request with
  | some s => simp [create, hp]
  | none =>
    by_cases valid : handle.identity = current
    · simp only [create, hp, ite_eq_left valid]
      simp [prior]
    · simp [create, hp, valid]

theorem conflict (h : Host) (request : Nat) (s : Session) (handle : Handle) (current : Nat)
    (saved : prior h request = some s) (changed : s.handle ≠ handle) :
    create h request handle current = (h, none) := by
  simp [create, saved, changed]

theorem stale (h : Host) (request : Nat) (handle : Handle) (current : Nat)
    (fresh : prior h request = none) (changed : handle.identity ≠ current) :
    create h request handle current = (h, none) := by
  simp [create, fresh, changed]

def attach (route : Route) : List Session → Option Session
  | [] => none
  | s :: rest => if s.route = route then some s else attach route rest

theorem isolated (route : Route) (xs : List Session) (s : Session)
    (found : attach route xs = some s) : s.route = route := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    by_cases same : x.route = route
    · simp [attach, same] at found
      subst x
      exact same
    · exact ih (by simpa [attach, same] using found)

-- Cancellation is addressed by the full route AND the original job ID.
abbrev Running := Route → Nat → Bool

def cancel (running : Running) (target : Route) (job : Nat) : Running :=
  fun route id => if route = target ∧ id = job then false else running route id

theorem noCrossCancellation (running : Running) (target other : Route) (job id : Nat)
    (different : other ≠ target ∨ id ≠ job) :
    cancel running target job other id = running other id := by
  rcases different with h | h <;> simp [cancel, h]

theorem cancelsTarget (running : Running) (target : Route) (job : Nat) :
    cancel running target job target job = false := by simp [cancel]

private structure Entry where
  parent : Nat
  path : Nat
  folder : Bool

private def listing (parent : Nat) (entries : List Entry) : List Nat :=
  (entries.filter fun e => e.parent == parent && e.folder).map Entry.path

-- Tags 0..4: hello, picker, creation, attach, host inventory. Inventory
-- records multiplicities per original route, not implementation ordering.
private def created (request path : Nat) (result : Option Session) : List Nat :=
  [2, request, path] ++ match result with
    | none => [0]
    | some s => [1, s.handle.path, s.route.workspace, s.route.session]

private def attached (h : Host) (route : Route) : List Nat :=
  [3, route.workspace, route.session] ++ match attach route h.sessions with
    | none => [0]
    | some s => [1, s.jobs.length]

private def inventory (h : Host) (routes : List Route) : List Nat :=
  [4, h.sessions.length] ++ routes.map fun r =>
    (h.sessions.filter fun s => decide (s.route = r)).length

-- One durable slot per opaque turn ID, across all routes. Model only the
-- lifecycle up to a held provider response (no output tokens yet).
inductive Phase where
  | accepted | progress | stopped | interrupted
  deriving DecidableEq

structure Job where
  id : Nat
  route : Route
  text : Nat
  phase : Phase := .accepted
  seq : Nat := 1

def submit (jobs : List Job) (id : Nat) (route : Route) (text : Nat) :
    List Job × Option Job :=
  match jobs.find? (·.id == id) with
  | some j => (jobs, if j.route = route ∧ j.text = text then some j else none)
  | none =>
    let j : Job := {id, route, text}
    (jobs ++ [j], some j)

theorem durableAcceptance (jobs : List Job) (id : Nat) (route : Route) (text : Nat)
    (fresh : jobs.find? (·.id == id) = none) :
    let j : Job := {id, route, text}
    submit jobs id route text = (jobs ++ [j], some j) ∧
    submit (jobs ++ [j]) id route text = (jobs ++ [j], some j) := by
  simp [submit, fresh]

theorem replayJob (jobs : List Job) (j : Job)
    (saved : jobs.find? (·.id == j.id) = some j) :
    submit jobs j.id j.route j.text = (jobs, some j) := by
  simp [submit, saved]

theorem conflictingJob (jobs : List Job) (j : Job) (route : Route) (text : Nat)
    (saved : jobs.find? (·.id == j.id) = some j)
    (changed : ¬ (j.route = route ∧ j.text = text)) :
    submit jobs j.id route text = (jobs, none) := by
  simp [submit, saved, changed]

def advance (j : Job) (phase : Phase) : Job := {j with phase, seq := j.seq + 1}

def dispatch (busy : Bool) (j : Job) : Job :=
  if busy = false ∧ j.phase = .accepted then advance j .progress else j

def recover (j : Job) : Job :=
  if j.phase = .progress then advance j .interrupted else j

def stopQueued (route : Route) (id : Nat) (j : Job) : Job :=
  if j.route = route ∧ j.id = id ∧ j.phase = .accepted then advance j .stopped else j

theorem queuedIsolation (route : Route) (id : Nat) (j : Job)
    (other : j.route ≠ route ∨ j.id ≠ id) : stopQueued route id j = j := by
  rcases other with h | h <;> simp [stopQueued, h]

theorem queuedStopped (j : Job) (queued : j.phase = .accepted) :
    dispatch false (recover (stopQueued j.route j.id j)) = advance j .stopped := by
  simp [stopQueued, queued, recover, dispatch, advance]

theorem restartDispatch (j : Job) (queued : j.phase = .accepted) :
    dispatch false (recover (dispatch true j)) = advance j .progress := by
  simp [dispatch, recover, queued]

theorem noRedispatch (j : Job) (running : j.phase = .progress) :
    dispatch false j = j ∧ dispatch false (recover j) = advance j .interrupted ∧
    recover (recover j) = recover j := by
  simp [dispatch, recover, running, advance]

-- Tags 5..9: snapshot, rejected command, cancellation acknowledgement,
-- ordered attached history, provider invocation. Text labels are independent
-- of the ID; zero denotes an empty cumulative answer.
private def snapshot (j : Job) : List Nat :=
  let state := match j.phase with
    | .accepted => 1 | .progress => 2 | .stopped => 3 | .interrupted => 4
  [5, j.route.workspace, j.route.session, j.id, state, j.seq, j.text, 0]

private def sent (result : List Job × Option Job) : List Nat :=
  match result.2 with
  | some j => snapshot j
  | none => [6, 1]

private def history (jobs : List Job) (r : Route) : List (List Nat) :=
  let entries := jobs.filter fun j => decide (j.route = r)
  [8, r.workspace, r.session, entries.length] :: entries.map snapshot

-- One shared workspace in this trace. Only the oldest accepted job can
-- start, and only after the previous holder has left progress.
private def schedule (jobs : List Job) : List Job × List (List Nat) :=
  let busy := jobs.any fun j => decide (j.phase = .progress)
  match jobs.find? (fun j => decide (j.phase = .accepted)) with
  | none => (jobs, [])
  | some j =>
    let next := dispatch busy j
    if next.phase = .progress then
      (jobs.map (fun k => if k.id = j.id then next else k), [snapshot next, [9, next.text]])
    else (jobs, [])

def cancelQueued (jobs : List Job) (route : Route) (id : Nat) : List Job × Option Job :=
  match jobs.find? (·.id == id) with
  | none => (jobs, none)
  | some j =>
    if j.route = route then
      (jobs.map (stopQueued route id), some (stopQueued route id j))
    else (jobs, none)

theorem crossSessionRejected (jobs : List Job) (j : Job) (other : Route)
    (saved : jobs.find? (·.id == j.id) = some j) (different : j.route ≠ other) :
    cancelQueued jobs other j.id = (jobs, none) := by
  simp [cancelQueued, saved, different]

private def cancellation (reply : Option Job) : List (List Nat) :=
  match reply with
  | none => [[6, 2]]
  | some j => [[7, j.id], snapshot j]

private def jobJourney (a b : Route) : List (List Nat) :=
  let first := submit [] 1 a 11
  let running := schedule first.1
  let replay := submit running.1 1 a 11
  let queued := submit replay.1 2 b 22
  let retry := submit queued.1 2 b 22
  let changed := submit retry.1 2 b 33
  let moved := submit changed.1 2 a 22
  let wrong := cancelQueued moved.1 a 2
  let stopped := cancelQueued wrong.1 b 2
  let pending := submit stopped.1 3 b 33
  let waiting := schedule pending.1
  let resumed := schedule (waiting.1.map recover)
  let old := submit resumed.1 1 a 11
  let current := submit old.1 3 b 33
  let finalJobs := schedule (current.1.map recover)
  [sent first] ++ running.2 ++ [sent replay, sent queued, sent retry, sent changed, sent moved] ++
  cancellation wrong.2 ++ cancellation stopped.2 ++ [sent pending] ++ waiting.2 ++
  history waiting.1 a ++ history waiting.1 b ++
  resumed.2 ++ history resumed.1 a ++ history resumed.1 b ++ [sent old, sent current] ++
  finalJobs.2 ++ history finalJobs.1 a ++ history finalJobs.1 b

-- Only an explicit replacement request can expose a QR after pairing.
inductive Display where
  | invitation | log
  deriving DecidableEq

def display (paired manual : Bool) : Display :=
  if paired && !manual then .log else .invitation

def dismiss : Display → Display := fun _ => .log

theorem pairedIsPrivate : display true false = .log := rfl

theorem firstInvitation : display false false = .invitation := rfl

theorem noInvitationAfterDismiss (d : Display) : dismiss d ≠ .invitation := by
  simp [dismiss]

-- The primary surface and the activity pane can coexist on a wide terminal.
def logVisible (screen : Display) (room : Bool) : Bool := screen == .log || room

theorem wideActivity (s : Display) : logVisible s true = true := by simp [logVisible]

def displayCases : List (List Nat) :=
  [false, true].flatMap fun paired => [false, true].map fun manual =>
    let screen := display paired manual
    let qr := decide (screen = .invitation)
    [paired, manual, qr, logVisible screen true, qr, decide (dismiss screen ≠ screen),
     decide (dismiss screen = .invitation)].map Bool.toNat

-- Offset counts events after the viewport. While paused, a new event moves
-- both the end of the log and the offset, keeping the same window in place.
def startRow (count height offset : Nat) := count - (height + offset)

theorem pausedAnchor (count height offset : Nat) :
    startRow (count + 1) height (offset + 1) = startRow count height offset := by
  unfold startRow
  omega

def revokeAccess (paired requested confirmed : Bool) : Bool := paired && requested && confirmed

theorem explicitRevoke (paired requested confirmed : Bool) :
    revokeAccess paired requested confirmed = true → paired = true ∧ requested = true ∧ confirmed = true := by
  simp [revokeAccess, and_assoc]

def authorize (complete matching expired : Bool) := complete && matching && !expired

theorem exactApproval (complete matching expired : Bool) :
    authorize complete matching expired = true ↔ complete = true ∧ matching = true ∧ expired = false := by
  simp [authorize, and_assoc]

private def visibleRows (count offset : Nat) : List Nat :=
  let first := startRow count 3 offset
  [1, decide (offset > 0) |>.toNat] ++ [2,3,4,5,6].map fun i =>
    (decide (first ≤ i ∧ i < first + 3)).toNat

def dashboard : List (List Nat) :=
  let unpair := [false,true].flatMap fun paired => [false,true].map fun confirmed =>
    [paired, confirmed, revokeAccess paired true false, revokeAccess paired true confirmed].map Bool.toNat
  let offers := [(true,true,false),(true,false,false),(true,true,true),(false,false,false)]
  [visibleRows 6 0, visibleRows 6 1, visibleRows 7 2, visibleRows 7 0] ++ unpair ++
    offers.map fun (complete,matching,expired) => [complete, authorize complete matching expired].map Bool.toNat

-- The host binds the mutation to a checked parent identity, not a client path.
-- Name safety includes the wire shape, single-component and UTF-8 size checks.
def newFolder (parent : Handle) (current : Nat) (safe occupied : Bool) : Bool :=
  decide (parent.identity = current) && safe && !occupied

theorem creationRequiresSafeTarget (parent : Handle) (current : Nat) (safe occupied : Bool) :
    newFolder parent current safe occupied = true ↔
    parent.identity = current ∧ safe = true ∧ occupied = false := by
  simp [newFolder, and_assoc]

private def folderJourney : List (List Nat) :=
  let parent : Handle := ⟨3, 33⟩
  -- Fresh Unicode child; collision with it, file, symlink; stale parent;
  -- bad name, traversal, bad flags, extra path, unknown parent; byte limit.
  let ok := newFolder parent 33 true false
  let occupied := newFolder parent 33 true true
  let invalid := newFolder parent 33 false false
  let changed := newFolder parent 34 true false
  [[10] ++ ([ok, newFolder parent 33 true ok, occupied, occupied, changed] ++
    List.replicate 14 invalid ++ [ok]).map Bool.toNat]

def journey : List (List Nat) :=
  let start : Host := {launch := 10}
  let folders := listing 9 [⟨9, 1, true⟩, ⟨9, 2, true⟩, ⟨9, 3, true⟩, ⟨9, 4, false⟩, ⟨2, 5, true⟩]
  let a : Handle := ⟨1, 11⟩
  let b : Handle := ⟨2, 22⟩
  let first := create start 1 a 11
  let retry := create first.1 1 a 11
  let mismatch := create retry.1 1 b 22
  let second := create mismatch.1 2 b 22
  let third := create second.1 3 a 11
  let replaced := create third.1 4 ⟨3, 33⟩ 34
  let routes : List Route := [⟨1, 1⟩, ⟨2, 2⟩, ⟨1, 3⟩]
  let resumed := reopen replaced.1 20 1
  let separate : Host := {launch := 20}
  [[0, start.launch], [1, folders.length] ++ folders,
   created 1 1 first.2, created 1 1 retry.2, created 1 2 mismatch.2,
   created 2 2 second.2, created 3 1 third.2, created 4 3 replaced.2,
   attached replaced.1 ⟨1, 1⟩, attached replaced.1 ⟨2, 1⟩,
   inventory replaced.1 routes, [0, resumed.launch], inventory resumed routes,
   attached resumed ⟨2, 2⟩, attached resumed ⟨1, 3⟩,
   [0, separate.launch], inventory separate routes] ++ folderJourney ++ jobJourney ⟨1, 1⟩ ⟨1, 3⟩

end Coder.Phone

namespace Coder.Phone

-- Native idle is shared by completed and interrupted turns. Reconstruct only
-- from a complete, bound journal finish, never from idle or elapsed time.
structure Finish where
  route : Route
  job : Nat
  answer : Nat
  complete : Bool

def reconcile (route : Route) (job : Nat) (finish : Finish) : Option Nat :=
  if finish.route = route ∧ finish.job = job ∧ finish.complete then some finish.answer else none

theorem noGuess (r : Route) (j : Nat) (f : Finish)
    (bad : f.route ≠ r ∨ f.job ≠ j ∨ f.complete = false) : reconcile r j f = none := by
  rcases bad with bad | bad | bad <;> simp [reconcile, bad]

theorem exactFinish (f : Finish) (valid : f.complete = true) :
    reconcile f.route f.job f = some f.answer := by simp [reconcile, valid]

structure Title where
  route : Route
  phone : Nat
  native : Nat

def rename (s : Title) (title : Nat) : Title := { s with phone := title, native := title }

theorem renameIdentity (s : Title) (n : Nat) : (rename s n).route = s.route := rfl

def completion : List (List Nat) :=
  let r : Route := ⟨1, 1⟩
  let changed := rename ⟨r, 1, 1⟩ 2
  [decide (changed.route = r), decide (changed.phone = changed.native)].map Bool.toNat ::
    [true, false].map fun exact =>
      let answer := reconcile r 1 ⟨r, 1, 42, exact⟩
      let uncertain : Job := {id := 1, route := r, text := 11, phase := .progress}
      let rerun := decide ((dispatch false (recover uncertain)).phase = .progress)
      [exact, answer.isSome, decide (answer = some 42), rerun].map Bool.toNat

end Coder.Phone

namespace Coder.Phone

-- Acknowledging uncertainty clears a barrier, never a dispatch marker.
def blocked (pending : Job) (route : Route) (confirmation : Option (Route × Nat)) : Bool :=
  pending.phase == .interrupted && pending.route == route &&
    confirmation != some (pending.route, pending.id)

theorem exactConfirmation (j : Job) (ack : Option (Route × Nat))
    (interrupted : j.phase = .interrupted) :
    blocked j j.route ack = false ↔ ack = some (j.route, j.id) := by
  simp [blocked, interrupted]

theorem otherSession (j : Job) (route : Route) (different : j.route ≠ route)
    (ack : Option (Route × Nat)) : blocked j route ack = false := by
  simp [blocked, different]

end Coder.Phone
