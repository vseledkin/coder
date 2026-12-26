# Coder on Mac — `coder serve` implementation plan

**Proposal, not a shipped command.** Based on the 24 December 2026 WebRTC
brief (35 pages) and Coder `b58d2b1`. The companion project is a separate
Swift project next to this one. Its plan is `../coder-ios/PLAN-iphone.md`.
Neither build should require the other checkout or the original brief.

**Revised goal: one Mac host, many independent Coder TUI sessions.**
Start `coder serve` anywhere. A paired iPhone can choose any accessible
Mac directory and start or resume a native session. **No session timeout.**
This supersedes the brief's fixed folder, global chat, global queue and
time-based routing. The [v1 exchange](protocol/phone/v1/README.md) is an
isolated text prototype, not the multi-project protocol.

## The first acceptance scenario

```sh
# Proposed: run once, from any directory. No project arguments required.
coder serve
```

1. Pair once. The launch directory is a picker shortcut, **not** a root,
   a default execution target, or an implicit session. Starting the host
   must not load project instructions, run hooks, or start a model.
2. On the iPhone choose **+ → New session → Browse Mac**, navigate to
   `/path/to/project1`, tap **Start here** and give A a long task.
3. Without returning to the Mac, start B in `/other/place/project2` while
   A continues. No registration, root allowlist, second CLI, QR scan or SSH
   is required. A and B have separate native IDs, history, tools and cwd.
4. Switch between them, interrupt B, inspect A's tools and diff, disconnect,
   then reconnect days later. Verify both sessions retain their identity,
   history and drafts. A new session is always an explicit action.

Optional convenience: `coder serve --workdir /path/to/project1` adds a
starting-location shortcut. If two terminals run this command for project1
and project2, both join the same host and offer both locations. Neither can
restrict routing to itself or steal the other's sessions. The phone can
still start a third session in a completely different folder.

## Ownership and boundaries

```text
iPhone: one paired connection; many independent views
                         ↕ WebRTC (authenticated, multiplexed)
Mac: coder serve host — device policy, workspace registry, jobs.sqlite
        ↕ private local IPC                  ↕ private local IPC
   project1 / session A worker         project2 / session B worker
   native journal A, tools, cwd A      native journal B, tools, cwd B

Signaling only: iPhone ↔ private CloudKit ↔ coder-mailbox ↔ host
```

- **One coordinator per Mac user and canonical `$CODER_HOME`.** The first
  `serve` invocation starts or connects to a background host in the same
  Coder binary. A host lock protects only singleton startup, not execution.
  Later invocations register through a private, owner-checked Unix socket.
  Only the host owns the device keys, offer/answer slots, WebRTC link and
  ledger. Detect stale sockets, reject incompatible local protocol versions,
  and support concurrent starts without two hosts. Separate Coder homes
  remain distinct authorities and cannot silently combine grants.
- **Host lifetime is not session lifetime.** Each foreground invocation
  holds a host reference and can contribute a picker shortcut. Closing one
  does not end another's work. Duplicate locations collapse by directory
  identity. Reject conflicting host security options instead of widening
  access. Keep the host alive while a reference, accepted work or opt-in
  service needs it. After shutdown, rerunning `coder serve` from a different
  directory restores the same registry. `status` distinguishes the host,
  workers, saved sessions and live turns. No inactivity-based session cleanup.

- **One isolated execution context per live session.** Prefer a child of
  the same binary with an explicit cwd and a typed, inherited private IPC
  channel. Do not spawn a shell from a path string, emulate a PTY, or run
  a second ACP server. A worker runs the shared interactive Coder logic.
  Separate processes avoid process-global cwd, environment and terminal
  state leaking between projects. Workers can be recycled between turns; saved sessions
  and their native IDs outlive both worker and phone. The host supervises
  children, authenticates ownership and reconciles orphans before restart.
- **Coder** owns provider credentials, project trust, hooks, policy and
  canonical sessions. A newly chosen directory does not inherit project1's
  Bash, model overrides, MCP bindings or trust. The Mac remains the only
  agent. No changes required to Semanteka.

- **`coder-mailbox`** is a small, separately entitled macOS helper in this
  repository, proposed under `apple/CoderMailbox/`. It moves opaque
  signaling records only, not commands, agent credentials or history.
- **`coder-ios`** owns the native SwiftUI app and later Share Extension.
  Swift handles UI, lifecycle, Keychain, storage, CloudKit and the protocol.
  Start with a Swift adapter for a reviewed iOS WebRTC library and a Rust
  adapter on Mac. Share a wire contract and fixtures rather than coupling
  the builds. The PDF's shared Rust `coder-link` via UniFFI remains an
  option behind that adapter if device measurements justify it, not a
  prerequisite for a Swift app.
- **Network:** the mailbox is for pairing and SDP only. STUN learns
  addresses; it cannot exchange offers or relay data. ICE chooses the path.
  Chat, control and files use SCTP over DTLS. History sync is independent
  and optional for delivery. No public listening API, custom signaling
  service or always-on iOS connection. A relay, if enabled, is not direct.

## Delivery sequence

Each row is an integration gate, not a promise that a platform feature works.
M0 and the CloudKit latency experiment in M3 can run alongside M1. M2 is
the first real agent demo. M3 is the remote text MVP. Keep a working text
path while adding M4–M7.

| Gate | Coder / Mac | Swift iPhone | Evidence to advance |
| --- | --- | --- | --- |
| M0: link experiment | Rust WebRTC echo peer, disposable LAN signaling, protocol fixtures | Physical-device + simulator build, data channel, local network permission | Exchange text and binary both ways, restart after network change; no access to an agent |
| M1a: workspaces | Host lifecycle, grants, directory resolver, session workers, ledger | Sessions screen, folder picker and v2 store against scripted host | Bare `coder serve` starts A and B from phone; two invocations share one host |
| M1b: interactive turns | Shared TUI actions, scoped events, scheduling, recovery | Per-session composer, output, status, Stop and follow-ups | Interleave two runs; crash/reconnect, no cross-delivery or duplicate execution |
| M2: paired Wi-Fi | Local pairing, grants, revoke and authenticated v2 link to workers | QR, Face ID/passcode, switch and rejoin | Pass both project1/project2 scenarios on a device. Revoked peers cannot list, resume or submit |
| M3: remote text | Mailbox helper, STUN, restart and user LaunchAgent | CloudKit, foreground reconnect, connection states | Home Wi-Fi ↔ cellular; asleep → queued → awake → delivered. Decide TURN now if blocked |
| M4: rich conversation | Validate uploads; capture approved outputs | Resumable images, Markdown, math, file cards | Disconnect mid-file in each direction and verify bytes; no arbitrary file reads |
| M5: history | Authoritative session lookup and display catch-up | Encrypted history, past sessions, fuzzy offline search | Boundary tests, open old session, missing-session recovery, reinstall with/without key |
| M6: voice and share | Mac transcription and capability negotiation | Hold to record; Share Extension intake | Send Russian speech and Safari link offline, reconnect, follow up in same session |
| M7: unattended use | Optional generic APNs, retention, diagnostics and packaging | Notifications, lock, retry and storage controls | Background, sleep, reboot, revoke, denied permissions and full disk drills |

Later: optional TURN if the M3 tests don't already require it, on-device
Whisper if useful, and a Mac chat client. No Telegram bot, raw remote desktop,
semantic search, incoming arbitrary documents or live audio in the MVP.

## M0: remove the two platform unknowns first

1. Record a compatible, licensed and pinned WebRTC implementation on each
   side. The PDF mentions both 0.20 and 0.21 and reports only an in-process
   Linux experiment. Check real builds, binary size, memory, cancellation,
   ICE restart and backpressure; don't infer iOS support from that test.
2. Use a test-only Bonjour rendezvous on an isolated LAN or manually swap
   synthetic descriptions. Bonjour discovers the peer, not the data
   channel. Use `coder.v1` for the isolated echo only; require `coder.v2`
   for authenticated, routed sessions.
   Exercise Unicode, a 16 KiB payload, large replies, disconnect and reopen.
   The unpaired build can only echo fixed test data. Remove the discovery
   listener from production unless a separate LAN mode is approved.
3. Independently round-trip opaque test bytes through a private CloudKit
   container on the actual Apple devices, **after authorization**. Measure
   cold/warm writes, reads, missed notifications and throttling before
   investing in a helper UI. Don't switch providers without review.

## M1a: directory selection and scheduling

- **Authority:** at pairing, clearly state that an approved phone can
  browse Mac directory names and start sessions anywhere accessible to the
  service user. Record that device grant and revision, with immediate
  revocation. No up-front project list or per-folder approval. Honor Unix
  permissions, macOS privacy controls and volume availability. No elevation,
  automatic Full Disk Access or filesystem permission bypass. A denied
  location is a local picker error, not a reason to stop other sessions.
- **Discovery:** expose Home, launch folder(s), filesystem root `/`, mounted
  volumes and recent destinations. `directory.list` returns directories
  only, one level at a time, with breadcrumbs, parent handle, stable sort,
  optional hidden entries and a bounded continuation cursor. No global
  recursive scan. `directory.resolve` supports absolute paths and `~/…`
  on the Mac, never shell expansion. Do not assume names are unique, valid
  UTF-8 or safe to render. Preserve native path bytes locally. Resolve
  symlinks to a visible canonical destination before confirmation.
- **Selection:** return opaque handles bound to device, host, policy revision
  and observed directory identity. `session.create` accepts a selected
  handle, not a shell string. Pin and verify directory identity and access
  again at creation, attach and dispatch. Launch the worker in that verified
  location. If replaced, moved, unmounted or unreadable, report a typed
  error and require reselection; never substitute the server's cwd or
  transparently move an existing session. Handle refresh is not session
  expiration. Browsing must not run Git, MCP, hooks or model requests.
- Resolve trust and load project instructions, skills, custom commands,
  hooks, MCP cwd, Git/checkpoints and provider settings **in the selected
  directory** as a fresh terminal would. Browsing alone never executes
  project code. Trust, working directory and Bash permission are distinct.
  Choosing a folder never enables Bash. Enforce the host permission ceiling
  and any stricter project policy. No project-specific setup is required.
  Cwd is **not a sandbox**. Explain unsandboxed access at grant time.
- A session owns its transcript, live control/cancellation token, queue,
  usage, model/effort, tool handles, steering and interruption state. One
  active turn per session. Run independent worktrees concurrently (initial
  host capacity at least two), round-robin ready queues with bounded quotas.
  For the same Git worktree, including nested directories, serialize
  potentially mutating turns under one checkout lease. For non-Git folders
  treat equal or overlapping trees as conflicting. Offer a linked worktree
  for parallel edits. Separate conversations in the same folder are valid;
  display “waiting for workspace” instead of conflating their histories.
  These leases coordinate service workers, not unrelated OS processes.
- Keep native session locks and ACP ownership checks. Allow an explicitly
  shared, idle terminal session to be resumed by exact ID after validating
  directory and authorization; re-read history under lock. A busy external
  owner is not a missing session. Do not take over a running terminal or
  expose private terminal history by default. Live mirroring of standalone
  TUIs would require a later opt-in event bridge, not terminal scraping.

## M1b: share interactive semantics with the terminal

| Current seam | Proposed change and regression guard |
| --- | --- |
| [CLI](src/main.rs), [invocation](src/invocation.rs) | Add `Action::Serve` and `src/serve/`. Proposed interface: `coder serve [--workdir ABS] [--allow-bash]`, plus local `coder serve pair`, `devices`, `revoke ID`, `status`. No directory argument required. Treat launch cwd only as a picker hint; reject prompt/resume conflicts before side effects. Keep existing platforms and default CLI behavior working without Apple frameworks. |
| [ACP](src/acp.rs), [prompt parsing](src/acp/content.rs) | Extract the common parts of `Server::open`, `prompt`, `saved_session` and `Turn::run` into an internal turn service. Keep editor JSON-RPC, history replay, broker and ACP leases in ACP. Accept typed text + validated images. Return a final answer and typed outcome, not just ACP's `stopReason`. |
| [Control](src/control.rs), [shell](src/shell.rs), [stream](src/stream.rs), [agent](src/agent.rs) | `Control::detached` currently takes an ACP sink. Separate explicit working directory, cancellation and typed events from the ACP wire. Audit `control.acp` branches including transport/retry. Preserve editor output, shell cwd and tool IDs. Export typed, policy-filtered activity and output, never raw terminal escapes, hidden reasoning, secrets or diagnostic dumps. |
| [Session](src/session.rs), [journal](src/history.rs) | Retain native locks, exact ID and cwd checks, `Session::submit`, `agent::run`, hooks and result persistence. Add optional job/attempt correlation to durable start/finish evidence, backward compatible with old journals. Never assume interactive `idle` means success. |

Use [terminal behavior](doc-for-human/terminal.md), [shortcuts](doc-for-human/shortcuts.md),
[session handling](doc-for-human/sessions.md) and [Git actions](doc-for-human/git.md)
as the oracle, not ACP alone. Extract a presentation-independent action
and event layer from the terminal/chat/control paths. Ratatui and SwiftUI
render the same outcomes. Keep credential checks, turn and cost limits,
provider refresh, hooks, cancellation and persisted history on the Mac.

| Interactive behavior | Contract to expose |
| --- | --- |
| Session actions | `/sessions`, `/new`, `/resume`, `/rename`, `/fork` and detach. Fork follows Coder's branch/history semantics; new starts empty. Never silently move an existing session to another directory. |
| Live console | Model, effort, context ruler, compaction, usage/cost, capability state, reply deltas/replacements, activity groups, tool start/end, four-line tails, exit/timeout and bounded expandable output. Use stable tool IDs. Only send authorized, sanitized display data. |
| Input during work | Keep the composer available. Follow-ups have distinct IDs, ordered queue, withdraw-before-handoff and restoration on interruption. Preserve steering, refusal, next-step versus next-turn behavior and fresh turn budgets. No second concurrent turn in that session. |
| Commands | Serve a capability/availability catalog and typed actions for `/status`, `/usage`, `/context`, `/model`, `/effort`, `/skills`, `/mcp`, `/diff` and scoped `@` suggestions. Enforce busy/idle rules on the Mac, not just in the UI. Unknown or unsupported commands stay editable. |
| Sensitive actions | For later parity, expose `/compact`, `/review`, worktrees, `/undo` and `/rewind` with preview, explicit confirmation and revision checks. Provider changes require a history-sharing warning. `/tools`, `!` and `!!` require a separate Mac grant. Private manual output never enters model history or cloud sync. No remote credential entry or generic terminal byte stream. |

### Wire contract: v2 explicit routing

Keep [v1](protocol/phone/v1/README.md) for isolated tests. Add paired
`coder.v2` with matching fixtures under `protocol/phone/v2/` and in Swift.
Never silently translate a scoped request into a v1 prompt with a null
session. Authenticate the paired host/device on every connection, then
multiplex sessions on that link. A connection, a process and a session have different IDs.

1. `hello` exchanges versions, capabilities, picker locations,
   session summaries, limits, per-session cursors and outstanding IDs in
   bounded pages. No overlap → upgrade required; no new submissions.
2. `workspace.list`, `directory.list` and `directory.resolve` discover destinations.
   `session.create` carries a persistent client request UUID and a folder
   handle or a revalidated workspace ID. Resolve permissions, reserve a native
   ID durably **before** creating files, and return `session.created` with
   workspace, session, display cwd, effective policy and revision. A lost
   response replays that binding, not a second session. Conflicting reuse
   fails. Creation does not run a model. Validate `session.attach` against
   both IDs and return an authoritative snapshot plus event cursor.
3. `session.list`, `session.attach`, `session.detach` and `session.fork`
   are distinct from `turn.send`, `turn.followup`, `turn.withdraw`,
   `turn.cancel`, `turn.continue` and `seen`. Scope every post-create
   request and event to the authorized workspace and native session.
   Bind mutating actions to request IDs and relevant turn/revision so late
   Stop cannot cancel a newer turn. Example (synthetic IDs):

```json
{"v":2,"type":"turn.send","workspace":"ws-2","session":"native-B","id":"00000000-0000-4000-8000-000000000002","at":"2026-12-24T22:05:00Z","body":{"text":"Run the tests"}}
```

4. `id` identifies a job, not the native session or provider UUID. Use
   per-session cursor plus job, attempt and sequence for progress, tool
   events, transcript, done, stopped, interrupted and failed. Allow bounded
   progress coalescing, authoritative reload on gaps and priority for Stop.
   The selected phone tab is never a routing input.
5. Reconnect: reconcile each route independently, then drain unaccepted
   items with original IDs and destinations. Unknown accepted work is a
   recovery error. Store final reply and verified attachments before `seen`.
   Late frames update their own session only; stale or revoked scopes fail
   closed. Extend these same envelopes to voice, Share and attachments.

### Durable queue and crash boundaries

Use a private service directory under `$CODER_HOME`, outside the worktree.
One host lock, per-session/worktree leases, migrations and quotas. Proposed
`jobs.sqlite` tables: devices, grants, workspaces, picker shortcuts, idempotent
creation requests, sessions (native ID, workspace, visibility, revision),
jobs (device, ID, immutable route and payload digest,
FIFO position, state, session), attempts (start/finish evidence), events
(cursor, terminal payload, seen), materials/attachments (blob ID, digest,
size, durable offset). Keep private keys in Keychain. Reject path aliases,
unsafe links and insecure permissions. Store enough deduplication evidence
after cleanup that an old ID can never silently become a new request.

| Boundary / event | Required behavior |
| --- | --- |
| Before acceptance | Validate identity, capability, size, ownership and staged bytes. Commit job + acceptance event before sending `accepted`. Full disk or failed commit → no acknowledgement or dispatch. |
| Duplicate submission | Unique `(device, id)` plus immutable content check. Same payload → return saved state. Different payload → conflict, never overwrite. |
| Dispatch | Per-session FIFO and workspace conflict checks, not a global queue. Persist the route and start marker before any possible agent effect. Never hold a DB transaction across a model call. |
| Stop or link loss | Queued cancellation prevents dispatch. Running cancellation signals `Control`, waits for worker outcome, then records `stopped` if cancelled. Completion wins if already committed. Disconnect alone never cancels. |
| Restart, no start evidence | Resume durably queued jobs. A partial upload is not a job. Recover transcription separately from agent execution. |
| Restart after start | If a complete journal finish matches **this exact job and attempt**, rebuild the terminal event. Otherwise persist `interrupted` and ask the user. Never guess from the latest reply or replay the prompt automatically. |
| Explicit recovery | `turn.continue` targets the interrupted attempt once, creates one continuation attempt in that session and warns that effects may already exist. Repeated taps/frames cannot start two attempts. A deliberate retry of `failed` uses a new ID. |
| Answer ready | Persist answer, artifact references and terminal event before send or notification. Replay until `seen`. Refuse new work or report expired content explicitly at retention limits; never solve storage pressure by rerunning jobs. |

SQLite and the session journal are not one atomic transaction. Verify the
journal write/flush policy, and test kills on **both** sides of every commit.
The guarantee is at most one automatic dispatch per job, not exactly-once
external tool effects. Don't allow a later same-session prompt to bypass an
unresolved interruption; require a continuation or explicit abandonment.

### Session lifecycle and recovery

**No session timeout, ever.** No TTL, automatic closure, rotation, archiving
or new context based on time. No timestamp participates in target selection.
Inactivity, closing a tab, phone lock, network loss, Mac sleep or restarting
`serve` cannot change a session ID. End of a turn is not end of a session.
Transport deadlines, pairing-code expiry, device locks and explicit per-turn
limits apply to their own operations only. Releasing resources preserves
history and the ability to resume by exact ID. Stop addresses one
turn. Detach removes a viewer, not a job. Explicit archive/removal requires
an idle session and separate confirmation. If a folder becomes unavailable,
freeze that route while other sessions continue. After a worker crash,
reconcile just that worker's journal; after a host restart fence any old
workers before assigning a new owner. Never assume a lost worker is idle.

If a session was deleted, offer a **new** one with a bounded, confirmed
display transcript as untrusted context. Show the change of identity and
preserve the old thread. Never reconstruct tool history or silently reuse
an ID. Deduplicate direct catch-up and cloud imports by route and message ID.

## M2–M3: pairing, signaling and operations

1. **Enroll locally.** Show a QR only on explicit Mac action, never in
   daemon logs. Include protocol version, random pair ID, Mac public key
   and a one-use five-minute secret. Store device identity keys in local,
   non-synchronizing Keychain items. Verify proof of the QR secret and phone
   key possession; confirm the matching device on the Mac, atomically consume
   the invitation, pin both keys and verify the signed confirmation. Deny
   rejected, stale or reused invitations. Same Apple ID alone isn't authority.
2. **Authenticate every link.** Use reviewed signing and authenticated
   encryption libraries and cross-language test vectors. Bind exact SDP
   bytes including DTLS fingerprints, role, pair, generation, challenge,
   timestamp and expiration to the authenticated envelope. Bind the answer
   to its offer. Reject replays, mismatches, unknown and revoked keys before
   opening a command path. Verify WebRTC actually checks the negotiated
   fingerprint. Revocation closes live links, blocks queued dispatch, requests
   cancellation of active work, removes push registration and prevents
   future access. It cannot recall copied history or undo prior actions.
3. **Replace LAN rendezvous.** In a private CloudKit database use bounded
   per-pair offer/answer slots with generation checks, two-minute expiry and
   cleanup. Gather all ICE candidates before publishing. Swift helper uses
   subscriptions plus fallback polling (initial target 10 s); phone checks
   while foregrounded (initial target 1 s up to 40 s). Respect retry-after,
   jitter and backoff. Missed notification, sign-out and quota exhaustion
   are expected. Use versioned, size-limited, user-private authenticated
   local IPC; helper cannot issue jobs or decrypt envelopes.
4. **Establish and recover.** Start with `stun:stun.l.google.com:19302`
   and `stun:stun.cloudflare.com:3478`; document external IP exposure. On
   handoff attempt ICE restart, then a fresh offer and `hello`. Distinguish
   unanswered signaling, failed authentication and ICE no-path. Record
   aggregate connect time and candidate class, never SDP, addresses or keys.
   Stale offers can trigger a presence hint, never a late connection.
5. **Decide using data.** Proposed gate: 20 attempts each on home Wi-Fi
   and the target cellular network with the Mac awake, including cold starts
   and suppressed pushes. Report successful counts, p50/p95 by stage and
   timeouts. Aim for ≥19/20 ready within 40 s per network. Slow mailbox →
   optimize or review Firebase separately. Valid SDP but no path → test
   opt-in coturn with short-lived credentials vs managed TURN; remeasure
   cost, reliability and privacy. No silent fallback to another vendor.
6. **Run unattended.** Opt-in per-user LaunchAgent with absolute paths,
   explicit device policy and optional picker shortcuts, restart backoff and uninstall/stop
   instructions. Verify locked Keychain, login, sleep/wake, helper outage,
   provider auth expiry, disk pressure and two concurrent launches. No
   privileged daemon, auto-login requirement or promise to wake a sleeping Mac.

## M4–M7: feature contracts

- **Materials and answers (PDF §§7, 14).** Advertise actual limits in
  `hello` and revalidate per session: up to eight PNG/JPEG/WebP/GIF images,
  default 4,000,000 bytes each, configurable via `image_max_bytes`. Start
  with text, URL, image and comment. Treat URLs as content, not automatic
  gateway fetches. Defer PDF input until supported. Use opaque file IDs,
  declared type/size/SHA-256, 16 KiB chunks, bounded buffering, durable
  resume offset, verification and atomic publish before acceptance. Never
  trust a filename or read a path just because Markdown mentions it. Export
  only approved, regular, bounded job artifacts captured into private storage.
  [MCP](src/mcp.rs) currently prints temporary media paths; test whether
  the final reply includes them and prefer a structured artifact handoff.
  Missing assets must not lose a successful text answer.
- **History (PDF §§9–11).** Coder's native session is authoritative; the
  phone syncs only the encrypted display copy to a separate private zone.
  Deliver a separate history key over the authenticated pairing; decide
  recovery, rotation, deletion and retention before enabling sync. Never
  synchronize a device identity key, pending command, raw tool log or token.
- **Voice and Share (PDF §§6–7).** Recommend Whisper large-v3-turbo q5_0
  on Mac first. This checkout has no Whisper dependency; check the voice
  work before adding one. Review model license, checksum and install size.
  Negotiate codec, bytes and duration, decode to 16 kHz mono, persist and
  return the transcript before ordinary submission. Empty/failed speech
  never invokes the agent. The extension cannot bypass the app lock: stage
  first, require unlocked review before sending. No direct extension
  channel until a safe write-only authorization model exists.
- **Push (PDF §12).** Optional APNs from Mac only, with local Keychain
  credentials and device token registration over the authenticated link.
  Send generic “Reply ready” or rate-limited “Mac available” only when
  disconnected. No content or actionable commands. Refresh or invalidate
  tokens; delivery is best effort. Reconnect and `hello` work without APNs.

## Verification and rollout

For every behavior change, extend the [Lean design](verification/README.md)
and independently observe the real implementation. Add models incrementally
under `verification/Coder/` and connect them to `Product` and the checked
plan. Model state transitions under explicit authenticated-input assumptions,
not the cryptographic primitives or platform guarantees.

| Proposed model | Invariant and independent check |
| --- | --- |
| `PhoneLink` + `Invocation` | Only confirmed, current, non-revoked peers dispatch. Feed synthetic expired/replayed envelopes and malformed frames; observe zero model calls, including after restart. |
| `ServeQueue` + `Journal` | Commit before acceptance; at most one automatic dispatch; one active turn per session, overlap across independent projects. Fault-inject dropped ACKs, kill points, Stop/resume races and full disk. Count effects with a separate fake provider/tool and inspect disk after restart. |
| `PhoneSessions` + `SessionFiles` | No session expiry: advance a fake clock by minutes, days and years; restart the host from another cwd. Check delayed messages, trashed sessions, busy locks and no silent context switch. Inspect native IDs and next provider input. |
| `PhoneTransfer` + `ImageBoundary` | No unverified bytes reach a turn. Interrupt transfers, corrupt chunks, exceed quotas, replace links; compare independently captured bytes and invocation counts. |
| `WorkspaceRegistry` + `Trust` | Prove directory identity checks, device authorization and independent routes. Test bare startup in an unrelated directory, concurrent launches, duplicate shortcuts, symlink swaps, inaccessible paths, volume removal, nested worktrees and revocation. Observe actual cwd, project context and files touched in two synthetic repositories. |
| `Interactive` + `Followup` + `Steering` | Replay identical scripted actions in the terminal PTY and phone adapter. Compare normalized tool ordering, cancellation, restored drafts, provider requests, diffs, usage and durable session history, not screenshots. |
| `Product` journey | Pair once → start A → phone creates B while A runs → lose B creation reply → retry → stop B → restart → recover A → revoke. Compare observed messages, files, usage and tool counts with Lean, including a deliberately wrong prediction. |

- Keep ACP, terminal, headless, hooks, MCP and Linux tests green. Follow
  the pinned mise/MBX workflow, run `make lean-verify-model` and
  `make lean-verify-implementation-conform-to-model`. Do not require Apple
  accounts, adjacent checkouts or public network peers for deterministic
  new test cases. Run Swift fixture and device tests separately; record
  missing device evidence as unverified, not passed.
- Before enabling distribution, update the human guides, dependency and
  notice inventory, [security policy](SECURITY.md) documentation and
  [release checks](doc-for-human/release.md) as applicable. Model any
  release policy changes and test actual packaging. No signing, provisioning,
  Apple submission or release work without explicit authorization. Keep
  all credentials, personal identifiers and raw diagnostics out of artifacts.
- Rollback: turn off the LaunchAgent/helper, revoke the pairing and stop
  `serve`. Preserve sessions and the deduplication ledger. A downgraded
  binary must refuse an unknown ledger version; no automatic destructive
  migration or prompt replay.

## Implementation order and exit checks

1. Freeze v2 with Swift first: two interleaved sessions, dropped creation
   response, bad scope, pending cancellation, delayed messages and pagination.
2. Build the directory picker service, registry/resolver and the shared interactive adapter in parallel.
   Verify host-only behavior with local synthetic clients before WebRTC.
3. Integrate two workers and ledger; use a barrier to prove simultaneous
   operation in two repositories. Verify different instructions, tool cwd,
   edits, cost totals and conditionally enabled Bash. Repeat in one checkout
   to verify serialized edits. Kill B and confirm A keeps streaming.
4. Complete authenticated device M2 against both launch patterns above.
   Follow with M3 cellular and later parity controls. Do not label an ACP
   text-only demo or a two-peer simulator exchange as TUI parity.

## Decisions to confirm

1. Native SwiftUI and Swift protocol adapter, with native WebRTC on iPhone
   first; evaluate the proposed shared core only if needed.
2. Mac session as authority; encrypted CloudKit display copy. Decide whether
   a separate history recovery key may use iCloud Keychain and what removal
   means across devices.
3. Mac-first Whisper; compare latency, memory, battery and privacy on the
   target phone before moving recognition there.
4. Defer relay ownership until M3. Require separate consent for a managed
   relay or a different signaling provider. Approve bundle identifiers and
   Apple capabilities separately from approving this design.
