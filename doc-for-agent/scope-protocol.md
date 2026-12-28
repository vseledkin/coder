# Scope observation protocol v1

[Agent guides](README.md) · [Offline viewer](scope-examples.md) · [Design](sigil.md#5-automatic-discovery-and-local-socket) · [Checklist](implementation-plan.md#09-connect-scope-automatically-and-safely--u2)

**09.1 specification, not an enabled IPC transport.** The
[local demonstration](scope-examples.md#watch-the-interpreter) uses an in-process
queue and calls the snapshot and read encoders directly. It does not implement
or bypass a network handshake; there is no external peer. Coder owns execution and the
observation stream; Scope owns only its display. The offline `Replay` format
is not this wire protocol. It includes fixture names that would not be safe
to send for arbitrary programs.

## Terminal push channel

**Implemented separately from v1.** [Reviewed Sigil terminals](../doc-for-human/coder-scope.md#watch-a-terminal-chat)
use `scope-terminal/2` to a dedicated headless relay, followed by
`scope-hub/2` to the shared desktop. This replaces the first single-window
terminal push format; incompatible versions fail closed. Neither is an
extension of the proposed pull protocol. No session ID, titles, prompts,
paths, credentials, raw usage documents or task outputs appear in the feed.

1. Require explicit opt-in, a reviewed full-screen chat, no configured
   hooks, no CI or known SSH indicators. A tool-free launch accepts only
   a denied grant. `--terminal-program ... --allow-bash` can also observe
   a workspace grant, only while bound to the original terminal. Recheck
   session identity, grant and hooks before observing each turn. `/tools`
   can attenuate the grant without changing the launch binding. Scope
   does not grant shell access. **Bash runs unsandboxed as the desktop
   user**; same-account tools must be trusted. Do not rely on the channel
   as a security boundary against a command running with your permissions.
2. Coder binds a one-shot Unix stream under a private directory in the
   root-owned sticky system `/tmp`, outside the workspace. A public path in
   argv is **not** a capability. Remove it on first accept. Verify effective
   UID and PID on both sides: unreaped child and spawning parent. The child
   sends `scope-terminal/2:` and the pinned 64-character revision, echoes a
   fresh 32-byte challenge and closes its write half. The connected socket
   is the grant. Coder sends a random nonzero u64 alias and only fixed records.
   The dispatch thread uses a bounded nonblocking queue (512 records).
   Before opt-in the terminal keeps only the currently open structural stack;
   a late attachment numbers those visits and subsequent entries from one.
   Overflow stops observation, not execution. A separate forwarder retains
   up to 2,048 structural records in memory for automatic relay recovery.
   After a relay exit or write failure, recheck the installed executable,
   pair a fresh child, and replay the same alias from a whole-root boundary.
   The replacement receives the omitted visit count, not a session ID, and
   never launches a window. Check the terminal link's close latch before
   pairing and again before handing history to a replacement. An old queued
   packet is not a grant. A write admitted earlier may still drain. Test
   `reconnect_cut` for both boundaries and `scope_read_only` for Full
   success and refusal with the viewer off, live, late or disconnected.
3. The relay uses the same installed executable as the desktop. It requests
   Sessions once and then reconnects only to an open viewer. The home lock
   remains a focus signal and exclusive listener lease, never a grant. The
   listener starts for Sessions in a private 0700 system temp directory keyed
   by UID and the private home's device and inode. No identity is written in
   the lock. The relay and desktop check OS credentials and executable path
   on both ends (Darwin kernel audit token via libproc; Linux `/proc` with
   device and inode comparison). A different installation cannot take over.
4. After peer checks, send `scope-hub/2:`, revision and a fresh 32-byte
   challenge. The desktop replies with the 16-byte home binding and echo.
   The relay sends alias and last omitted visit ID (two big-endian u64s),
   waits for `ready`, then pushes the retained suffix and subsequent records.
   There are no viewer commands. A relay retains 2,048 records in memory,
   evicting whole root groups, never starting replay inside a child. IDs
   do not restart on reconnect. The desktop validates the whole replay and
   skips overlapping dispatch records (two per omitted visit). A missing
   range breaks graph continuity. Reconnect rebinds the leased listener;
   it cannot send input to the relay or terminal. The execution thread
   never waits for a desktop reader.
5. All records are 64 bytes, unused bytes zero. Visit tags 1/2/3 mean
   running/returned/failed, followed by big-endian site u32, ID u64, caller
   u64 and elapsed microseconds u64. Aliases use approved source order. IDs
   increase from one across prompts. A nonzero caller names the active root;
   close in stack order. All zeros ends an idle stream. Only the push format
   carries caller IDs; **v1 still has no caller field**.
6. Tag 4 carries cumulative totals at idle boundaries. A flags byte encodes
   presence of input, output, cache reads, writes, USD, then the plan flag
   (bits 0–5). Follow with calls, input, output, reads, writes and IEEE-754
   USD bits, each big-endian u64. Invalid counts, negative/nonfinite prices,
   noncanonical fields, decreasing clocks or call counts and crossed visits
   terminate the feed. A partial record or EOF without End is a disconnect.

This assumes trusted installed software and a trusted desktop account.
Path/ownership checks are not code signing, and a challenge echo is not
identity by itself. OS peer checks do not defend against an adversary
controlling the account, runtime, debugger or OS. Environment checks are not
proof of locality. Do not run this with untrusted same-account workers.

The remaining sections describe **only the proposed v1 pull protocol**.

## Authority and transport

One authenticated connection to one run on a local `AF_UNIX` stream. No TCP,
HTTP, stdin, session file or workspace fallback. Discovery and peer verification
precede these messages. The endpoint is under a private, owner-only runtime
directory outside workspaces. Require owner checks, OS peer credentials and a
run-specific attachment capability exchanged via protected local IPC, not an
argument, query, log, inherited worker environment or field in the JSON. Same
UID alone is insufficient. If workers can impersonate Scope, access the grant
or reach the private channel, **disable attachment**. This document does not
establish that the platform can provide isolation. No transport may ship
without resolving that prerequisite.

A client can request **only** `hello`, `snapshot` and `events.read`. No tool,
approval, input, pause, resume, retry, cancel, mutation, subscription callback,
file, output or history-by-path operations. Closing a socket or pausing a view
has no execution semantics. Coder does not wait for a reader. Project approved
fields before enqueueing, on a separate bounded observation path. Never store
a provider reply, command, prompt, reasoning, credential, path, account ID,
user label, free-form error or session identifier in that queue. No default
trace persistence. Observer failure never modifies the authorized action,
provider request, cache prefix, budget, journal, required receipt or stdout.

## Framing and negotiation

Frames consist of a four-byte unsigned **big-endian byte length** followed
by exactly that many UTF-8 bytes containing one JSON object. No newline,
compression, trailing data, duplicate keys, unknown fields, recursion deeper
than eight containers or generic extension maps. Reject invalid lengths
**before** allocating the payload. The pre-negotiation limit is 4,096 bytes;
after negotiation the hard maximum is 1,048,576 bytes. Zero length, truncated
frames, oversized collections, invalid encodings or unsupported messages end
the connection; the client keeps its last committed view marked disconnected,
never half a frame. Do not reflect payloads in diagnostics. Use unsigned
integers (no signs, exponent or floats); counters fit `u64` and never wrap.

One outstanding request, one response, FIFO. The first exchange is:

```json
{"op":"hello","versions":[1],"max_bytes":1048576,"max_events":256}
```

```json
{"op":"hello","v":1,"run":73,"revision":9,"max_bytes":1048576,"max_events":256}
```

`versions` contains 1–8 distinct positive `u16` values. Choose the highest
mutually supported version or close with no observation data. `max_bytes` is
4,096–1,048,576 and `max_events` is 1–256. Return the smaller of each peer's
limits. Apply both in both directions. No renegotiation. All subsequent frames
carry `v`, `run`, `revision` and `op` exactly. Run and revision are nonzero
opaque server-assigned integers, not credentials or content hashes. A run ID
is fresh on every producer restart; a revision identifies one immutable
sanitized graph within that run. Changing the graph requires a new run. Reject
crossed identities before inspecting events; never follow an unsolicited run
redirect. Reauthenticate and handshake on reconnect.

## Atomic snapshot

```json
{"v":1,"op":"snapshot","run":73,"revision":9}
```

```json
{"v":1,"op":"snapshot","run":73,"revision":9,"through":4,"max_id":3,"sites":[1,2],"edges":[[1,2]],"active":[{"id":3,"site":2,"lane":1,"phase":"running"}],"history_lost":false}
```

`through=N` is the greatest published observation sequence included in the
state, initially zero. Capture a consistent immutable projection **and** N at
one publication boundary. Nothing after N may leak into the snapshot. Sites
are 1–10,000 unique nonzero aliases; edges are up to 40,000 directed pairs of
those aliases. Loops are valid. At most 4,096 active IDs, all unique.
`max_id` is the greatest activation ID issued through N (zero iff N is zero).
New starts use strictly increasing IDs. On resync neither counter can go
backward. No ID may reappear after retirement or change its lane or site.
The snapshot must reach at least the last reported gap high-water and cannot
change state at an unchanged cursor. Keep canonical edge ordering. Lane
aliases are 0–127. Site aliases fit `u32`, activation IDs fit `u64`. No source text or inferred labels. An active entry has
exactly the fields shown and phase `running` or `waiting`. History before N
is not reconstructed from this summary. `history_lost` records producer-side
loss of detail. An initial summary does not assert that full history is present.

A snapshot must fit **one** negotiated frame. Never truncate a graph or omit
an active visit to make it fit. If unavailable, return only the envelope with
`op:"unavailable"` and close. Validate the entire snapshot before replacing
visible state. Reject a rollback of N or changed graph for the same identity.
A truncated snapshot is not a commit. Same-run resync preserves the visible
loss marker. A different run starts with fresh state, never an old cursor.

## Ordered reads

```json
{"v":1,"op":"events.read","run":73,"revision":9,"after":4,"limit":32}
```

```json
{"v":1,"op":"events.read","run":73,"revision":9,"after":4,"next":5,"events":[{"seq":5,"id":3,"site":2,"lane":1,"phase":"returned"}]}
```

`after=A` is exclusive. `limit` is positive and at most the negotiated event
limit. Return an immediately available contiguous prefix `A+1…B` fitting both
limits, with `next=B`; an empty response has `next=A` and is not completion.
The first version polls; allow at most 30 reads per second per connection,
back off on empty results, and close on sustained excess. Limit to four
clients per run. Rings serve readers independently; reads never consume or
acknowledge execution events. No long-running operation holds an agent lock.

Each event contains exactly `seq`, `id`, `site`, `lane`, `phase`. IDs are
nonzero run-local aliases, never reused. `running` creates an activation or
resumes a waiting one. `waiting` suspends a running activation. `returned`,
`verified`, `failed`, `denied` and `cancelled` finish an active activation.
Only the explicit `verified` phase reports a passed check; a return or an
empty active set is not acceptance. A site and lane cannot change within an
activation. Validate identity, bounds, transitions, continuity, response
cursor and all events **before** publishing any part of the batch. Sequence
order is not a causal relationship. Parent links, metering, per-attempt
telemetry and approved names require a later negotiated schema; never infer
these from a missing field or convert absence into zero cost.

## Gaps and recovery

If the requested prefix has expired, A is ahead of publication, or an update
was lost to backpressure, respond with the envelope, `op:"gap"`, `after:A`
and `through:N`, **no partial events**. On observation loss advance the
publication sequence, refresh the authoritative projection and invalidate
reads crossing the lost range. If a consistent projection cannot be obtained,
return `unavailable`. Sequence exhaustion ends the stream, never wraps it.

| Reader input | Transition |
| --- | --- |
| Fresh authorized hello | Need snapshot; no reads yet. |
| Complete snapshot at N | Replace graph and active set atomically, read after N. |
| Valid contiguous batch starting at current cursor + 1 | Commit once. Preserve previous gap indicators. |
| Exact duplicate of the last committed batch | Ignore by identity and sequence. Never reapply an effect. |
| Partial overlap, hole, invalid transition, cursor mismatch or `gap` | Retain last good view with visible incomplete marker; request snapshot, not a suffix. |
| Disconnect or partial frame | Freeze last good view, label disconnected. Reauthenticate; request a new snapshot even for the same run. Mark missed history if N advanced. |
| Other run or revision | Reject; never mix graphs, activation IDs or cursor state. Only a new authorized handshake can switch runs. |

Local duplicate suppression applies to a previously accepted batch, not a
license for a peer to answer an unrelated request. A fresh snapshot cannot
recover dropped details. If a refresh fails, keep the gap visible. Never
synthesize a successful end event or retry a model/tool action to repair the
view. Automatic launch, isolation, endpoint maintenance and pressure testing
are independent release gates.
