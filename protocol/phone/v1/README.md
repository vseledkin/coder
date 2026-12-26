# Phone link v1 — text slice

One UTF-8 JSON object per reliable ordered `coder.v1` data message. This
contract applies **only after** both endpoints authenticate the negotiated
WebRTC fingerprints and check local authorization. Pair identity is implicit;
never trust a caller-supplied device, permission or filesystem path. The
unauthenticated M0 echo experiment is not an endpoint for this protocol.

The synthetic [exchange](exchange.json) is a reconnect after an uncertain
send. UUIDs compare by value, not spelling. `at` is the immutable authored
UTC time; `session` is null for automatic routing, otherwise the full opaque
native ID. The Mac must reject conflicting reuse of `(pair, id)`. Limit each
frame to 16,384 bytes and each prompt to 2,048 UTF-8 bytes in this slice;
no large replies or media until chunk negotiation is available.

1. Phone `hello` lists up to 64 unresolved job IDs from the durable queue.
   Do not submit before a compatible Mac `hello` with `text`. For each
   listed ID, return exactly one current snapshot or include the ID in
   `unknown`. Never infer unknown from omission or timeout. Do not return
   unknown for a job if its execution is uncertain. An unknown *accepted*
   job is a recovery error, never an invitation to rerun it.
2. `text` is replayable under its original ID only while acceptance is
   uncertain. Send `accepted` only after durable storage. `cancel` addresses
   the original job. Duplicate cancels do not restart it.
3. Every server update has an increasing positive `seq` scoped to its job.
   `accepted`, `progress`, `done`, `failed`, `stopped` and `interrupted`
   carry full snapshots, not append-only deltas. `answer` replaces the
   previous visible text. `session` may initially be null. A stale frame
   cannot downgrade a terminal result. Only safe display text belongs here.
4. `seen` means the result is on disk, not that the user has read it. It
   is idempotent; repeat on redelivery. Interruption requires an explicit
   decision. Continuation attempts, file chunks and pagination require a
   later negotiated capability; v1 text-only clients must fail closed rather
   than silently truncating, rerunning or assuming support.

The fixture is mirrored under `CoderTests/Fixtures` in the standalone Swift
project. Neither build needs the adjacent checkout. Check fixture equality
when coordinating updates.
