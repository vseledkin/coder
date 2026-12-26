# CoderMailbox

Swift 6 library for macOS 14+. The host injects a `CKDatabase` with private
scope and a UUID for one pair. No container, subscription, IPC endpoint or
agent is created. Only pass opaque, already protected signaling bytes. The
host must authenticate local callers, restrict pair and direction, and verify
the envelope, expiry, generation and answer-to-offer binding independently.
CloudKit metadata is not authentication. Never log records or payloads.

## v1 interop contract

Private default zone, type `CoderSignalV1`, two fixed record IDs per pair:
`coder.v1.<lowercase-hyphenated-uuid>.offer` and
`coder.v1.<lowercase-hyphenated-uuid>.answer`. Direct ID lookup; no queries.

| Field | CloudKit type | Contract |
| --- | --- | --- |
| `generation` | Int64 | Positive, strictly increasing per slot; answer echoes offer generation. |
| `expiresAt` | Date/Time | Absolute UTC instant, normally creation + 120 seconds. No renewal on retry. |
| `payload` | Bytes | 1–65,536 opaque bytes; zero bytes reserved for expired tombstones. |

`publish(_:to:)` checks lifetime before and after fetching. It saves the
fetched change tag (or creates only if absent) with `ifServerRecordUnchanged`.
Equal or lower generations fail even after expiry. Never blindly retry a
conflict or ambiguous save: read back and reconcile first. `read(_:after:)`
returns only a newer live signal, requires at most 120 seconds remaining,
and conditionally clears expired bytes without deleting the generation.
Cleanup is lazy, not guaranteed physical erasure at expiry.

Use `read` on a notification hint and `next(_:after:)` for missed pushes.
`next` checks immediately, then every 10 seconds until success or task
cancellation. Transient errors back off exponentially to 120 seconds plus
jitter, honoring longer server retry delays. Other errors surface to the
host. Serialize polling per slot, respect retry delays on explicit calls,
and advance the caller's cursor only after verification. Cancel on revoke.

`swift test` uses local record objects and fake storage only. Deployment,
CloudKit schema setup and device tests are separate integration steps.
