# Phone link v2 — interactive sessions

Reliable ordered data channel `coder.v2`, binary UTF-8 JSON, one object
per frame, maximum 65536 bytes. No implicit session, expiry or downgrade.
Only after authenticated negotiation (or explicit local `coder serve --stdio`
for isolated client tests, newline delimited). One host, one paired phone,
many sessions. Send `hello` first. Every request carries `v:2`, `type`,
unique `id` (UUID string; opaque, preserve spelling) and object `body`.
Replies carry `v:2`, `type`, same `id`, object `body`. Error type `error`
with body `{code,message}`. All session-scoped requests/replies/events also
have top-level `workspace` and `session` strings. No arbitrary cwd on turns.

| Request | Request body | Reply type and body |
| --- | --- | --- |
| `hello` | `{}` | `hello` `{home,launch,launches:[string],capabilities:[string],bash:bool}` paths are Mac strings |
| `directory.resolve` | `{path}` absolute or `~/…` | `directory` `{handle,path,parent}` canonical path and optional parent path |
| `directory.list` | `{path,hidden:bool,offset:int}` | `directory` `{handle,path,parent,entries:[{name,path}],next}` parent and next offset nullable. Canonical current path, rows are folders only. |
| `directory.create` | `{handle,name,hidden:bool}` confirmed parent handle, one new component, no route | `directory` first page of the new folder, with a fresh handle. Only if `hello.capabilities` includes `directory.create`. |
| `session.create` | `{handle}` from current directory response | `session.created` `{workspace,session,path,title}` and both route fields on envelope. Reuse ID and original handle to reconcile a lost response. |
| `session.list` | `{offset:int}` | `sessions` `{entries:[{workspace,session,path,title}],next}` nullable next offset |
| `session.rename` | `{title}` nonempty trimmed single line ≤128 UTF-8 bytes | `session.renamed` same body as `session.created` |
| `session.attach` | `{offset:int}` | `session.attached` `{entries:[snapshot],next}` ordered jobs, nullable next offset |
| `turn.send` | `{text}` up to 8192 UTF-8 bytes, ID is durable job UUID | `accepted` then `progress` and `done`, `failed`, `interrupted` or `stopped`; each a snapshot |
| `turn.cancel` | `{job}` exact original job UUID | `cancel.requested` `{job}` then updated job snapshot |
| `turn.resolve` | `{job}` explicitly abandon interrupted attempt after review | `turn.resolved` `{job}` then `resolved` snapshot; never retries |
| `seen` | `{job}` | `seen` `{job}` |

Folder creation is a direct filesystem operation, independent of Bash. The host
checks the parent identity and creates exactly one new private directory, never
replacing an existing entry. Names must be 1–255 UTF-8 bytes without surrounding
whitespace, slashes, controls, unsafe directional characters, or `.`/`..`.
Never queue or automatically replay creation: if the response is lost, refresh
the parent. Creating a session remains a separate action.

Snapshot is a full v2 envelope with original job id, top-level route and
positive integer `seq`, type as above, body `{text,answer,activity}` strings
(original input, cumulative answer, safe activity). Optional `body.status` is a display-only model/usage string. `body.tools` is a bounded timeline of up to 16 `{name,state}` entries (`running`, `done`, `failed`, `stopped`), never arguments, output, or reasoning. Replace only on higher
sequence for that job in that route. Never append duplicate deltas. A repeated
`turn.send` returns the saved snapshot, not a second execution. Attach on
reconnect before sending uncertain jobs. Persist results before `seen`.
`session.list` also works while turns run. No session expires.


`interrupted` pauses dispatch in that session. `seen` confirms receipt only;
it cannot lift that barrier. The phone requires user review and waits for a
new durable `resolved` snapshot before sending queued follow-ups. Disconnect
and replay before the resolved snapshot are safe. One automatic attempt per
job; a new prompt always requires a new ID. No session or job expiration.

## LAN signaling preview

The interactive `coder serve` controls are Mac-only. They require no app
update and leave the v2 wire protocol and `coder serve --stdio` unchanged.
An unpaired host immediately displays a private five-minute QR, renewing it
while the invitation is open. A paired host starts on a redacted dashboard
of recent activity. Select actions with **Left/Right** or **Tab**, then press
**Enter**, or use shortcuts instead of typing commands:

- **P** starts pairing or refreshes the QR. **Esc** hides the QR and cancels
  the invitation. If the QR doesn't fit, enlarge the terminal or reduce the
  font size.
- **R**, then **Y** forgets the pairing and stops the host. **Esc** cancels
  the confirmation.
- **Q** or **Ctrl+C** exits the host.

An authenticated scan clears the QR; explicit Mac approval is still required
before enrollment. The QR contains JSON fields `v`, `host`, `port`,
`pair` (UUID), `key` (standard base64 of 32 random bytes). Never log QR or
SDP. Mac sends a fresh 32-byte challenge. Offer and answer each use a four-byte
big-endian length followed by a CryptoKit-compatible AES-256-GCM combined
box (12-byte random nonce, ciphertext, 16-byte tag). Associated data is the
UTF-8 direction label `coder.v2.offer` or `coder.v2.answer` followed by the raw
challenge. Plaintexts are respectively complete offer SDP and a JSON object
with `pair`, `sdp` and the base64 reconnect `key`. For enrollment compare the
first four SHA-256 bytes of the exact offer in lowercase hex on both devices.
Only for an expected request with identical codes, enter the eight matching
hex characters in the Mac verification dialog and press **Enter** within
45 seconds. **Esc** denies the request.

WebRTC checks the DTLS fingerprint negotiated via authenticated SDP. This
preview uses symmetric pairing on a trusted LAN, not the planned public-key
identity and CloudKit rendezvous protocol. Protect the invitation like a key.

`snapshots.json` is a synthetic receive trace for two short fixture routes.
The final two frames are stale. The expected states are A interrupted at
sequence 3 and B done at sequence 4. The iOS test bundle mirrors this file.
