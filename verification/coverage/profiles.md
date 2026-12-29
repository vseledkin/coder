# 01.2 — reviewed launch profiles (profiles-v1)

[profiles.tsv](profiles.tsv) records **312 selections** in eleven families:
**162 supported**, **146 rejected**, **4 unreviewed**. This is source review,
not runtime certification. Local decisions are distinct from the four broader
outcomes that remain unreviewed.

From the checkout root, with Python 3.11+:

```sh
d=verification/coverage
python3 -B "$d/check_profiles.py" --probe
awk -F '\t' '$2=="unreviewed" {print $1, $9}' "$d/profiles.tsv"
```

## Reading a row

`selection` states conditions, not a command to copy. Other prerequisites still
apply. `outcome` names the operation being classified:

* **Supported** means there is a positive path for that operation. A specified
  fallback, local cancellation or normal termination may be supported even
  though no request, tool call or packet reaches its destination.
* **Rejected** means a guard, parser or package constraint refuses the named
  operation. Denying one tool, attachment or replay need not end the chat.
* **Unreviewed** supplies context, not a support or refusal decision. The rows
  overlap; do not take a Cartesian product or infer refusal from an omission.

`anchors` lists checkout-relative, 1-based inclusive ranges separated by
semicolons. `marker` is literal text in the first range, not necessarily a user
diagnostic. `permission` names the relevant grant, constraint or authentication
context, not every effect. In particular, a delegated decision is not a local
grant. The table does not establish invocation, delivery, device availability,
performance, remote acceptance or release authorization.

* `mac-linux` is the stated CLI OS scope, not evidence for each CPU. `cli`
  denotes the default build (`vertex` enabled; Cargo.toml:89–91). In the
  provider field, `chat` means openai-chat and `responses` openai-responses.
* `sigil` assumes the reviewed Full graph, Full policy and applicable host
  guard unless challenging one. Offline and loopback modes are separate.
  Task protocol assertions do not reroute. A CLI limit above 65536 is rejected;
  configured unlimited is clamped. `no-shell` does not exclude hooks or goal
  tools. Bash is unsandboxed. Project trust is separate from execution consent.
* Release policy covers four native targets; the formula covers three. Review
  is not authorization and checking does not publish. Scripted benchmarks are
  not live inference, and offline inference does not imply offline builds.

**Assumptions** are dependencies, not evidence: `parser` matching CLI or tool
syntax; `terminal`, `desktop`, `audio`, `gpu`, `models` suitable OS, permissions,
hardware and local assets; `store` private storage and reliable locks/identity;
`shell`, `hooks`, `task`, `fixture` trusted inputs and execution environments;
`editor` ACP client and broker; `service`, `google`, `sdk`, `agy` provider
access, ADC, Copilot runtime and delegated agent respectively; `toolchain`,
`containers`, `brew`, `ci`, `apple`, `trust` native prerequisites, isolation,
package manager, hosted provenance, platform checks and independent maintainer
authorization. No assumed service response establishes model truth.

## Local decisions and open outcomes

The checker requires each unresolved question to keep its trust assumptions,
a supported operation and a separate explicit refusal in the same family.
These examples do not settle the entire question.

| Open question | Supported local operation | Local refusal | What remains open |
|---|---|---|---|
| `route.catalog` | `gateway-post` attempts a configured request | `gateway-list-place` rejects a placeholder | Deployment, account and region compatibility |
| `scope.reconnect` | `footer-rebind` retries the listener | `listener-path` refuses a conflicting entry | Overlapping switches and restart delivery |
| `voice.multi` | `multi-map` forwards Cargo features | `cpu-combined` rejects a runtime option | Native linkage with multiple GPU backends |
| `external.permissions` | `delegated-turn` submits after consent | `restricted` refuses delegation | Tool execution, hooks and billing by the agent |

A local error path can be supported: handling a 403 is not a model veto,
and handling agent cancellation is not a native fallback. A ready response
from Scope can precede an inbox refusal. Permission enqueue is not delivery.

## Decisions that look similar but differ

* **Saved Bash access.** A native interactive record can restore a matching
  grant on three TTYs even with `--plain` or `TERM=dumb`. Redirection bypasses
  saved grants, including on reselection. Print is invocation-only. On a
  qualifying launch `--no-bash` attempts revocation; later selections suppress
  restoration without deleting their grants. Persistent `/tools` writes before
  enabling and disables locally before removal. A failed removal can be retried.
  Dismissing the trust prompt exits; choosing No records distrust and continues.
* **Sigil authority.** Ordinary chat ignores saved Bash grants by default;
  explicit revocation still depends on the launch record and streams. Temporary
  terminal-agent toggles do not write native grants. After a chat switch the
  terminal binding can be lost. `!!` omits shared shell context, not all effects.
* **Mixed calls.** With no Bash grant, `native.goal-mixed` handles `get_goal`
  and skips the shell call in the reserved batch. `sigil.goal-mixed` rejects
  the whole batch at goal-only decode before reserve. A bound `WorkspaceGoal`
  agent can accept both kinds, but a stopping preview can skip later Bash even
  with a grant. None of these outcomes determines what a provider billed.
* **Recovery and projection.** `native.context-mix` names a local path, not a
  new replay. A valid matching-generation pending batch can be repaired without
  rerunning tools. Adaptive Copilot then retains current items instead of applying
  another provider's rewrite. Input-size checks still apply. Chat-shaped results
  do not select OpenAI Chat. There is no combined crash/reopen/SDK history here.

## Native checkout and release packaging

`install.windows` is a package constraint, not an observed diagnostic.
The root CLI unconditionally includes `program`, which uses Unix-only
`MetadataExt`. The required `scope-window` library also imports `UnixStream`.
A standard native Windows target lacks these interfaces. This does not cover
WSL or a patched port. `release.voice-member` is a separate archive check:
even on a permitted target, an extra helper is outside the member allowlist.

## Four open questions

| Unreviewed ID | What the narrower rows establish, and where they stop |
| --- | --- |
| `external.permissions` | Picker consent, one-shot decisions, advertised commands and local ACP enqueue checks do not establish which effects the agent requests, performs or bills. |
| `route.catalog` | Gateway routing, discovery, deployment formatting, image substitution and stream-option retry are local operations, not per-deployment compatibility. |
| `scope.reconnect` | Grant checks, alias reuse, relay replacement and retained writes do not guarantee desktop delivery across concurrent switches or restarts. |
| `voice.multi` | Manifest edges, separate lint requests and helper backend options do not establish that a combined native build links or runs. |

Three narrower positive decisions concern local handling, not eventual success:

* `external.interrupt` attempts cancellation but does not wait for confirmation.
* `route.gateway-image-limit` can announce a retry after image removal even
  when no step remains to send it.
* `scope.closed-current` can still attempt an already queued End on the
  current output. Closing the tap does not flush the queue.

For Antigravity, `external.no-id` covers only a prompt deadline refresh. An
absent ID differs from JSON null. For ID-bearing requests, session equality at
processing is not a prompt nonce. A selected `reject_once` differs from
cancellation; a later option does not repair a duplicate first allow ID.
`external.queue-full` refuses enqueue even after a positive choice. Enqueue,
child stdin write, receipt and enforcement are separate.

For gateways, case-sensitive `claude-` takes priority over `gemini-` for
inference. Discovery can still use the shared base. An empty gateway accounts
object masks the session map; an absent one allows fallback. Native model
switching and a Sigil session's Responses check are different decisions.

For Scope, the first matching full alias takes precedence over space. A connected
match refuses a second feed. A disconnected match may resume without changing
tabs; an evicted interval requires an incomplete feed. Without a match, a full
viewer needs an ended slot. `scope.agent-switch` rejects attachment, not the
preceding switch. The terminal checks closure before pairing and again before
replay. It can finish on End without reconnecting; the relay's desktop retry
is a separate path.

For voice, `voice.cuda` and `voice.vulkan` are separate locked Clippy targets
assuming the respective SDK. `voice.multi-map` covers manifest declarations
only. CPU and automatic helper options are runtime selections, not Cargo
features or guarantees that backend initialization succeeds.

## Additional local entry points

* `plan-work` replays numeric scenarios without worker dispatch. Refusing a
  settlement inside replay is not refusing to parse the input. `models` has a
  separate sync/metadata conflict. `check` uses a restricted command and a
  local stream test, neither of which decides provider compatibility.
* The checkout viewer has its own parser before browser or relay admission.
  `benchmark-scope` and `benchmark-sigil-overhead` select different local
  fixtures from the default benchmark. No completed measurement is implied.
* Standalone `mcp add` stores a server specification, not a broker grant
  or a running tool. `trust` and `untrust` record project policy. Excluding
  project roots from `skills` need not prevent listing personal skills.
* Empty interactive `/branch` and `/fork` differ from CLI `--fork` with no
  prior selection. A successful branch constructs a new record; the source
  of route settings need not be the active override.
* For Ctrl-V in a normal native chat, Linux tests a **nonempty** Wayland
  variable. Failed type listing can try the next helper; failure of the
  selected PNG transfer cannot. macOS attempts TIFF only after a successful
  empty PNG capture. Scope's Linux check instead tests display **presence**.
  Explicit `/copy` also tests presence, not nonemptiness; an SSH marker
  selects terminal output even when the value is empty.
  These are local dispatch rules, not a clipboard, display or upload result.
  No Bash grant is needed for the selected key handler; platform helpers are
  external processes, not provider tools. Assume trusted helper resolution,
  staging and responses where specified.
* `update` can return guidance without invoking Cargo. Reaching the signed
  copy branch assumes earlier checks passed, including the license report.
  The root depends on `scope-window`, but the local-manifest allowlist in
  `dist.py` omits it. A source-null package with that distinct manifest is
  refused. Review actual report inputs before inferring archive feasibility.

## Checker and change review

[check_profiles.py](check_profiles.py) declares required IDs and statuses
independently of the TSV. It checks selected Sigil constraints and reserves
`external` controller, `agy` provider and `delegated` permission for exactly
`external.*`, including refusals. `--table` changes only the input table.
The fixed family digests bind all fields and the text of **every** cited range.
The checker never updates pins. Review changed source, anchors, classifications
and required IDs before separately changing the affected constants.

`--probe` expects the exact diagnostic for each of 129 primary mutations,
including both promotions of each open question, altered delegation, and source
changes that leave primary markers intact. It clears mutated source caches and
rechecks the original rows. A separate pin covers the top-level CLI declarations and dispatch
(`src/main.rs:74-627`) and invocation decisions. It does not cover new binaries,
nested commands or uncited callees, or classify every action. These controls do not establish completeness, a Lean proof
or runtime conformance. Review [trust links](assumptions.md) and
[resource links](resources.md) separately when changing profiles.

## Local review tables

The checker reads these three blocks even with `--table` (alternate primary
TSV only). The first two are literal TSV; the third uses spaces. They add
61 negative controls, **not** more profiles, runs or receipts.

### Conditional decisions

`profile-splits-v1` covers 26 reached cuts under the four unreviewed parents.
Read each precondition first. Rules use axis order, `*` for any value, then
`:action`. Omitted facts and `?` range over all completions. The checker
returns an action only if all agree. For example, this returns `unknown`;
adding `pin=a` gives `refuse-changed` and `pin=empty` gives `pin-b-attempt`:

```sh
python3 -B verification/coverage/check_profiles.py --local route.catalog chat-pin source=b
```

```profile-splits-v1
profile	cut	precondition	axes	partition	anchors
voice.multi	features	Declared forwarding on the helper manifest only. m=metal, c=cuda, v=vulkan; each listed letter requests its matching whisper-rs feature in addition to raw-api. Neither target generation nor availability follows.	os=macos,linux mix=mc,mv,cv,mcv	*,mc:request-mc *,mv:request-mv *,cv:request-cv *,mcv:request-mcv	voice/Cargo.toml:22-30;doc-for-agent/voice.md:137-147
voice.multi	source	Workspace include active, deferred callback reached and other CMake operations succeed. changed means hash mismatch OR source name absent from target list. metal tests the actual ggml-metal TARGET, not the requested feature. Replacement selects a private build-tree source only.	whisper=changed,checked metal=absent,changed,checked	changed,*:stop-whisper-review checked,absent:select-whisper-only checked,changed:stop-metal-review checked,checked:select-both-copies	.cargo/config.toml:1-4;voice/native/whisper.cmake:1-48
voice.multi	backend	Conditional on a separately available combined helper reaching isolation Memory.new. CPU flag chooses CPU init, otherwise best; even best may yield CPU. Null fails; a nonnull result is not evidence of device suitability or complete initialization.	result=null,cpu,other	null:refuse-null cpu:set-cpu-threads other:continue-no-cpu-tuning	voice/src/main.rs:155-166;voice/src/engine.rs:21-29;voice/src/isolation/graph.rs:58-79
scope.reconnect	switch	Successful switch reenters selection and old Tap drops. End is offered before close. Stack means both output probes found none around a successful try_lock; End does not mutate the stack. Otherwise final output lookup can be missing or try_send can fail. No second launch auto-open.	link=closed,open stack=yes,no enqueue=missing,error,ok	closed,*,*:skip-end open,yes,*:no-end-then-close open,no,missing:close-no-output open,no,error:close-on-send-error open,no,ok:enqueue-end-then-close	src/console.rs:317-338;src/console.rs:375-391;src/console.rs:875-910;src/coderscope/terminal.rs:39-44;src/coderscope/terminal/link.rs:52-84;src/coderscope/terminal/link.rs:86-110;src/console.rs:523-534
scope.reconnect	wait	Terminal forwarder gets a prefix or queued packet, timeout, or disconnected receiver. Only an error checks closed here. A received packet must still pass remapping, validation and history retention before current output. Timeout while open can reach repair without a packet.	next=packet,timeout,disconnected closed=yes,no	packet,*:probe-output-and-validate timeout,yes:return-closed timeout,no:probe-output-no-packet disconnected,*:return-disconnected-or-closed	src/coderscope/terminal/link.rs:207-245
scope.reconnect	current	Validated retained packet in terminal forwarder; output after exit probe. A write to installed output is attempted even after closure. End always returns here. Non-End repair eligibility is a later cut.	packet=end,data output=present,absent closed=yes,no	end,present,*:attempt-write-then-return end,absent,*:return-no-repair data,present,*:attempt-write-before-repair-check data,absent,*:check-repair	src/coderscope/terminal/link.rs:198-204;src/coderscope/terminal/link.rs:219-248
scope.reconnect	repair	Output absent and retry due, non-End repair check reached. before/after are actual closure loads around pairing; no closure poll inside replay. Failure can follow partial writes. Each attempted pairing reaching loop bottom schedules the next check two seconds later.	before=closed,open pair=err,ok after=closed,open replay=err,ok	closed,*,*,*:return-no-pair open,err,*,*:defer-pair-retry open,ok,closed,*:withhold-replay open,ok,open,err:defer-after-replay-error open,ok,open,ok:install-output	src/coderscope/terminal/link.rs:129-150;src/coderscope/terminal/link.rs:246-263;crates/scope-window/src/packet.rs:187-235
scope.reconnect	pump	Separate relay pump after retaining End and attempting any current write. Under-four means elapsed time below four seconds from pump start at loop test, not from disconnect. A replay step sleeps 350 ms first, with no new launch or terminal-close guard.	output=present,absent age=under-four,expired	present,*:return-end absent,expired:return-end absent,under-four:attempt-desktop-replay	crates/coder-scope/src/live/relay.rs:21-61;crates/coder-scope/src/live/relay.rs:92-133
scope.reconnect	hub	Desktop listener after accept. Handshake admission precedes local inbox enqueue. Full and disconnected differ even after ready; a successful enqueue is not feed selection.	admit=err,ok inbox=full,disconnected,ok	err,*:drop-before-inbox ok,full:drop-keep-listening ok,disconnected:break-listener ok,ok:enqueue-incoming	crates/coder-scope/src/live/terminal.rs:84-110;crates/scope-window/src/hub.rs:166-187
scope.reconnect	slot	Incoming reaches Desktop.connect. First matching full alias wins; space means fewer than 16 slots. Without a match use a free slot before recycling first ended. Start or resume can still fail.	match=connected,disconnected,none space=yes,no ended=yes,no	connected,*,*:drop-busy disconnected,*,*:attempt-resume none,yes,*:attempt-append none,no,yes:attempt-replace none,no,no:drop-full	crates/coder-scope/src/lib.rs:542-588
scope.reconnect	resume	Disconnected matching alias. Arithmetic checks 2*base and offset+through; gap means first exceeds second. Receiver spawn precedes any gap replacement. Fresh is the gap channel result. No identity proof from alias equality.	arithmetic=overflow,ok spawn=err,ok replay=gap,overlap fresh=none,ready	overflow,*,*,*:return-on-overflow ok,err,*,*:return-spawn-failed ok,ok,gap,none:return-no-replacement ok,ok,gap,ready:replace-incomplete ok,ok,overlap,*:resume-skip-overlap	crates/coder-scope/src/lib.rs:560-571;crates/coder-scope/src/live/terminal.rs:28-62;crates/coder-scope/src/live/terminal.rs:114-138
route.catalog	target	Effective API-key gateway, shared base present. Case-sensitive substring tests on selected model (claude- and gemini-); inference reports gateway_target before Route::new fallback for empty normalized bases; discovery selects shared Responses independently of these tests. Separate means a Messages base field is a nonempty string.	operation=list,infer claude=yes,no gemini=yes,no separate=yes,no	list,*,*,*:select-shared-discovery infer,yes,*,yes:select-messages-override infer,yes,*,no:select-messages-strip-v1 infer,no,yes,*:select-shared-chat infer,no,no,*:select-shared-responses	src/config.rs:382-403;src/config.rs:449-462;src/config.rs:480-498;src/config.rs:602-621;src/agent.rs:70-88;src/auth.rs:92-94
route.catalog	address	At check_address on the chosen base, including credential selection on derived discovery route. Literal lower-case placeholders only. Passing this check says nothing about resolution or access.	region=yes,no resource=yes,no project=yes,no	yes,*,*:refuse-region no,yes,*:refuse-resource no,no,yes:refuse-project no,no,no:pass-placeholder-check	src/config.rs:84-95;src/config.rs:490-498;src/transport.rs:284-287
route.catalog	credential	Gateway present, mode api_key, address and store load passed. Key state distinguishes a resolved value, a selected name with missing value, and no selected name. No regional service match with gateway set. Own compares provider default base. This is the credential variant, not server acceptance.	key=resolved,missing,unnamed own=yes,no	resolved,*:select-key missing,*:refuse-no-key unnamed,yes:refuse-no-key unnamed,no:select-no-credential	src/config.rs:499-510;src/config.rs:678-699;src/transport.rs:302-326;src/transport.rs:328-358
route.catalog	deployment	Inference configure_request, first qualifying nonempty prefix, remainder and account string in map iteration order. Map means object including empty. Rewrite trims trailing hyphens on prefix then slash, remainder, at-sign and account; otherwise keep model. Session means the supplied cfg accounts object, not gateway identity.	gateway=map,other gateway-hit=yes,no session-hit=yes,no	map,yes,*:rewrite-gateway map,no,*:keep-model other,*,yes:rewrite-session other,*,no:keep-model	src/config.rs:623-638;src/transport.rs:497-507;src/agent.rs:424-433
route.catalog	transport	Non-summary API-key gateway exchange at header wait, no token refresh. Header receipt is not decode success; timeout is not evidence of nonexecution.	headers=timeout,send-error,response status=2xx,other	timeout,*:return-header-timeout send-error,*:map-send-error response,2xx:attempt-decode response,other:enter-nonsuccess-branch	src/transport.rs:743-766;src/transport.rs:833-866;src/transport.rs:868-889
route.catalog	listing	After shared discovery parsed items. Visible means visibility absent or list. Candidate is field(slug) else field(id); a chosen control-bearing slug is not retried as id. Storage errors do not turn this filter into inference refusal.	visibility=visible,hidden candidate=clean,bad,missing	hidden,*:omit-item visible,clean:include-name visible,bad:omit-item visible,missing:omit-item	src/agent.rs:70-107;src/auth.rs:92-94
route.catalog	chat-options	Controlled main Chat, no extras or summary cap. Streaming supplies options. Unsupported means typed UnsupportedStreamOptions. Omission latches per Transport. Calling again keeps this chat_request pin but starts fresh Recovery; no POST guaranteed.	stream=off,on latched=yes,no first=unsupported,other	off,*,*:send-without-options on,yes,*:send-without-options on,no,unsupported:latch-strip-call-again on,no,other:return-first-result	src/agent.rs:424-449;src/transport.rs:545-570;src/transport.rs:581-604;src/transport.rs:612-641;src/transport.rs:642-664;src/transport.rs:925-947;src/transport.rs:422-427;src/transport.rs:465-471
route.catalog	chat-pin	Non-default Chat gateway, fixed key name, no environment override. Empty at chat_request entry; normalize the prior selection to A on retries and fallback. B is a distinct value. Missing after pin adds change context. Attempt enters attempt(), not necessarily a POST.	pin=empty,a source=a,b,missing	empty,a:pin-a-attempt empty,b:pin-b-attempt empty,missing:refuse-initial a,a:attempt-pinned-a a,b:refuse-changed a,missing:refuse-lost	src/transport.rs:545-570;src/transport.rs:581-604;src/transport.rs:153-160;src/transport.rs:284-326;src/transport.rs:328-350;src/config.rs:678-699;src/auth.rs:62-71;src/transport.rs:612-641;src/transport.rs:642-664
route.catalog	chat-image	Chat normalization reaches an image block. Kept shape is image_url with validated nested URL and no top-level detail/path or nested path. Otherwise use the image_url converter or substitute a text notice.	shape=kept,convert url=some,none	kept,*:keep-block convert,some:project-image convert,none:substitute-text	src/chat.rs:135-169
route.catalog	invalid-image	Native main loop received typed InvalidImage, not arbitrary HTTP status. On 400 prefer restore; treat error at either attempted operation as fatal for this path. A continue discards stream and advances loop, not necessarily a further request.	status=400,other restore=err,yes,no remove=err,yes,no	400,err,*:propagate-restore-error 400,yes,*:continue-restored 400,no,err:propagate-removal-error 400,no,yes:continue-stripped 400,no,no:propagate-image-error other,*,err:propagate-removal-error other,*,yes:continue-stripped other,*,no:propagate-image-error	src/transport.rs:901-924;src/transport.rs:925-947;src/transport.rs:1208-1214;src/agent.rs:1035-1047;src/session.rs:1747-1763;src/session.rs:1764-1798;src/session.rs:1800-1817
external.permissions	event	Parsed session/request_permission at Agent.event. Present id includes JSON null. Owned means matching nonempty session; turn means processing session/prompt, not proof of prompt provenance. No ID means no permission reply, even when an owned event extends a live prompt deadline.	id=absent,present owned=yes,no turn=yes,no	absent,*,*:no-reply present,no,*:cancel-outcome present,yes,no:cancel-outcome present,yes,yes:evaluate-options	src/antigravity.rs:234-248;src/antigravity.rs:275-319
external.permissions	options	Live owned ID-bearing request. Shape requires options array and valid title. For each kind use only the first matching row, then require valid ID unique across all options. Valid titles and IDs are nonempty trimmed strings of at most 256 bytes with no control characters. Missing options of a kind count as invalid. Only allow_once opens a dialog; absent/dismissed is not yes. Persistent options never qualify.	shape=bad,ok allow=invalid,valid reject=invalid,valid choice=yes,other	bad,*,*,*:cancel-outcome ok,valid,*,yes:select-allow-once ok,valid,valid,other:select-reject-once ok,valid,invalid,other:cancel-outcome ok,invalid,valid,*:select-reject-once ok,invalid,invalid,*:cancel-outcome	src/antigravity.rs:80-82;src/antigravity.rs:350-389;src/antigravity.rs:305-319;src/auth.rs:92-94
external.permissions	wire	Permission response serialized including newline. Over means more than 16 MiB. Full and disconnected queues both fail this local send. Success means enqueued only; no wait for the pipe writer.	size=over,within channel=full,disconnected,accepted	over,*:refuse-size within,full:refuse-enqueue within,disconnected:refuse-enqueue within,accepted:return-enqueued	src/antigravity.rs:305-319;src/antigravity/wire.rs:23-25;src/antigravity/wire.rs:43-59;src/antigravity/wire.rs:84-96
external.permissions	writer	Only if this frame is dequeued by the writer. Partial writes can precede either error; a flush is not evidence of agent receipt or enforcement.	write=err,ok flush=err,ok	err,*:break-write-error ok,err:break-flush-error ok,ok:continue-writer	src/antigravity/wire.rs:43-59
external.permissions	prompt	After prompt call returns to Agent.prompt. Failing control check takes precedence over call result, with best-effort cancel. Prompt errors clear active agent, not a native reroute. end_turn is an agent report, not an effects or billing receipt.	control=err,ok result=err,end-turn,cancelled,other	err,*:attempt-cancel-then-error ok,err:propagate-call-error ok,end-turn:accept-end-report ok,cancelled:agent-cancelled-error ok,other:incomplete-error	src/console/antigravity.rs:29-34;src/console/antigravity.rs:156-184;src/antigravity.rs:255-273;src/antigravity/wire.rs:121-133
```

### Ordered edges

`profile-edges-v1` gives 43 local paths across ten joins. `neighbor` is
context, not evidence. Principal guard and consumer come first in their
respective lists. `EDGE_RULES` fixes links, carried fields and ordered paths;
`EDGE_PINS` also binds premises and all excerpts. Assume ordinary setup and
no unrelated interruptions. Antigravity uses the TUI; enqueue is not delivery.

`acp-open`, `acp-refresh` and `return` use supported operations as context,
not as classifications of their branches. ACP `hooks` is a startup call, not
proof of an effect. Feature and authentication hints share -32000; neither
starts a prompt worker. Refresh compares route fields, not credential values.
On return, `consume` stops this input before native dispatch; `continue`
returns control to normal handling without guaranteeing a model switch.

Gateway inference is controlled native HTTP without a summary cap. A/B are
different selected values under one name, no environment override. HTTP
outcomes and retry admission are premises. GET/POST denote local attempts.

* An ordinary 503 retry keeps both the pin and recovery state.
* A typed options refusal with options present latches omission and strips
  the field. The second Chat send gets fresh recovery, **not** a fresh pin.
  Changed or missing selection stops before POST, including image replay.
* A later `chat_request` starts unpinned even on the same Transport. The
  omission latch survives. Neither selection nor dispatch proves entitlement.

```profile-edges-v1
edge	parent	neighbor	carry	guard	consumer	conditions	paths
consent	external.permissions	external.agy	model,revision	src/console/antigravity.rs:24-68;src/antigravity.rs:80-91	src/console/antigravity.rs:70-83;src/antigravity.rs:134-164;src/antigravity.rs:201-231;src/antigravity/wire.rs:34-42;src/console.rs:487-494	Matching picker text, unrestricted, initially fresh, no active agent, explicit yes. Staleness sampled after consent or after successful open including session/new and selection. No installation or Bash clear on either refusal.	before:yes>stale>no-open after:yes>fresh>open>stale>no-install stable:yes>fresh>open>fresh>install>clear-bash
phase	external.permissions	external.permission-repeat	session,phase,id,option	src/antigravity.rs:305-319;src/antigravity.rs:234-248;src/antigravity.rs:275-289;src/antigravity/wire.rs:98-118	src/antigravity.rs:350-389;src/antigravity.rs:80-82;src/auth.rs:92-94;src/antigravity/wire.rs:84-96	Parsed session/request_permission, valid title and unique allow_once and reject_once, successful sends echo present ID. Owned except foreign. Drain is processed by prepare; other cases during prompt. Repeat same ID, explicit yes then no. Missing is absent, not null. Phase is processing context, not origin.	drain:prepare>cancel>enqueue foreign:prompt>cancel>enqueue repeat:prompt>ask>allow>enqueue>ask>deny>enqueue missing:prompt>no-reply>extend-deadline
pressure	external.permissions	external.queue-full	id,decision,capacity,control	src/antigravity/wire.rs:84-96;src/antigravity/wire.rs:23-25;src/antigravity/wire.rs:43-59;src/antigravity.rs:305-319;src/antigravity.rs:350-389	src/console/antigravity.rs:178-184;src/antigravity.rs:255-289;src/console.rs:487-494;src/antigravity.rs:80-82	Owned valid prompt offer, selected allow_once, within frame bound, connected writer paused before next dequeue after prompt flush. Seven or eight queued reject-only replies; control passes on full except stop (fails at prompt exit). Lost extends seven: writer resumes then fails writing or flushing this frame. No native fallback on prompt error.	seven:allow>enqueue eight:allow>full>error>clear-agent>consume-input stop:allow>full>try-cancel>interrupted>clear-agent>consume-input lost:allow>enqueue>dequeue>writer-error>exit-writer
discovery	route.catalog	route.gateway-list	base,scope,items	src/agent.rs:70-94;src/config.rs:602-621;src/transport.rs:250-282;src/transport.rs:284-326;src/auth.rs:62-71;src/transport.rs:572-604;src/transport.rs:612-620;src/transport.rs:666-702;src/transport.rs:743-766;src/transport.rs:812-830;src/transport.rs:951-975	src/agent.rs:95-107;src/catalog.rs:213-229;src/agent.rs:51-68	Gateway with lowercase claude- marker and separate Messages base, named credential. Successful shared listing returns one visible clean ID. Compare scope at entry and after fetch, including changed saved credential without environment override. Cache call can fail without suppressing listing.	equal:get-shared>same>cache-ok>list changed:get-shared>different>skip-cache>list error:get-shared>same>cache-error>warn>list
deployment	route.catalog	route.gateway-post	model,base,accounts,deployment,header	src/config.rs:623-638;src/config.rs:383-403;src/config.rs:578-588;src/config.rs:602-621;src/transport.rs:497-507;src/config.rs:84-95;src/transport.rs:284-326	src/agent.rs:564-590;src/agent.rs:261-294;src/agent.rs:527-535;src/transport.rs:572-604;src/transport.rs:612-631;src/transport.rs:684-702;src/transport.rs:743-766;src/transport.rs:812-830;src/transport.rs:833-855;src/agent.rs:70-88	Effective gateway model gw-gemini-claude-x with concrete separate Messages base and resolved named credential. Inference: effective session map with only gw- to team, gateway accounts empty object or absent. Raw keeps configured name, alias is gw/gemini-claude-x@team. Separate list case: shared base contains literal {region}, derived credentials reach address guard.	empty:messages>raw>api-header>post-messages absent:messages>alias>api-header>post-messages placeholder:shared>reject-address>no-get
identity	route.catalog	route.gateway-stream	chat-call,credential,options,pin,recovery	src/transport.rs:545-570;src/transport.rs:612-641;src/transport.rs:642-664;src/transport.rs:901-931;src/transport.rs:422-427;src/transport.rs:465-471;src/agent.rs:278-281;src/agent.rs:424-449	src/transport.rs:581-604;src/transport.rs:572-579;src/transport.rs:153-160;src/transport.rs:284-326;src/transport.rs:328-350;src/config.rs:678-699;src/auth.rs:62-71;src/transport.rs:666-703;src/transport.rs:743-766;src/transport.rs:812-830;src/transport.rs:833-866;src/transport.rs:868-889	Streaming Chat, options initially present. Retry and fallback reselect B after A; missing loses A before fallback. Stable keeps A through admitted 503 retries on each body. Later starts a distinct call on the same Transport with omission latched and B selected.	retry:pin-a>post-a>retry-503>same-recovery>select-b>changed>no-second-post fallback:pin-a>post-a>options-400>latch>strip>fresh-recovery>keep-pin-a>select-b>refuse-change>no-second-post missing:pin-a>post-a>options-400>latch>strip>fresh-recovery>keep-pin-a>missing-name-value>changed-error>no-second-post stable:pin-a>post-a>retry-503>same-recovery>select-a>post-a>options-400>latch>strip>fresh-recovery>keep-pin-a>select-a>post-a>retry-503>same-recovery>select-a>post-a later:new-chat>empty-pin>latched>strip>fresh-recovery>select-b>pin-b>post-b
image	route.catalog	route.gateway-image-limit	stream,options,image,status,step,credential,pin,recovery	src/transport.rs:925-947;src/agent/options.rs:5-27;src/agent.rs:424-449;src/transport.rs:545-570;src/transport.rs:120-151;src/chat.rs:143-169;src/transport.rs:497-507;src/transport.rs:901-924;src/agent.rs:278-281;src/transport.rs:581-604;src/transport.rs:153-160;src/transport.rs:284-326;src/auth.rs:62-71;src/transport.rs:612-641;src/transport.rs:642-664;src/transport.rs:666-693;src/transport.rs:743-766;src/transport.rs:812-830;src/transport.rs:833-866;src/transport.rs:868-889;src/transport.rs:1208-1214	src/agent.rs:1035-1047;src/agent.rs:1075-1076;src/agent.rs:875-878;src/agent.rs:903-905;src/agent.rs:941-964;src/agent.rs:1163-1166;src/session.rs:1747-1763;src/session.rs:1764-1798	Final native streaming step, no omission latched, one removable user image retained. Parseable 400 names stream_options and invalid_image. Default reselects A, then typed 422 InvalidImage; removal and save succeed. Changed selects B instead. Override sets request_extra.stream=false.	default:pin-a>post-image-options>options-400>latch>strip>fresh-recovery>keep-pin-a>select-a>post-image>image-422>remove>save>discard>turn-limit changed:pin-a>post-image-options>options-400>latch>strip>fresh-recovery>keep-pin-a>select-b>no-second-post>propagate override:buffer>strip>pin-a>post-image>options-400>propagate
acp-open	editor.agent	route.vertex-off	controller,bash-source,bash,descriptors,opt-in,route,binding,prompt,vertex,adc	src/acp.rs:142-187;src/main.rs:147-152;src/main.rs:220-233;src/invocation.rs:12-29;src/main.rs:445-484;src/main.rs:567-584;src/mcp/editor.rs:46-62;src/program.rs:231-246;src/config.rs:525-559;src/program.rs:143-163;src/program.rs:378-391;src/acp.rs:69-69	src/acp.rs:285-326;src/acp.rs:188-224;src/acp.rs:225-245;src/acp.rs:246-275;src/acp.rs:379-402;src/acp/content.rs:88-94;src/session.rs:789-793;src/history.rs:390-402;src/history.rs:300-318;src/mcp/editor.rs:118-155;src/mcp/editor.rs:156-178;src/session.rs:883-897;src/transport.rs:162-176;src/transport.rs:235-241;src/sdk/google.rs:60-73;Cargo.toml:89-91	Launch: acp --program with --allow-bash before acp (root) or after (sub). Open: fresh Full direct Google Chat, valid nonempty servers except bad (sse). Sigil agent has Bash; only opt enables editor MCP. Native prompt: unchanged route, valid text except empty (no blocks). Vertex absent except adc (missing credential file).	root:chat>parsed>grant-mismatch sub:chat>parser-conflict bad:sigil>invalid-descriptor>invalid-32602 deny:sigil>valid>no-opt-in>invalid-32602 opt:sigil>valid>opt-in>chat-route>invalid-32602>no-lease off:native>valid>lease>bash-off>empty-binding>hooks>opened>parse>feature-32000>no-worker empty:native>valid>lease>bash-on>broker>publish>hooks>opened>invalid-32602>no-preflight on:native>valid>lease>bash-on>broker>publish>hooks>opened>parse>feature-32000>no-worker adc:native>valid>lease>bash-on>broker>publish>hooks>opened>parse>auth-32000>no-worker
acp-refresh	editor.native	native.gateway-switch	controller,session,model,protocol,base,key-name,mode,gateway	src/acp.rs:285-301;src/acp.rs:111-139;src/history.rs:300-318;src/history.rs:390-402;src/session.rs:516-524;src/program.rs:296-310;src/program.rs:378-391;src/program.rs:143-163;src/acp.rs:69-69	src/config.rs:578-600;src/config.rs:392-403;src/acp.rs:302-326	Idle ACP, Bash off, empty registrations, valid text, same session and cwd, Full. Originally Responses gateway. Both model (native) and sigil (ACP chat program) reload gemini-pro with the derived Chat route on that gateway. Endpoint or key-name changes instead keep Responses.	model:native>reload>profile>recompute-chat>match>parse>check-credentials sigil:sigil>reload>invalid-32602>no-refresh endpoint:native>reload>profile>base-mismatch>reopen-32000 key:native>reload>profile>key-name-mismatch>reopen-32000
return	external.agy	native.grant	target,revision,consent,parked-agent,control	src/console/antigravity.rs:85-116;src/setup/models.rs:56-64;src/console/antigravity.rs:70-83	src/console/antigravity.rs:117-125;src/console.rs:487-494;src/control.rs:240-279;src/console.rs:955-968	Active Antigravity, native picker target. Stale means revision fails validation. Keep includes dismissal. On successful preparation restore the parked record bit before resuming normal input handling, not necessarily switching connections.	early:stale>consume keep:valid>keep>consume late:valid>leave>stale>consume off:valid>leave>valid>configure>clear-agent>bash-off>replay>continue on:valid>leave>valid>configure>clear-agent>bash-on>replay>continue
```

### Standalone Sigil selectors

`task-selectors-v1` partitions six reached cuts independently (38 rules,
254 cells). `*` means any value; `|` separates alternatives. Assume a
reviewed graph when supplied and no unrelated errors. Columns after the cut:

* **selector**: graph present, assertion (`default` absent, `chat` openai-chat,
  `messages` anthropic, `other` unsupported including explicit Responses).
  No Bash flags here. Remaining cuts assume graph and recognized or absent pin.
* **launch**: Bash flag position (root before subcommand, task after), CLI
  turns (fit 1–65536), CLI context. Parser conflict precedes folded grant.
* **route**: assertion, resolved provider, gateway (direct means null), mode
  (`other` outside auto/api_key/none). After lock and route construction;
  abstract tuples may be unreachable. Assertions check, never reroute.
* **policy**: surviving CLI context, task context (full includes missing or
  null). `open-next` is not proof the session opened.
* **limit**: surviving CLI turns, configured turns after open. Zero refusal
  precedes hooks and input publication. Clamp applies if `run_turn` is reached.
* **grant**: assertion, task present, ACP present, interactive, record agent,
  control Bash. After route and Full recheck, `no-tools` means successful
  `ToolGrant::Denied`, not rejection of the turn or a limit on hook effects.

```task-selectors-v1
selector no default native-selector
selector no chat|messages|other parser-refusal
selector yes other parser-refusal
selector yes default|chat|messages reviewed-selector
launch task|both * * parser-bash
launch root * * grant-mismatch
launch off high * cli-cap
launch off absent|fit other cli-policy
launch off absent|fit inherit|full continue
route default responses * * chat-authority
route default chat|messages|copilot * * require-responses
route chat responses|messages|copilot * * mismatch
route messages responses|chat|copilot * * mismatch
route chat chat gateway * require-direct
route messages messages gateway * require-direct
route chat chat direct other require-mode
route messages messages direct other require-mode
route chat chat direct auto|api_key|none task-authority
route messages messages direct auto|api_key|none task-authority
policy full * open-next
policy inherit full open-next
policy inherit other require-full
policy inherit invalid invalid-policy
limit fit * cli-value
limit absent missing default-1000
limit absent null|high clamp-65536
limit absent zero refuse-zero
limit absent fit configured-value
limit absent invalid invalid-limit
grant default * * * yes * record-bash
grant default * * * no yes control-bash
grant default * * * no no no-tools
grant chat|messages no * * * * wrong-host
grant chat|messages yes yes * * * wrong-host
grant chat|messages yes no yes * * wrong-host
grant chat|messages yes no no yes * record-bash
grant chat|messages yes no no no yes control-bash
grant chat|messages yes no no no no no-tools
```
