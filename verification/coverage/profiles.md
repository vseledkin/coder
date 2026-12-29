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
preceding switch. For relay replacement, check closure before pairing and again before
replay. It can finish on End without reconnecting; the relay's desktop retry
is a separate path.

For voice, `voice.cuda` and `voice.vulkan` are separate locked Clippy targets
assuming the respective SDK. `voice.multi-map` covers manifest declarations
only. CPU and automatic helper options are runtime selections, not Cargo
features or guarantees that backend initialization succeeds.

For `voice.multi`, `--all-features` depends on package selection. The helper
has no default GPU feature, but selecting all its features requests all three.
The project include requires CMake 3.19 on first entry. Its deferred check
replaces the Whisper source **before** checking for a `ggml-metal` target.
A Metal source refusal can therefore follow a Whisper copy. No such target
means skip that check, not reject a Metal request. The hook does not decide
CUDA or Vulkan compatibility. Even a nonnull runtime backend can fail later
allocation checks. None of these decisions settles combined native linkage.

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
106 negative controls, **not** more profiles, runs or receipts.

### Conditional decisions

`profile-splits-v1` covers 51 reached cuts under the four unreviewed parents.
Read each precondition first. Rules use axis order, `*` for any value, then
`:action`. Omitted facts and `?` range over all completions. The checker
returns an action only if all agree. For example, this returns `unknown`;
adding `pin=a` gives `refuse-changed` and `pin=empty` gives `pin-b-attempt`:

```sh
python3 -B verification/coverage/check_profiles.py --local route.catalog chat-pin source=b
```

For `scope.reconnect`, use only facts at the named cut. A conditional
branch does not establish a reachable launch, a fault, or eventual delivery.
For example, `replay-read packet=totals` is unknown without `skip`: a
positive skip ignores the snapshot without decrementing the visit count.
The count comes from publication, which continues while display is paused.

```profile-splits-v1
profile	cut	precondition	axes	partition	anchors
voice.multi	all-features	One --all-features invocation at the workspace root. Default is unqualified, helper selects -p coder-voice, workspace includes all members, excluded is check-lint's --workspace --exclude coder-voice Clippy step only. Requests, not resolved targets.	packages=default,helper,workspace,excluded	default:root-only helper:request-mcv workspace:request-mcv excluded:omit-helper	Cargo.toml:1-4;Cargo.toml:89-91;voice/Cargo.toml:24-32;Makefile:191-206
voice.multi	features	Declared forwarding on the helper manifest only. m=metal, c=cuda, v=vulkan; each listed letter requests its matching whisper-rs feature in addition to raw-api. Neither target generation nor availability follows.	os=macos,linux mix=mc,mv,cv,mcv	*,mc:request-mc *,mv:request-mv *,cv:request-cv *,mcv:request-mcv	voice/Cargo.toml:24-32;doc-for-agent/voice.md:143-153
voice.multi	hook	Local whisper.cpp project include only. Absent means known not invoked; repeat means the global include guard returned. First reaches cmake_minimum_required; older is below 3.19. Assume no unrelated configure error. Deferral is not execution.	entry=absent,repeat,first cmake=older,meets	absent,*:no-hook-decision repeat,*:skip-repeat first,older:stop-minimum first,meets:defer-source-check	.cargo/config.toml:1-4;voice/native/whisper.cmake:1-48;doc-for-human/getting-started.md:27-32;doc-for-agent/voice.md:143-153
voice.multi	source	Workspace include active, deferred callback reached and other CMake operations succeed. changed means hash mismatch OR source name absent from target list. metal tests the actual ggml-metal TARGET, not the requested feature. Replacement selects a private build-tree source only.	whisper=changed,checked metal=absent,changed,checked	changed,*:stop-whisper-review checked,absent:select-whisper-only checked,changed:stop-metal-review checked,checked:select-both-copies	.cargo/config.toml:1-4;voice/native/whisper.cmake:1-48
voice.multi	backend	Conditional on a separately available combined helper reaching isolation Memory.new. CPU flag chooses CPU init, otherwise best; even best may yield CPU. Null fails; a nonnull result is not evidence of device suitability or complete initialization.	result=null,cpu,other	null:refuse-null cpu:set-cpu-threads other:continue-no-cpu-tuning	voice/src/main.rs:168-179;voice/src/engine.rs:35-43;voice/src/isolation/graph.rs:58-79
voice.multi	allocation	Existing mixed helper serve, valid models, parsed weights and nonnull isolation backend. Meta checks both arenas and allocator together, buffer holds weights, scratch is graph allocation. Assume other steps succeed. First failed check attempts fatal Error before Ready, not checksum repair or CPU retry.	meta=fail,ok buffer=fail,ok scratch=fail,ok	fail,*,*:fatal-meta ok,fail,*:fatal-buffer ok,ok,fail:fatal-scratch ok,ok,ok:graph-allocated	voice/src/isolation/graph.rs:58-95;voice/src/isolation/graph.rs:124-166;voice/src/isolation.rs:107-123;voice/src/main.rs:332-345;voice/src/main.rs:389-393
scope.reconnect	selection	Reviewed terminal with old tap. Switch command result at slash dispatch; for changed assume successful graph reselection and Bash resolution. Includes successful connection change even with same session ID. Ordinary refusal need not undo prior effects. Changed clears the tap and requests clearing the screen handle before session.set_bash. SwitchFailed exits instead of reselecting.	result=refused,stay,fatal,changed	refused:warn-no-loop-reset stay:no-loop-reset fatal:exit-no-reselection changed:attenuate-drop-request-clear	src/console.rs:584-607;src/console.rs:855-879;src/console.rs:988-1023;src/console.rs:1068-1095;src/console.rs:1217-1220;src/console.rs:317-341;src/terminal.rs:137-146;src/terminal.rs:1129-1134;src/console.rs:379-391;src/program.rs:187-225
scope.reconnect	switch	Successful switch reenters selection and old Tap drops. End is offered before close. Stack means both output probes found none around a successful try_lock; End does not mutate the stack. Otherwise final output lookup can be missing or try_send can fail. No second launch auto-open.	link=closed,open stack=yes,no enqueue=missing,error,ok	closed,*,*:skip-end open,yes,*:no-end-then-close open,no,missing:close-no-output open,no,error:close-on-send-error open,no,ok:enqueue-end-then-close	src/console.rs:317-338;src/console.rs:375-391;src/console.rs:988-1023;src/coderscope/terminal.rs:39-44;src/coderscope/terminal/link.rs:52-84;src/coderscope/terminal/link.rs:86-110;src/console.rs:584-607
scope.reconnect	eligibility	Boolean arguments at the prepare gate, not evaluation order. Other eligibility checks (reviewed local interactive terminal, no hooks and not disabled) summarized by gate. Grant is check_session outcome before optional goal augmentation. Launch pins original CLI Bash, not current tools.	gate=fail,pass launch=chat,bash bound=no,yes grant=err,denied,workspace	fail,*,*,*:no-prepare pass,chat,no,denied:prepare-tap pass,chat,no,err:no-prepare pass,chat,no,workspace:no-prepare pass,chat,yes,*:no-prepare pass,bash,no,*:no-prepare pass,bash,yes,err:no-prepare pass,bash,yes,denied:prepare-tap pass,bash,yes,workspace:prepare-tap	src/coderscope/terminal.rs:215-247;src/coderscope/terminal.rs:46-54;crates/scope-window/src/pair.rs:46-54;src/program.rs:395-429;src/program.rs:430-457;src/program.rs:187-233
scope.reconnect	prepare	At prepare after computing eligibility (enabled, reviewed, local, grant matches, no hooks). Gate failure does not itself drop an old tap. Other and same are open taps by session ID. Successful preparation gives a weak request, not an open. A later turn filter is independent.	eligible=no,yes tap=none,closed,other,same	no,*:refuse-before-replace yes,none:create-request yes,closed:replace-create-request yes,other:replace-create-request yes,same:reuse-request	src/coderscope/terminal.rs:215-247;src/coderscope/terminal.rs:248-267;src/coderscope/terminal.rs:46-75;crates/scope-window/src/pair.rs:46-54;src/coderscope/terminal/link.rs:38-51;src/console.rs:760-779;src/agent/loopback.rs:988-1011
scope.reconnect	request	Request.open samples upgrade, closure and hook absence before looking up output. Installed output requests viewer open; success prints the alias low word, not a relay replacement. Missing proceeds to fresh setup, which can still fail.	weak=gone,live closed=yes,no hooks=unsafe,clear output=set,unset	gone,*,*,*:ended live,yes,*,*:unavailable live,no,unsafe,*:unavailable live,no,clear,set:request-viewer live,no,clear,unset:begin-pair-setup	src/terminal.rs:886-903;src/console.rs:940-950;src/coderscope/terminal/link.rs:114-150;src/coderscope/terminal.rs:211-213;src/coderscope.rs:134-154
scope.reconnect	child	Relay child after address setup and pair connect. Restore short-circuits focus and launch. Fresh focus miss requires window spawn and reaper setup before reading the alias; terminal may already have written it. No desktop readiness inferred.	mode=restore,fresh focus=err,hit,miss setup=launch-error,reaper-error,ok	restore,*,*:read-alias fresh,err,*:stop-focus fresh,hit,*:read-alias fresh,miss,launch-error:stop-launch fresh,miss,reaper-error:window-before-error fresh,miss,ok:read-alias-after-launch	crates/coder-scope/src/live/relay.rs:84-133;crates/scope-window/src/pair.rs:107-119
scope.reconnect	pair-finish	After terminal launches a child. On failure inside the accept loop attempt a kill, then reaper spawn; successful alias write precedes reaper spawn and final socket configuration. Failure after writing the alias does not revoke that write.	result=err,alias-sent reaper=err,ok socket=err,ok	err,err,*:kill-attempt-reaper-error err,ok,*:kill-attempt-pair-error alias-sent,err,*:alias-before-reaper-error alias-sent,ok,err:alias-before-socket-error alias-sent,ok,ok:return-relay	src/coderscope/terminal.rs:149-194;src/coderscope/terminal.rs:195-209;crates/scope-window/src/pair.rs:86-101
scope.reconnect	install	Fresh open at pair(None). After pair success recheck closure and hooks. Output set is one-shot and precedes stack take and worker spawn; a later error does not remove the sender. Branches are code guards, not evidence of competing openers or poisoned locks.	pair=error,ok eligible=no,yes publish=taken,fresh setup=lock-error,spawn-error,ok	error,*,*,*:pair-error ok,no,*,*:refuse-after-pair ok,yes,taken,*:duplicate-output ok,yes,fresh,lock-error:published-no-stack ok,yes,fresh,spawn-error:published-stack-taken ok,yes,fresh,ok:worker-started	src/coderscope/terminal/link.rs:129-160;src/coderscope/terminal/link.rs:86-111;src/coderscope/terminal.rs:164-208
scope.reconnect	wait	Terminal forwarder gets a prefix or queued packet, timeout, or disconnected receiver. Only an error checks closed here. A received packet must still pass remapping, validation and history retention before current output. Timeout while open can reach repair without a packet.	next=packet,timeout,disconnected closed=yes,no	packet,*:probe-output-and-validate timeout,yes:return-closed timeout,no:probe-output-no-packet disconnected,*:return-disconnected-or-closed	src/coderscope/terminal/link.rs:207-245
scope.reconnect	exit	Forwarder with installed relay after wait. Only a received notice clears output here, not disconnection of the notice channel. Continue processing the packet or timeout independently.	notice=received,empty,disconnected	received:clear-current empty:keep-current disconnected:keep-current	src/coderscope/terminal/link.rs:219-245;src/coderscope/terminal.rs:195-208
scope.reconnect	forward	Forwarder after wait permits progress, before packet checks. After the exit probe; next names the first failure or successful result. Failure at mapping, stream validation or history push terminates worker before writing this packet; worker exit latches close.	next=timeout,map-error,invalid,retain-error,retained	timeout:check-retry map-error:stop-map invalid:stop-invalid retain-error:stop-retain retained:reach-current	src/coderscope/terminal/link.rs:219-245;src/coderscope/terminal/link.rs:171-196;src/coderscope/terminal/link.rs:103-109;crates/scope-window/src/packet.rs:157-185;crates/scope-window/src/packet.rs:217-235
scope.reconnect	retention	One History.push at either hop, initially at most 2048 packets, validated stream. Size after append. Front on overflow is idle totals, a complete root group, or an overlong open group. Each removed Running advances base, including children. Failed trim can already have removed records. No reachability claim for overlong groups on the reviewed graph.	size=fit,over front=totals,root,open	fit,*:retain-same-base over,totals:evict-snapshot-same-base over,root:evict-through-root-advance-base over,open:drain-then-error	crates/scope-window/src/packet.rs:187-236;crates/scope-window/src/dispatch.rs:113-146;crates/scope-window/src/dispatch.rs:148-164;src/coderscope/terminal/link.rs:233-251;crates/coder-scope/src/live/relay.rs:36-55
scope.reconnect	current	Validated retained packet in terminal forwarder; output after exit probe. A write to installed output is attempted even after closure. End always returns here. Non-End repair eligibility is a later cut.	packet=end,data output=present,absent closed=yes,no	end,present,*:attempt-write-then-return end,absent,*:return-no-repair data,present,*:attempt-write-before-repair-check data,absent,*:check-repair	src/coderscope/terminal/link.rs:198-204;src/coderscope/terminal/link.rs:219-248
scope.reconnect	retry	At terminal loop tail after timeout or non-End, output state includes exit probe and current write failure. No closure load at this cut unless replacement is due. Prior successful replay also advanced retry time.	output=set,none due=yes,no	set,*:loop none,no:loop none,yes:check-before-pair	src/coderscope/terminal/link.rs:219-262
scope.reconnect	repair	Output absent and retry due, non-End repair check reached. before/after are actual closure loads around pairing; no closure poll inside replay. Failure can follow partial writes. Each attempted pairing reaching loop bottom schedules the next check two seconds later.	before=closed,open pair=err,ok after=closed,open replay=err,ok	closed,*,*,*:return-no-pair open,err,*,*:defer-pair-retry open,ok,closed,*:withhold-replay open,ok,open,err:defer-after-replay-error open,ok,open,ok:install-output	src/coderscope/terminal/link.rs:129-150;src/coderscope/terminal/link.rs:246-263;crates/scope-window/src/packet.rs:187-235
scope.reconnect	relay-read	Paired relay reader after alias acceptance. Read failure includes truncation. Decode and validate before blocking queue send. Stop drops sender, not necessarily an empty queue. End stops even on successful send.	record=read-error,invalid,data,end send=gone,ok	read-error,*:drop-sender invalid,*:drop-sender data,gone:stop-receiver-gone data,ok:enqueue-continue end,gone:stop-receiver-gone end,ok:enqueue-end-stop	crates/coder-scope/src/live/relay.rs:110-133;crates/scope-window/src/packet.rs:108-135;crates/scope-window/src/packet.rs:147-185
scope.reconnect	relay-connect	Pump top, before receiving even a queued End or channel disconnect. On attempt, retry is reset from completion. A failed suffix write can follow earlier writes; timeout setup follows all writes. No terminal closure check.	output=set,none due=yes,no replay=handshake-error,write-error,timeout-error,ok	set,*,*:receive-current none,no,*:receive-detached none,yes,handshake-error:receive-detached-after-handshake-error none,yes,write-error:receive-detached-after-ready none,yes,timeout-error:receive-detached-after-writes none,yes,ok:receive-attached	crates/coder-scope/src/live/relay.rs:21-46;crates/scope-window/src/hub.rs:147-162;crates/scope-window/src/packet.rs:197-215
scope.reconnect	relay-next	Pump receive result after any top replay. Retention failure stops before current write. For data or End, output means absent or result of attempted send. Detached End reaches pump age guard, not normal top retry.	next=gone,timeout,retain-error,data,end output=absent,failed,written	gone,*:unexpected-eof timeout,*:probe-if-present retain-error,*:exit-before-write data,absent:loop-detached data,failed:detach-loop data,written:loop-attached end,absent:check-end-age end,failed:detach-check-end-age end,written:finish-end	crates/coder-scope/src/live/relay.rs:36-77;crates/scope-window/src/packet.rs:217-235
scope.reconnect	probe	Pump timeout with output. One-byte read result; Interrupted is among other errors. Only timed out or would block preserves output. No retry timer reset on detach.	read=byte,eof,timeout,would-block,other-error	byte:detach eof:detach timeout:keep would-block:keep other-error:detach	crates/coder-scope/src/live/relay.rs:40-46;crates/coder-scope/src/live/relay.rs:64-77
scope.reconnect	pump	Separate relay pump after retaining End and attempting any current write. Under-four means elapsed time below four seconds from pump start at loop test, not from disconnect. A replay step sleeps 350 ms first, with no new launch or terminal-close guard.	output=present,absent age=under-four,expired	present,*:return-end absent,expired:return-end absent,under-four:attempt-desktop-replay	crates/coder-scope/src/live/relay.rs:21-61;crates/coder-scope/src/live/relay.rs:92-133
scope.reconnect	admission	Accepted desktop stream after first peer, magic, revision and challenge reads. Response is home binding and challenge echo. Zero alias is tested only after both u64 reads. Final setup includes peer recheck, timeout removal and ready write; any I/O failure may leave partial bytes.	response=err,ok fields=short,zero,nonzero final=err,ok	err,*,*:drop-response-error ok,short,*:drop-after-echo ok,zero,*:reject-zero-after-echo ok,nonzero,err:drop-final-error ok,nonzero,ok:ready-before-inbox	crates/scope-window/src/hub.rs:168-187;crates/coder-scope/src/live/terminal.rs:84-110
scope.reconnect	hub	Desktop listener after accept. Handshake admission precedes local inbox enqueue. Full and disconnected differ even after ready; a successful enqueue is not feed selection.	admit=err,ok inbox=full,disconnected,ok	err,*:drop-before-inbox ok,full:drop-keep-listening ok,disconnected:break-listener ok,ok:enqueue-incoming	crates/coder-scope/src/live/terminal.rs:84-110;crates/scope-window/src/hub.rs:166-187
scope.reconnect	inbox	With a browser, one Browser.incoming per draw before polling any feed. Only a disconnected receiver here initiates a rebind, not missing inbox or empty queue. A dequeued stream faces slot selection against previously polled flags.	state=missing,empty,disconnected,item	missing:no-automatic-bind empty:no-automatic-bind disconnected:attempt-rebind item:slot-before-poll	crates/coder-scope/src/browser.rs:79-93;crates/coder-scope/src/lib.rs:560-600
scope.reconnect	rebind	Browser.reconnect, including manual retry. Attempt listen before assigning the optional result. Failure also replaces prior inbox with None. Old queued streams can be lost; established feeds have separate receivers. Setup includes bind, nonblocking mode and thread spawn. Entry error means metadata lookup failed, including absence.	lease=address-error,wrong,ok entry=unsafe,owned,error unlink=fail,ok setup=fail,ok	address-error,*,*,*:clear-on-address-error wrong,*,*,*:clear-on-lease-mismatch ok,unsafe,*,*:clear-without-unlink ok,owned,fail,*:clear-on-unlink-error ok,owned,ok,fail:clear-after-unlink ok,owned,ok,ok:replace-after-unlink ok,error,*,fail:clear-after-bind-attempt ok,error,*,ok:replace-without-unlink	crates/coder-scope/src/browser.rs:89-93;crates/coder-scope/src/live/terminal.rs:64-112;crates/scope-window/src/hub.rs:96-123;crates/scope-window/src/hub.rs:125-141
scope.reconnect	slot	Incoming reaches Desktop.connect. First matching full alias wins; space means fewer than 16 slots. Without a match use a free slot before recycling first ended. Start or resume can still fail.	match=connected,disconnected,none space=yes,no ended=yes,no	connected,*,*:drop-busy disconnected,*,*:attempt-resume none,yes,*:attempt-append none,no,yes:attempt-replace none,no,no:drop-full	crates/coder-scope/src/lib.rs:542-588
scope.reconnect	resume	Disconnected matching alias. Arithmetic checks 2*base and offset+through; gap means first exceeds second. Receiver spawn precedes any gap replacement. Fresh is the gap channel result. No identity proof from alias equality.	arithmetic=overflow,ok spawn=err,ok replay=gap,overlap fresh=none,ready	overflow,*,*,*:return-on-overflow ok,err,*,*:return-spawn-failed ok,ok,gap,none:return-no-replacement ok,ok,gap,ready:replace-incomplete ok,ok,overlap,*:resume-skip-overlap	crates/coder-scope/src/lib.rs:560-571;crates/coder-scope/src/live/terminal.rs:28-62;crates/coder-scope/src/live/terminal.rs:114-138
scope.reconnect	fresh	New slot already chosen (append or recycle), not matching resume. First channel initializes offset and through to zero. Incoming.start calls resume on the fresh feed, so even first contact with positive nonoverflowing base needs a second channel after spawning the receiver. Failure does not replace or select a slot.	channel=err,ok base=overflow,zero,positive spawn=err,ok gap=err,ok	err,*,*,*:no-feed ok,overflow,*,*:no-feed-overflow ok,zero,err,*:no-feed-spawn ok,zero,ok,*:select-new ok,positive,err,*:no-feed-spawn ok,positive,ok,err:spawn-before-gap-failure ok,positive,ok,ok:select-new-incomplete	crates/coder-scope/src/lib.rs:560-588;crates/coder-scope/src/live/terminal.rs:28-62;crates/coder-scope/src/live.rs:218-248;crates/coder-observe/src/producer.rs:97-110
scope.reconnect	replay-read	Desktop receiver at one read. Short read, decode or validator error stops even during overlap. Skip is measured in published visits, not totals, elapsed time or displayed cursor. Offer means blocking send attempt; loss of receiver stops. End terminates the reader.	skip=positive,zero packet=read-error,invalid,visit,totals,end	*,read-error:stop-no-end *,invalid:stop-no-end positive,visit:decrement-only positive,totals:ignore-keep-skip positive,end:stop-no-end zero,visit:offer-visit zero,totals:offer-totals zero,end:offer-end-stop	crates/coder-scope/src/live/terminal.rs:36-61;crates/coder-scope/src/live/terminal.rs:114-155;crates/scope-window/src/packet.rs:147-185;crates/coder-observe/src/producer.rs:107-150
scope.reconnect	poll	Aliased feed not ended. One receive step within the bounded poll before display gating, even while paused. Drained disconnected update channel or rejected publish sets ended, disconnected and retry timer. Clean End only sets ended here. No assumptions about commit success.	item=empty,gone,end,totals,visit publish=ok,rejected	empty,*:break-drain gone,*:disconnect-retry end,*:end-drain totals,*:stage-at-through visit,ok:publish-stage visit,rejected:disconnect-retry	crates/coder-scope/src/live.rs:24-28;crates/coder-scope/src/live.rs:330-373;crates/coder-observe/src/producer.rs:107-150
scope.reconnect	display	After poll drain or ended bypass. Reader status is distinct from the feed disconnect flag. A failed commit disconnects reader and marks feed ended, disconnected and incomplete, without starting a timer here. Pending totals are gated by displayed cursor even after commit failure.	paused=yes,no reader=disconnected,other cursor=caught,behind commit=ok,fail	yes,*,*,*:defer-display no,disconnected,*,*:defer-display no,other,caught,*:check-pending no,other,behind,ok:commit-check-pending no,other,behind,fail:break-reader-check-pending	crates/coder-scope/src/live.rs:372-394;crates/coder-scope/src/live.rs:412-449;crates/coder-scope/src/live.rs:450-469
route.catalog	target	Effective API-key gateway, shared base present. Case-sensitive substring tests on selected model (claude- and gemini-); inference reports gateway_target before Route::new fallback for empty normalized bases; discovery selects shared Responses independently of these tests. Separate means a Messages base field is a nonempty string.	operation=list,infer claude=yes,no gemini=yes,no separate=yes,no	list,*,*,*:select-shared-discovery infer,yes,*,yes:select-messages-override infer,yes,*,no:select-messages-strip-v1 infer,no,yes,*:select-shared-chat infer,no,no,*:select-shared-responses	src/config.rs:382-403;src/config.rs:449-462;src/config.rs:480-498;src/config.rs:602-621;src/agent.rs:70-88;src/auth.rs:92-94
route.catalog	address	At check_address on the chosen base, including credential selection on derived discovery route. Literal lower-case placeholders only. Passing this check says nothing about resolution or access.	region=yes,no resource=yes,no project=yes,no	yes,*,*:refuse-region no,yes,*:refuse-resource no,no,yes:refuse-project no,no,no:pass-placeholder-check	src/config.rs:84-95;src/config.rs:490-498;src/transport.rs:368-371
route.catalog	credential	Gateway present, mode api_key, address and store load passed. Key state distinguishes a resolved value, a selected name with missing value, and no selected name. No regional service match with gateway set. Own compares provider default base. This is the credential variant, not server acceptance.	key=resolved,missing,unnamed own=yes,no	resolved,*:select-key missing,*:refuse-no-key unnamed,yes:refuse-no-key unnamed,no:select-no-credential	src/config.rs:499-510;src/config.rs:678-699;src/transport.rs:386-410;src/transport.rs:412-442
route.catalog	deployment	Inference configure_request, first qualifying nonempty prefix, remainder and account string in map iteration order. Map means object including empty. Rewrite trims trailing hyphens on prefix then slash, remainder, at-sign and account; otherwise keep model. Session means the supplied cfg accounts object, not gateway identity.	gateway=map,other gateway-hit=yes,no session-hit=yes,no	map,yes,*:rewrite-gateway map,no,*:keep-model other,*,yes:rewrite-session other,*,no:keep-model	src/config.rs:623-638;src/transport.rs:584-594;src/agent.rs:452-461
route.catalog	transport	Non-summary API-key gateway exchange at header wait, no token refresh. Header receipt is not decode success; timeout is not evidence of nonexecution.	headers=timeout,send-error,response status=2xx,other	timeout,*:return-header-timeout send-error,*:map-send-error response,2xx:attempt-decode response,other:enter-nonsuccess-branch	src/transport.rs:834-857;src/transport.rs:948-983;src/transport.rs:985-1013
route.catalog	listing	After shared discovery parsed items. Visible means visibility absent or list. Candidate is field(slug) else field(id); a chosen control-bearing slug is not retried as id. Storage errors do not turn this filter into inference refusal.	visibility=visible,hidden candidate=clean,bad,missing	hidden,*:omit-item visible,clean:include-name visible,bad:omit-item visible,missing:omit-item	src/agent.rs:70-107;src/auth.rs:92-94
route.catalog	chat-options	Controlled main Chat, no extras or summary cap. Streaming supplies options. Unsupported means typed UnsupportedStreamOptions. Omission latches per Transport. Calling again keeps this chat_request pin but starts fresh Recovery; no POST guaranteed.	stream=off,on latched=yes,no first=unsupported,other	off,*,*:send-without-options on,yes,*:send-without-options on,no,unsupported:latch-strip-call-again on,no,other:return-first-result	src/agent.rs:452-477;src/transport.rs:632-657;src/transport.rs:668-691;src/transport.rs:699-728;src/transport.rs:729-755;src/transport.rs:1049-1071;src/transport.rs:507-512;src/transport.rs:551-557
route.catalog	chat-pin	Non-default Chat gateway, fixed key name, no environment override. Empty at chat_request entry; normalize the prior selection to A on retries and fallback. B is a distinct value. Missing after pin adds change context. Attempt enters attempt(), not necessarily a POST.	pin=empty,a source=a,b,missing	empty,a:pin-a-attempt empty,b:pin-b-attempt empty,missing:refuse-initial a,a:attempt-pinned-a a,b:refuse-changed a,missing:refuse-lost	src/transport.rs:632-657;src/transport.rs:668-691;src/transport.rs:237-244;src/transport.rs:368-410;src/transport.rs:412-434;src/config.rs:678-699;src/auth.rs:62-71;src/transport.rs:699-728;src/transport.rs:729-755
route.catalog	chat-image	Chat normalization reaches an image block. Kept shape is image_url with validated nested URL and no top-level detail/path or nested path. Otherwise use the image_url converter or substitute a text notice.	shape=kept,convert url=some,none	kept,*:keep-block convert,some:project-image convert,none:substitute-text	src/chat.rs:135-169
route.catalog	invalid-image	Native main loop received typed InvalidImage, not arbitrary HTTP status. On 400 prefer restore; treat error at either attempted operation as fatal for this path. A continue discards stream and advances loop, not necessarily a further request.	status=400,other restore=err,yes,no remove=err,yes,no	400,err,*:propagate-restore-error 400,yes,*:continue-restored 400,no,err:propagate-removal-error 400,no,yes:continue-stripped 400,no,no:propagate-image-error other,*,err:propagate-removal-error other,*,yes:continue-stripped other,*,no:propagate-image-error	src/transport.rs:1025-1048;src/transport.rs:1049-1071;src/transport.rs:1366-1373;src/agent.rs:1096-1111;src/session.rs:1860-1876;src/session.rs:1877-1911;src/session.rs:1913-1930
external.permissions	event	Parsed session/request_permission at Agent.event. Present id includes JSON null. Owned means matching nonempty session; turn means processing session/prompt, not proof of prompt provenance. No ID means no permission reply, even when an owned event extends a live prompt deadline.	id=absent,present owned=yes,no turn=yes,no	absent,*,*:no-reply present,no,*:cancel-outcome present,yes,no:cancel-outcome present,yes,yes:evaluate-options	src/antigravity.rs:234-248;src/antigravity.rs:275-319
external.permissions	options	Live owned ID-bearing request. Shape requires options array and valid title. For each kind use only the first matching row, then require valid ID unique across all options. Valid titles and IDs are nonempty trimmed strings of at most 256 bytes with no control characters. Missing options of a kind count as invalid. Only allow_once opens a dialog; absent/dismissed is not yes. Persistent options never qualify.	shape=bad,ok allow=invalid,valid reject=invalid,valid choice=yes,other	bad,*,*,*:cancel-outcome ok,valid,*,yes:select-allow-once ok,valid,valid,other:select-reject-once ok,valid,invalid,other:cancel-outcome ok,invalid,valid,*:select-reject-once ok,invalid,invalid,*:cancel-outcome	src/antigravity.rs:80-82;src/antigravity.rs:350-389;src/antigravity.rs:305-319;src/auth.rs:92-94
external.permissions	wire	Permission response serialized including newline. Over means more than 16 MiB. Full and disconnected queues both fail this local send. Success means enqueued only; no wait for the pipe writer.	size=over,within channel=full,disconnected,accepted	over,*:refuse-size within,full:refuse-enqueue within,disconnected:refuse-enqueue within,accepted:return-enqueued	src/antigravity.rs:305-319;src/antigravity/wire.rs:23-25;src/antigravity/wire.rs:43-59;src/antigravity/wire.rs:84-96
external.permissions	writer	Only if this frame is dequeued by the writer. Partial writes can precede either error; a flush is not evidence of agent receipt or enforcement.	write=err,ok flush=err,ok	err,*:break-write-error ok,err:break-flush-error ok,ok:continue-writer	src/antigravity/wire.rs:43-59
external.permissions	prompt	After prompt call returns to Agent.prompt. Failing control check takes precedence over call result, with best-effort cancel. Prompt errors clear active agent, not a native reroute. end_turn is an agent report, not an effects or billing receipt.	control=err,ok result=err,end-turn,cancelled,other	err,*:attempt-cancel-then-error ok,err:propagate-call-error ok,end-turn:accept-end-report ok,cancelled:agent-cancelled-error ok,other:incomplete-error	src/console/antigravity.rs:29-34;src/console/antigravity.rs:156-184;src/antigravity.rs:255-273;src/antigravity/wire.rs:121-133
```

### Ordered edges

`profile-edges-v1` gives 88 local paths across seventeen joins. `neighbor` is
context, not evidence. Principal guard and consumer come first in their
respective lists. `EDGE_RULES` fixes links, carried fields and ordered paths;
`EDGE_PINS` also binds premises and all excerpts. Assume ordinary setup and
no unrelated interruptions. Antigravity uses the TUI; enqueue is not delivery.

The three `run-` joins, `acp-open`, `acp-refresh` and `return` use supported
operations as context, not as classifications of their branches.

Scope paths are selected interleavings, not timing guarantees. `scope-handoff`
separates a child's hub admission from the parent's permission to replay.
In `scope-order`, `ready` and enqueue can precede a busy drop: the desktop
checks one incoming stream **before** polling the old feed for disconnection.
An earlier poll can change that decision. On restart, a late old feed can
select a tab without transferring the new chat's authority. A matching
resume instead keeps the current selection. Compare full aliases, not labels;
equality is not proof of chat identity. Keep `scope.reconnect` open.

For manual trajectory `run`, `--live` selects login, the image/socket pair
selects isolation, and a team socket selects lifecycle sends. `notify` is the
starting send. An isolated rehearsal still uses loopback. `shadow` is the host
ACP working directory, not the candidate mount. The shell requests read-write
access and the grader requests read-only access; neither proves containment.
Live preflight is not approval, a hard cost ceiling or evidence of inference.
`observe` compares the recorded profile, not hub identity or environment.
Managed `lab` supplies its own image and sockets and may pull during setup.

ACP `hooks` is a startup call, not proof of an effect. Feature and
authentication hints share -32000; neither starts a prompt worker. Refresh
compares route fields, not credential values.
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
consent	external.permissions	external.agy	model,revision	src/console/antigravity.rs:24-68;src/antigravity.rs:80-91	src/console/antigravity.rs:70-83;src/antigravity.rs:134-164;src/antigravity.rs:201-231;src/antigravity/wire.rs:34-42;src/console.rs:548-555	Matching picker text, unrestricted, initially fresh, no active agent, explicit yes. Staleness sampled after consent or after successful open including session/new and selection. No installation or Bash clear on either refusal.	before:yes>stale>no-open after:yes>fresh>open>stale>no-install stable:yes>fresh>open>fresh>install>clear-bash
phase	external.permissions	external.permission-repeat	session,phase,id,option	src/antigravity.rs:305-319;src/antigravity.rs:234-248;src/antigravity.rs:275-289;src/antigravity/wire.rs:98-118	src/antigravity.rs:350-389;src/antigravity.rs:80-82;src/auth.rs:92-94;src/antigravity/wire.rs:84-96	Parsed session/request_permission, valid title and unique allow_once and reject_once, successful sends echo present ID. Owned except foreign. Drain is processed by prepare; other cases during prompt. Repeat same ID, explicit yes then no. Missing is absent, not null. Phase is processing context, not origin.	drain:prepare>cancel>enqueue foreign:prompt>cancel>enqueue repeat:prompt>ask>allow>enqueue>ask>deny>enqueue missing:prompt>no-reply>extend-deadline
pressure	external.permissions	external.queue-full	id,decision,capacity,control	src/antigravity/wire.rs:84-96;src/antigravity/wire.rs:23-25;src/antigravity/wire.rs:43-59;src/antigravity.rs:305-319;src/antigravity.rs:350-389	src/console/antigravity.rs:178-184;src/antigravity.rs:255-289;src/console.rs:548-555;src/antigravity.rs:80-82	Owned valid prompt offer, selected allow_once, within frame bound, connected writer paused before next dequeue after prompt flush. Seven or eight queued reject-only replies; control passes on full except stop (fails at prompt exit). Lost extends seven: writer resumes then fails writing or flushing this frame. No native fallback on prompt error.	seven:allow>enqueue eight:allow>full>error>clear-agent>consume-input stop:allow>full>try-cancel>interrupted>clear-agent>consume-input lost:allow>enqueue>dequeue>writer-error>exit-writer
discovery	route.catalog	route.gateway-list	base,scope,items	src/agent.rs:70-94;src/config.rs:602-621;src/transport.rs:334-366;src/transport.rs:368-410;src/auth.rs:62-71;src/transport.rs:659-691;src/transport.rs:699-707;src/transport.rs:757-793;src/transport.rs:834-857;src/transport.rs:914-945;src/transport.rs:1075-1099	src/agent.rs:95-107;src/catalog.rs:213-229;src/agent.rs:51-68	Gateway with lowercase claude- marker and separate Messages base, named credential. Successful shared listing returns one visible clean ID. Compare scope at entry and after fetch, including changed saved credential without environment override. Cache call can fail without suppressing listing.	equal:get-shared>same>cache-ok>list changed:get-shared>different>skip-cache>list error:get-shared>same>cache-error>warn>list
deployment	route.catalog	route.gateway-post	model,base,accounts,deployment,header	src/config.rs:623-638;src/config.rs:383-403;src/config.rs:578-588;src/config.rs:602-621;src/transport.rs:584-594;src/config.rs:84-95;src/transport.rs:368-410	src/agent.rs:592-618;src/agent.rs:285-322;src/agent.rs:555-563;src/transport.rs:659-691;src/transport.rs:699-718;src/transport.rs:775-793;src/transport.rs:834-857;src/transport.rs:914-945;src/transport.rs:948-971;src/agent.rs:70-88	Effective gateway model gw-gemini-claude-x with concrete separate Messages base and resolved named credential. Inference: effective session map with only gw- to team, gateway accounts empty object or absent. Raw keeps configured name, alias is gw/gemini-claude-x@team. Separate list case: shared base contains literal {region}, derived credentials reach address guard.	empty:messages>raw>api-header>post-messages absent:messages>alias>api-header>post-messages placeholder:shared>reject-address>no-get
identity	route.catalog	route.gateway-stream	chat-call,credential,options,pin,recovery	src/transport.rs:632-657;src/transport.rs:699-728;src/transport.rs:729-755;src/transport.rs:1025-1055;src/transport.rs:507-512;src/transport.rs:551-557;src/agent.rs:306-309;src/agent.rs:452-477	src/transport.rs:668-691;src/transport.rs:659-666;src/transport.rs:237-244;src/transport.rs:368-410;src/transport.rs:412-434;src/config.rs:678-699;src/auth.rs:62-71;src/transport.rs:757-794;src/transport.rs:834-857;src/transport.rs:914-945;src/transport.rs:948-983;src/transport.rs:985-1013	Streaming Chat, options initially present. Retry and fallback reselect B after A; missing loses A before fallback. Stable keeps A through admitted 503 retries on each body. Later starts a distinct call on the same Transport with omission latched and B selected.	retry:pin-a>post-a>retry-503>same-recovery>select-b>changed>no-second-post fallback:pin-a>post-a>options-400>latch>strip>fresh-recovery>keep-pin-a>select-b>refuse-change>no-second-post missing:pin-a>post-a>options-400>latch>strip>fresh-recovery>keep-pin-a>missing-name-value>changed-error>no-second-post stable:pin-a>post-a>retry-503>same-recovery>select-a>post-a>options-400>latch>strip>fresh-recovery>keep-pin-a>select-a>post-a>retry-503>same-recovery>select-a>post-a later:new-chat>empty-pin>latched>strip>fresh-recovery>select-b>pin-b>post-b
image	route.catalog	route.gateway-image-limit	stream,options,image,status,step,credential,pin,recovery	src/transport.rs:1049-1071;src/agent/options.rs:5-27;src/agent.rs:452-477;src/transport.rs:632-657;src/transport.rs:204-235;src/chat.rs:143-169;src/transport.rs:584-594;src/transport.rs:1025-1048;src/agent.rs:306-309;src/transport.rs:668-691;src/transport.rs:237-244;src/transport.rs:368-410;src/auth.rs:62-71;src/transport.rs:699-728;src/transport.rs:729-755;src/transport.rs:757-784;src/transport.rs:834-857;src/transport.rs:914-945;src/transport.rs:948-983;src/transport.rs:985-1013;src/transport.rs:1366-1373	src/agent.rs:1096-1111;src/agent.rs:1139-1140;src/agent.rs:924-927;src/agent.rs:952-954;src/agent.rs:991-1025;src/agent.rs:1229-1232;src/session.rs:1860-1876;src/session.rs:1877-1911	Final native streaming step, no omission latched, one removable user image retained. Parseable 400 names stream_options and invalid_image. Default reselects A, then typed 422 InvalidImage; removal and save succeed. Changed selects B instead. Override sets request_extra.stream=false.	default:pin-a>post-image-options>options-400>latch>strip>fresh-recovery>keep-pin-a>select-a>post-image>image-422>remove>save>discard>turn-limit changed:pin-a>post-image-options>options-400>latch>strip>fresh-recovery>keep-pin-a>select-b>no-second-post>propagate override:buffer>strip>pin-a>post-image>options-400>propagate
acp-open	editor.agent	route.vertex-off	controller,bash-source,bash,descriptors,opt-in,route,binding,prompt,vertex,adc	src/acp.rs:142-187;src/main.rs:147-152;src/main.rs:220-233;src/invocation.rs:12-29;src/main.rs:445-484;src/main.rs:567-584;src/mcp/editor.rs:46-62;src/program.rs:231-246;src/config.rs:525-559;src/program.rs:143-163;src/program.rs:378-391;src/acp.rs:69-69	src/acp.rs:285-326;src/acp.rs:188-224;src/acp.rs:225-245;src/acp.rs:246-275;src/acp.rs:379-402;src/acp/content.rs:88-94;src/session.rs:820-824;src/history.rs:390-402;src/history.rs:300-318;src/mcp/editor.rs:118-155;src/mcp/editor.rs:156-178;src/session.rs:918-932;src/transport.rs:246-260;src/transport.rs:319-325;src/sdk/google.rs:60-73;Cargo.toml:89-91	Launch: acp --program with --allow-bash before acp (root) or after (sub). Open: fresh Full direct Google Chat, valid nonempty servers except bad (sse). Sigil agent has Bash; only opt enables editor MCP. Native prompt: unchanged route, valid text except empty (no blocks). Vertex absent except adc (missing credential file).	root:chat>parsed>grant-mismatch sub:chat>parser-conflict bad:sigil>invalid-descriptor>invalid-32602 deny:sigil>valid>no-opt-in>invalid-32602 opt:sigil>valid>opt-in>chat-route>invalid-32602>no-lease off:native>valid>lease>bash-off>empty-binding>hooks>opened>parse>feature-32000>no-worker empty:native>valid>lease>bash-on>broker>publish>hooks>opened>invalid-32602>no-preflight on:native>valid>lease>bash-on>broker>publish>hooks>opened>parse>feature-32000>no-worker adc:native>valid>lease>bash-on>broker>publish>hooks>opened>parse>auth-32000>no-worker
acp-refresh	editor.native	native.gateway-switch	controller,session,model,protocol,base,key-name,mode,gateway	src/acp.rs:285-301;src/acp.rs:111-139;src/history.rs:300-318;src/history.rs:390-402;src/session.rs:533-541;src/program.rs:296-310;src/program.rs:378-391;src/program.rs:143-163;src/acp.rs:69-69	src/config.rs:578-600;src/config.rs:392-403;src/acp.rs:302-326	Idle ACP, Bash off, empty registrations, valid text, same session and cwd, Full. Originally Responses gateway. Both model (native) and sigil (ACP chat program) reload gemini-pro with the derived Chat route on that gateway. Endpoint or key-name changes instead keep Responses.	model:native>reload>profile>recompute-chat>match>parse>check-credentials sigil:sigil>reload>invalid-32602>no-refresh endpoint:native>reload>profile>base-mismatch>reopen-32000 key:native>reload>profile>key-name-mismatch>reopen-32000
return	external.agy	native.grant	target,revision,consent,parked-agent,control	src/console/antigravity.rs:85-116;src/setup/models.rs:56-64;src/console/antigravity.rs:70-83	src/console/antigravity.rs:117-125;src/console.rs:548-555;src/control.rs:240-279;src/console.rs:1068-1081	Active Antigravity, native picker target. Stale means revision fails validation. Keep includes dismissal. On successful preparation restore the parked record bit before resuming normal input handling, not necessarily switching connections.	early:stale>consume keep:valid>keep>consume late:valid>leave>stale>consume off:valid>leave>valid>configure>clear-agent>bash-off>replay>continue on:valid>leave>valid>configure>clear-agent>bash-on>replay>continue
run-mode	bench.rehearsal	bench.live	live,auth,threshold,image,docker-socket,team-socket,login,cwd	benchmarks/trajectory/coordinator.rs:23-44;benchmarks/trajectory.rs:72-77;benchmarks/trajectory.rs:570-584;benchmarks/trajectory.rs:592-625;benchmarks/trajectory/lab.rs:156-178;benchmarks/trajectory/experiment.rs:35-63;benchmarks/trajectory/coordinator.rs:294-315;benchmarks/trajectory/login.rs:16-30;benchmarks/trajectory/login.rs:39-47;benchmarks/trajectory/login.rs:55-100;benchmarks/trajectory/login.rs:102-136	benchmarks/trajectory/coordinator.rs:166-202;benchmarks/trajectory/coordinator.rs:316-355;benchmarks/trajectory/coordinator.rs:356-389;benchmarks/trajectory/coordinator.rs:59-77;benchmarks/trajectory/coordinator.rs:79-92;benchmarks/README.md:153-169	Manual trajectory run, valid task, fresh batch. Pair = image and Docker socket; team is separate. Offline means no --live. Live includes pair, team and positive finite threshold unless varied; auth defaults to API key. Model miss: shared Codex probe lacks required model or effort. Follow one worker to ACP Bash launch.	image:offline>image-only>cli-refuse socket:offline>docker-only>cli-refuse auth:offline>auth>cli-refuse cap:offline>threshold>cli-refuse missing-pair:live>no-pair>cli-refuse missing-team:live>no-team>cli-refuse missing-cap:live>no-threshold>cli-refuse zero:live>experiment-start>zero>guard-refuse>no-image-check missing-key:live>default>key-refuse>no-image-check model-miss:live>codex>probe>auth-refuse>no-image-check host:offline>skip-login>host>skip-team>work>loopback>acp team:offline>skip-login>host>notify>work>loopback>acp pair:offline>skip-login>isolate>skip-team>shadow>loopback>acp isolated:offline>skip-login>isolate>notify>shadow>loopback>acp key:live>default>key-ok>isolate>notify>shadow>api-key>guard>acp codex:live>codex>probe>model-ok>isolate>notify>shadow>codex>guard>acp
run-isolation	bench.rehearsal	bench.live-guard	image,client,socket,grader,team,worker,mount	benchmarks/trajectory/coordinator.rs:316-355;benchmarks/trajectory/sandbox.rs:20-35;benchmarks/trajectory.rs:127-135;benchmarks/trajectory.rs:289-302;benchmarks/trajectory/coordinator.rs:59-77;benchmarks/trajectory/coordinator.rs:356-389	benchmarks/trajectory/coordinator.rs:166-202;benchmarks/trajectory/coordinator.rs:211-223;benchmarks/trajectory/coordinator.rs:241-265;benchmarks/trajectory/coordinator.rs:279-291;benchmarks/trajectory/sandbox.rs:37-76;benchmarks/trajectory/sandbox.rs:77-91;benchmarks/trajectory/sandbox.rs:93-111;benchmarks/trajectory.rs:570-576;benchmarks/tasks/driver.rs:51-74;benchmarks/tasks/driver.rs:198-229	Parsed isolated offline run with team. Colon in canonical batch root, not label. Relative socket and tag are invalid. Starting failure is batch-wide; ready and sealed failures are per worker. Shell case starts at wrapper entry with valid arguments. Final grading assumes completed exchange and readable candidate.	root:root>unsafe colon:colon>unsafe absent:no-client>refuse socket:client>relative-socket>refuse tag:client>socket>tag>refuse grader:checked>grade-ro>fail>no-start starting:checked>graders-ok>start-fail>no-workers ready:started>open>ready-fail>no-register shell:wrapper>recheck>work-check>no-pull>no-net>bash-rw sealed:ready>register>prompt>drop-peer>grade-ro>seal>sealed-fail>skip-worker-check
run-match	bench.rehearsal	bench.live	live,auth,threshold,image,task,limits	benchmarks/trajectory/coordinator.rs:46-57;benchmarks/trajectory/coordinator.rs:361-370;benchmarks/trajectory/coordinator.rs:195-202;benchmarks/trajectory.rs:321-352	benchmarks/trajectory/observe.rs:42-79;benchmarks/trajectory.rs:427-454	Observe two coordinated batches, distinct sessions, same task, fixture, binary and limits. Prior evidence and metric checks pass. Only stated differences. Live uses fixed threshold and image; default auth except explicit Codex. Team varies presence offline; image IDs A and B differ. Match is profile equality only.	host:offline>absent-vs-a>reject-mix image:offline>a-vs-b>reject-mix team:offline>same-image>different-team>match mode:same-image>offline-vs-live>reject-mix auth:live>api-key-vs-codex>reject-mix
scope-handoff	scope.reconnect	scope.closed-pair	tap,closed,alias,base,output,history	src/coderscope/terminal/link.rs:246-262;src/coderscope/terminal/link.rs:207-245;src/console.rs:317-338;src/console.rs:584-607;src/console.rs:1014-1023;src/coderscope/terminal.rs:39-44;src/coderscope/terminal/link.rs:52-84;src/coderscope/terminal/link.rs:129-150;src/coderscope/terminal.rs:164-209;crates/scope-window/src/pair.rs:86-119	crates/coder-scope/src/live/relay.rs:96-133;crates/coder-scope/src/live/relay.rs:21-46;crates/coder-scope/src/live/terminal.rs:84-111;crates/scope-window/src/hub.rs:147-187;crates/scope-window/src/packet.rs:187-235;src/coderscope/terminal/link.rs:198-205	Old A relay lost, replacement due after retaining data. Open and closed name observed latch values. Switch = successful /new dropping A with queued End and close. Sample actual latch loads. Restore child may pump before parent returns; paired case has listening desktop, room and child scheduled while parent waits to recheck. Drain and partial have two retained packets. No B traffic on A.	before:switch>closed>no-pair paired:open>alias>switch>child-ready>inbox>closed>no-history-write drain:open>alias>open>write-one>switch>write-two>install partial:open>alias>open>write-one>write-error>no-install>defer
scope-overlap	scope.reconnect	scope.alias-resume	alias,base,offset,through,cursor,skip,paused	crates/coder-scope/src/live/terminal.rs:36-61;crates/coder-scope/src/lib.rs:543-571;crates/coder-scope/src/live.rs:330-373;crates/coder-observe/src/producer.rs:107-150;crates/scope-window/src/packet.rs:187-235	crates/coder-scope/src/live/terminal.rs:114-155;crates/scope-window/src/packet.rs:147-185;crates/scope-window/src/dispatch.rs:105-131;crates/coder-scope/src/live.rs:372-394;crates/coder-scope/src/live.rs:218-248	Synthetic receiver inputs at a matching disconnected paused feed, offset and displayed cursor zero, two already published visits (one completed root). Successful setup. Base zero replay starts with an idle totals snapshot; valid root pair followed by totals and End, or invalid first visit. Equal and gap use bases one and two respectively. Offers assume receiver remains available.	overlap:skip-two>ignore-totals>validate-skip>validate-skip>offer-totals>offer-end invalid:skip-two>ignore-totals>stop-invalid equal:skip-zero>reuse-paused gap:spawn>replace-incomplete>keep-pause
scope-order	scope.reconnect	scope.alias-busy	alias,notice,closed,ready,inbox,disconnected,end	crates/coder-scope/src/lib.rs:589-600;crates/coder-scope/src/browser.rs:79-93;crates/coder-scope/src/live/terminal.rs:84-111;crates/scope-window/src/hub.rs:147-187;src/coderscope/terminal/link.rs:207-245;src/coderscope/terminal/link.rs:246-262;src/coderscope/terminal/link.rs:129-150;src/coderscope/terminal/link.rs:52-84;src/coderscope/terminal.rs:39-44;src/console.rs:317-338;src/console.rs:584-607;src/console.rs:1014-1023;crates/coder-scope/src/live/relay.rs:96-133;crates/coder-scope/src/live/relay.rs:21-34;crates/coder-scope/src/live/relay.rs:36-77	crates/coder-scope/src/lib.rs:542-588;crates/coder-scope/src/live/terminal.rs:36-61;crates/coder-scope/src/live/terminal.rs:114-155;crates/coder-scope/src/live.rs:330-373;crates/scope-window/src/packet.rs:157-185;crates/scope-window/src/dispatch.rs:113-131	Same desktop, idle A with empty prefix and history. Old relay exits without End, old update sender gone and queue empty. Terminal timeout sees exit; due open repair succeeds. Replacement gets ready. In late and early, inbox accepts and switch queues End before close, current and desktop writes succeed before next draw. Early has an extra draw before admission. No other inputs on those two paths. Full is instead a separate saturated inbox at admission.	late:eof>repair>ready>enqueue>switch>write-end>draw>busy-drop>poll-disconnect early:eof>poll-disconnect>repair>ready>enqueue>switch>write-end>draw>resume>offer-end full:eof>repair>ready>full-drop>keep-listening
scope-restart	scope.reconnect	scope.relay-end	chat,alias,output,age,arrival,slot,selection	crates/coder-scope/src/live/relay.rs:36-77;crates/coder-scope/src/live/relay.rs:21-34;src/coderscope/terminal.rs:39-54;src/coderscope/terminal.rs:215-247;src/coderscope/terminal.rs:248-267;src/coderscope/terminal/link.rs:114-150;src/coderscope/terminal/link.rs:219-245;src/coderscope/terminal/link.rs:52-84;src/console.rs:317-338;src/console.rs:379-391;src/console.rs:940-950;src/console.rs:1014-1023;src/console.rs:584-607;src/program.rs:187-225;crates/coder-scope/src/live/relay.rs:96-133	crates/coder-scope/src/lib.rs:560-600;crates/coder-scope/src/lib.rs:542-559;crates/coder-scope/src/lib.rs:708-716;crates/coder-scope/src/browser.rs:44-73;crates/coder-scope/src/browser.rs:79-97;crates/coder-scope/src/live/terminal.rs:28-62;crates/coder-scope/src/live/terminal.rs:84-110;crates/scope-window/src/hub.rs:147-187	Old A desktop gone, A relay detached at End after /new to eligible tool-free B. Fresh standalone desktop already listening before first new admission, explicit B attach, distinct full aliases, successful setup at base zero. Young A enters End sleep under four seconds, then successfully replays including End. Arrival means dequeued in separate draws, no other selection. Expired has no earlier successful replay.	old-last:switch>sleep-a>attach-b>select-b>replay-a>select-a old-first:switch>sleep-a>replay-a>select-a>attach-b>select-b expired:switch>return-a>attach-b>select-b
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
