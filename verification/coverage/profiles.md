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

`--probe` expects the exact diagnostic for each of 128 in-memory mutations,
including both promotions of each open question, altered delegation, and source
changes that leave primary markers intact. It clears mutated source caches and
rechecks the original rows. A separate pin covers the top-level CLI declarations and dispatch
(`src/main.rs:74-627`) and invocation decisions. It does not cover new binaries,
nested commands or uncited callees, or classify every action. These controls do not establish completeness, a Lean proof
or runtime conformance. Review [trust links](assumptions.md) and
[resource links](resources.md) separately when changing profiles.
