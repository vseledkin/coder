# 01.2 — reviewed launch profiles (profiles-v1)

Source review through `37d077a`, not a runtime
support certification. From the checkout root, with Python 3.11+:

```sh
d=verification/coverage
python3 -B "$d/check_profiles.py" --probe
awk -F '\t' '$2=="unreviewed" {print $1, $9}' "$d/profiles.tsv"
```

165 records: 78 **supported** (a positive path at the named boundary, including
specified fallback behavior), 82 **rejected** (the named operation is refused
by a guard, parser or package constraint), 5 **unreviewed** (context only).
These are not disjoint user sessions. Do not multiply rows, infer that omitted
combinations are forbidden, or treat a denied tool, attachment or operation as
a rejected process. Unspecified inputs must pass their separate prerequisites.
No invocation, remote service, device, performance or release was tested.

`selection` is a condition, not a command to copy. `anchors` gives checkout-relative
1-based inclusive ranges, separated by semicolons. `marker` is literal text in
the first range, not necessarily a user diagnostic. `permission` names the
relevant grant, constraint or authentication context, not every effect.

* `mac-linux` is the CLI's stated OS scope, not evidence on each CPU. `cli`
  means the default build (`vertex` enabled; Cargo.toml:89-91). `chat` in
  provider means openai-chat; `responses` means openai-responses. Routing
  rows are local decisions, not compatibility claims about every model.
* `sigil` assumes the pinned Full graph, Full policy and the applicable host
  guard unless challenging one. Offline and loopback modes are separate.
  Task protocol assertions don't reroute. A CLI limit above 65536 is rejected;
  configured unlimited is clamped. `no-shell` does not exclude hooks or goal
  tools. Bash is unsandboxed. Project trust is separate from execution consent.
* Release policy covers four native targets; the current formula covers three.
  `review` is not authorization, `check` does not publish. Scripted benchmarks
  are not live inference, and offline inference does not imply offline builds.

**Assumptions** are external dependencies, not evidence: `parser` matching CLI
or tool grammar; `terminal`, `desktop`, `audio`, `gpu`, `models` suitable OS,
permissions, hardware and local assets; `store` private storage and reliable
locks/identity; `shell`, `hooks`, `task`, `fixture` trusted inputs and execution
environments; `editor` ACP client and broker; `service`, `google`, `sdk`, `agy`
provider access, ADC, Copilot runtime and delegated agent respectively;
`toolchain`, `containers`, `brew`, `ci`, `apple`, `trust` native prerequisites,
isolation, package manager, hosted provenance, platform checks and independent
maintainer authorization. No assumed service response establishes model truth.

**Checker:** independent required IDs/statuses, selected Sigil constraints, exact
source markers and family digests binding all fields and cited ranges. `--table`
accepts an alternate TSV. `--probe` mutates records in memory and requires the
intended diagnostic, then rechecks the original. Review source moves, policy
changes and new IDs explicitly before revising pins. Uncited callees and new
entry points can change without detection. This is not exhaustive coverage,
a Lean proof, or a replacement for launch and rejection tests.

### Limits of the positive selections

`native.context-mix` names the local recovery and projection path, not a new replay. A valid matching-generation pending batch can be repaired without rerunning tools. Adaptive Copilot then retains the current items instead of applying a rewrite designed for another provider. It can still fail the input-size check. Copilot's chat-shaped results do not select OpenAI Chat. There is no combined crash/reopen/SDK history here.

`voice.cuda` and `voice.vulkan` name **separate** locked Clippy targets with the corresponding SDK assumed. These do not establish that the builds succeeded, devices ran, or mixed backends work. External permission enforcement, deployment compatibility, concurrent Scope reconnects and native Windows installation are also unresolved.

### What the narrow decisions do and do not settle

* `external.*`: a valid owned permission request can receive a selected
  **denial** ID, not just cancellation. No answer proves enforcement by the
  external agent. A duplicate first allow ID is not repaired by a later option.
* `scope.alias-*`: the first matching full alias takes precedence over space.
  A connected match refuses a second feed. A disconnected match may resume
  without changing tabs; an evicted interval requires an incomplete feed.
  No alias match at capacity needs an ended slot. This is not a guarantee
  about delivery across viewer restarts. `scope.agent-switch` rejects an
  attachment, not the preceding chat switch.
* `voice.serve-*` and `voice.backend-*`: an existing helper requests CPU or
  automatic backend selection. Backend initialization can fail. Cargo features
  are not runtime switches. Neither device choice nor mixed builds follow.
* A release-archive host check is not a checkout installer guard. Local gateway
  configuration is not deployment availability. Both broad questions remain open.
