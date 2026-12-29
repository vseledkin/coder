# Coder agent documentation

Start with the [project instructions](../AGENTS.md) and the
[numbered backlog](backlog/backlog.md). Use the Coder item ID in tests,
commits or follow-up discussions when it helps identify the work.

## Develop and maintain Coder

- [Change a feature: guide, screen, proof level and tests](features.md)
- [Build, test and maintain the guides](development.md) · [MBX setup and measurements](build-acceleration.md)
- [Whole-system verification plan](backlog/lean-system-plan.md) · [Proof hierarchy and gaps](../verification/system.md)
- [Verify the model and implementation](../verification/README.md) · [Compare with Freehand](parity-tests.md) · [Historical upstream issue log](https://github.com/vseledkin/coder/blob/aa29271d58f0120cc1131a4bab7147b9df7566a8/freehand-bugs.md)
- [Release gates](release.md) · [Security policy](../SECURITY.md) · [Data sources and licenses](development.md#data-sources-and-licenses)
- [Session recovery and ACP internals](session-internals.md)
- [Voice helper and terminal integration](voice.md) · [Inference experiments](voice-performance.md)

## Design and implementation

- [Unified model picker implementation plan](model-picker-plan.md) · CODER-003
- [Coder, Sigil and Scope checklist](implementation-plan.md) · [Work planner and research roadmap](agent-plan.md)
- [Sigil architecture and execution](sigil.md) · [Language specification](sigil-language-specification.md) · [Behavioral parity audit](sigil-parity.md)
- [Scope observation protocol](scope-protocol.md) · [Local viewer fixtures and walkthroughs](scope-examples.md)

Keep design proposals, proof coverage, implementation status and measured results separate.

For user-facing changes, update the relevant [human guide](../doc-for-human/README.md)
alongside the code. Keep the root README short and follow the
[documentation checks](development.md#maintain-the-guides).

## MBX-first Rust development

Coder uses [Rust 1.100.1](../rust-toolchain.toml). Use the same version for
new and unpinned projects unless the project requires a different toolchain.

Read the [portable skill](skills/rust-build-acceleration/SKILL.md) and the
[operator guide](build-acceleration.md). To install the skill
for other projects, copy its directory to `$CODER_HOME/skills/` (default
`~/.coder/skills/`) after checking for an existing copy. Verify with `coder skills`.

- Use `make mbx-doctor`, `make build`, `make benchmark` and `make check`.
  These use MBX by default. Do not set `CARGO=mbx`. The development binary is
  `target/mbx/dev/debug/coder`; the proof build uses `target/mbx/verification`.
  Keep release paths and isolated controls independent. Run full conformance
  suites sequentially, not concurrently.
- Use `make mbx-benchmark` to compare fresh targets. Keep
  the timestamped reports, including failures. Never treat a build hit or
  estimated compiler time as a provider cache read, speedup or saving.
- Prefer MBX across trusted projects. Use the official shim for scripts that
  need `cargo`. No remote cache, test scheduler or runtime mounts.
  Isolate untrusted task code. Do not share the developer cache with Colima
  or expose it to external pull requests. Retain the normal Lean gates.

## Benchmarks and experiments

- [Context policy experiments and trace analysis](context-experiments.md)
- [Illustrated setup and measurement guide](context-benchmark.md)
- [Run a Harbor benchmark](harbor.md)
- [Browse the task registry](../benchmarks/tasks/README.md)

[Work planner design and gates](agent-plan.md): `coder plan-work` is offline Rust replay, not permission to dispatch. Keep Lean out of production. Never equate synthetic grades with live worker performance.

Check the [task registry](../benchmarks/tasks/README.md) before selecting a task.
Use `trajectory tasks list`, `tasks show 001` and `tasks validate` on the rebuilt
example. Only validated tasks may run. Never silently change a released task
definition, reuse its version or compare results from different task identities.

`--task 002` selects the scheduler (50 turns / 1,800 s); `--suite repairs`
runs `001` and `002`, doubling the number of guards relative to `--suite core`.
Select `--task 003` separately for migration. Use the staged coordinator: five
successive prompts, one session and spending guard per policy, 14 turns per
prompt and 2,400 seconds total by default. Do not concatenate prompts or expose
future requirements. Check four historical grades and 21 final observations.
Never export private `checkpoint-N.json` files.
Rehearse the selected task in Colima. Do not pool different task definitions.
For a verified live report, [reproduce the Pareto chart](../benchmarks/README.md#pricetime-pareto-chart)
with `trajectory pareto DIRECTORY`. Keep failures in cost per success. Inspect
actual history changes, not just projection counts, before attributing savings.

Keep Rust drivers, task fixtures and reproducibility instructions in
[benchmarks/](../benchmarks/README.md). Run `make benchmark` from the checkout
for offline checks. For changes to grading, capture or context behavior, update
the [Lean models](../verification/README.md) and run both verification gates
listed in [AGENTS.md](../AGENTS.md).

- Use the [four-policy ACP coordinator](../benchmarks/README.md#run-the-four-policy-acp-coordinator)
  with a fresh batch label. Rehearsals use scripted repairs, not autonomous inference.
- Match the approved authentication route. For shared Codex use `--auth codex`
  explicitly. Never substitute an API key, copy a bearer into a worker home,
  or mount a login directory into a tool container. Divide a one-task nominal
  authorization by four. Treat plan costs as API-equivalent estimates.
- Never add `--live` without explicit spending approval and a successful isolated
  rehearsal. The USD guard applies separately to each worker and can overshoot.
- Keep all attempts private, including failures and interruptions. If capture
  stops, follow the [archive recovery protocol](../benchmarks/reports/TRAJECTORIES.md#private-four-policy-acp-benchmark-archive).
  Never overwrite a batch or publish session contents.
- Verify before comparing. Report correctness first, then cost per success
  including failed attempts, measured cache reads and writes, output tokens and
  wall time. Missing telemetry is unknown; logged estimates are not invoices.
- Prefer [managed Colima](../benchmarks/README.md#colima-bootstrap-run-and-teardown)
  for isolated rehearsals. Preserve the [timestamped laboratory journal](../benchmarks/experiments/README.md)
  and results. If cleanup is blocked, investigate the evidence; never prune
  the user's Docker resources or remove private originals to force a pass.
