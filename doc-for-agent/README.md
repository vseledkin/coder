# Coder agent documentation

Start with the [project instructions](../AGENTS.md) and the
[numbered backlog](backlog/backlog.md). Use the Coder item ID in tests,
commits or follow-up discussions when it helps identify the work.

The [comparison guide](../doc-for-human/parity-tests.md) explains how to test
Coder against Freehand. The [Freehand bug log](../freehand-bugs.md) records upstream
defects to avoid reproducing in Coder.

For user-facing changes, update the relevant [human guide](../doc-for-human/README.md)
alongside the code. Keep the root README short and follow the
[documentation checks](../doc-for-human/development.md#maintain-the-guides).

## Context benchmarks

Keep Rust drivers, task fixtures and reproducibility instructions in
[benchmarks/](../benchmarks/README.md). Run `make benchmark` from the checkout
for offline checks. For changes to grading, capture or context behavior, update
the [Lean models](../verification/README.md) and run both verification gates
listed in [AGENTS.md](../AGENTS.md).

- Use the [four-policy ACP coordinator](../benchmarks/README.md#run-the-four-policy-acp-coordinator)
  with a fresh batch label. Rehearsals use scripted repairs, not autonomous inference.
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
