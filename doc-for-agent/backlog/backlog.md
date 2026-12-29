# Coder readiness backlog

Review baseline: `cc2dc27` on 2026-12-14. The Browser and Desktop apps are
excluded. Terminal features, OAuth callbacks, HTML exports, ACP, MCP and
Harbor are in scope.

Use the stable `CODER-NNN` IDs when referring to work. Keep the IDs when
reordering items. When closing an item, check its box and append the
commit and verification evidence. Open boxes include missing evidence
as well as confirmed defects.

The [whole-system Lean plan](lean-system-plan.md) is paused. Its numbered
proof milestones are tracked separately from the `CODER-NNN` items below.

## P0 · Extend the integrated Lean product model

[Product.lean](../../verification/Coder/Product.lean) follows one
standalone HTTP task through 11 launches. It covers startup, locking, model
requests, retries, turn limits, Bash authorization, history and counters
across exits. The [Rust journey](../../tests/cli/product.rs) measures the
result. A second journey follows a terminal session across two processes.
For each item, connect the behavior to the product state and compare the
Lean prediction with an observed run through the relevant product interface.

- [x] **CODER-001** — Terminal interaction. Drop a screenshot with spaces in
  its path, submit the first message, interrupt a reply and continue. Check
  attachment identity, draft recovery, prompt order and session survival.
  Completed in `3740e60`. The [Lean model](../../verification/Coder/Interactive.lean)
  predicted all four turns. Five [PTY runs](../../tests/cli/terminal_product.rs)
  produced identical observations. Lean rejected a substituted screenshot
  in the resumed request.
- [ ] **CODER-002** — Authentication. Exercise sign-in, expiry, refresh and
  sign-out with a local provider. Check which requests are permitted and
  which credential state survives restart. See [Login](../../verification/Coder/Login.lean).
- [ ] **CODER-003** — Provider switching. Change endpoint and protocol, then
  resume. Check transcript conversion, model options, account aliases and
  credential isolation against [catalog cases](../../tests/cli/catalog.rs).
- [ ] **CODER-004** — ACP lifecycle. Create, prompt, cancel, reload and
  continue an editor session. Check tool execution counts and replay order
  across the handoff. See [ACP tests](../../tests/cli/acp.rs).
- [ ] **CODER-005** — MCP lifecycle. Exercise discovery, invocation, worker
  failure, reconnect and removal. Check binding ownership and ensure a
  reconnect cannot duplicate a tool effect. See [Binding](../../verification/Coder/Binding.lean).
- [ ] **CODER-006** — Context compaction. Trigger compaction, interrupt it
  and resume. Compare the saved transcript, tool pairs, next request and
  accounting with [Compaction](../../verification/Coder/Compaction.lean).
- [ ] **CODER-007** — Git and snapshots. Model a worktree edit, conflicting
  rewind, confirmation and undo. Compare actual file contents and preserved
  local changes with the prediction. See [snapshot tests](../../tests/cli/snapshots.rs).
- [ ] **CODER-008** — Usage and billing. Carry cumulative charges, missing
  usage and spending limits across a provider switch and restart. Check
  displayed totals and whether the next request is allowed. See
  [Spending](../../verification/Coder/Spending.lean).
- [ ] **CODER-009** — Harbor. Connect the existing [accounting checks](../../verification/Coder/Accounting.lean)
  to the product journey. Compare the task transcript, tool effects, stop
  reason and published usage for all seven baseline scenarios.
- [ ] **CODER-010** — Review the Rust tests without direct Lean predictions.
  Start with the groups below. Add independent predictions for meaningful
  behavior and record which assertions need real process or I/O coverage.
  Keep regression tests until equivalent coverage is demonstrated. See
  [what each test contributes](../../verification/README.md#what-each-test-contributes).

## P1 · Recovery, coverage and automation

- [ ] **CODER-011** — Model concurrent clients, cancellation and crashes
  between tool execution and persistence. Test competing writers and
  interrupted recovery. Verify exclusive ownership, ordered history and
  that recovery never silently repeats a completed command.
- [ ] **CODER-012** — Map every in-scope Freehand requirement to its Coder
  implementation, test and Lean evidence where available. Record omissions
  and intentional differences explicitly. Start with the
  [comparison suites](../parity-tests.md).
- [x] **CODER-013** — Add continuous integration for both Make commands
  below. Demonstrate an isolated model run without Cargo, a passing
  conformance run and a failing run for a changed prediction. Report
  whether the optional reference suite ran.
  Implemented in `7874e9d`. The [workflow](../../.github/workflows/verification.yml)
  passed actionlint. Local checks audited 331 declarations with Rust absent,
  ran 500 Rust tests and 11 reference tests, and rejected an altered
  terminal fixture. Hosted job results are tracked in GitHub Actions.
- [ ] **CODER-014** — Automate the separate Harbor checks where their
  dependencies are available. Report native and Docker results separately
  and distinguish a skipped environment from a pass. See the
  [Make targets](../../Makefile).
- [ ] **CODER-015** — Cross-reference the 125 baseline [Freehand defects](https://github.com/vseledkin/coder/blob/aa29271d58f0120cc1131a4bab7147b9df7566a8/freehand-bugs.md)
  with Coder regression tests. Add missing cases and record why Coder
  deliberately differs from the reference for each defect.

## P2 · Terminal compatibility and live validation

- [ ] **CODER-016** — Restore the `context_bar` preference. Freehand reads
  `line`, `wide` and `block` in `src/freehand/ui.py` and defaults to `wide`.
  Coder's [context ruler](../../src/terminal/ruler.rs) ignores this setting.
  Test all three styles, missing and invalid values, narrow terminals and
  compaction. Preserve Coder's usage, reserved-space and threshold indicators.
- [ ] **CODER-017** — Validate live provider configurations. Record which
  providers, credential flows, deployment settings and subscription usage
  displays were actually exercised. Keep untested combinations visible and
  redact secrets from evidence.
- [ ] **CODER-018** — Extend ACP compatibility beyond the tested SDK clients
  and Neovim. Record editor and protocol versions, then exercise session
  creation, tool updates, cancellation, reload and continuation in each.
- [ ] **CODER-019** — Validate Harbor on additional task images. Record the
  image, execution user, task result, stop reason and usage. The seven
  existing scenarios establish behavior in the tested environments only.
- [ ] **CODER-023** — Voice input release. Ship `coder-voice` in release
  archives and the Homebrew formula with its license notices, build it in
  CI, confirm the macOS microphone entitlement on a signed build, publish
  the `models-v1` model asset and measure q5_0 latency and accuracy on
  macOS and CPU-only Linux. See [voice.md](../voice.md#not-done-yet).

## Long-term proof objective

- [ ] **CODER-020** — Establish a formal connection between the Rust
  implementation and Lean transitions. Start with one end-to-end path,
  state assumptions about Rust semantics, compilation, I/O and scheduling,
  and track the remaining unproved paths. Keep this item open until the
  claimed implementation scope is covered. See the
  [proof boundary](../../verification/README.md#replay-and-trust-boundary).

## Catalog evidence

- [ ] **CODER-021** — Extend [provider verification](../../verification/README.md#model-catalog-and-external-evidence)
  beyond OpenAI. On 2026-12-15 the Google records for `gemini-2.5-pro`,
  `gemini-4-argon` and `gemini-4-carbon` in [models.dev](https://models.dev/)
  disagreed with the generic table on base input and output rates.
  Moonshot AI differed for `kimi-k2.6`, `kimi-k2.7-code` and `kimi-k3`.
  Verify the specific endpoint, region, service tier, effective dates and
  context breakpoints against each publisher. Add reviewed profiles and
  Lean comparisons for the applicable routes. Preserve gateway estimates
  separately. An ID match alone gives no assurance about the rate.
- [ ] **CODER-022** — Represent more than one context price breakpoint.
  The current sync rejects a price with multiple context breakpoints.
  Test a three-region schedule at each boundary and one token above it
  across cost estimates, compaction and the terminal ruler.

## Evidence at the review baseline

The agent loop, image attachments, cross-client session recovery, MCP,
Git and worktrees passed the selected checks. ACP was exercised with SDK
clients and Neovim. Seven native and seven Docker Harbor trials passed.
These results cover the [documented scenarios](../parity-tests.md).

Run the two independent checks from the repository root.

```sh
make lean-verify-model
make lean-verify-implementation-conform-to-model
```

The model audit checked 326 declarations. Conformance checked 499 Rust
results on macOS, 11 additional reference results, 90 behavior comparisons
and 28 complete Rust files against Lean renderings. All 87 deliberate
changes were rejected.

The [test plan](../../verification/rust-tests.txt) assigns each direct
observation to one test in its third column. Of the 499 tests, 90 owned
observations and 409 relied on their Rust assertions. One observation can
cover many scenarios. These counts do not measure the percentage of code
proved correct.

| Selected test group | Core Rust tests | Direct observation owners |
|---|---:|---:|
| ACP | 20 | 1 |
| Terminal | 109 | 18 |
| Runtime | 59 | 11 |
| Gateway | 24 | 3 |
| Catalog | 15 | 2 |
| History | 18 | 6 |
| Statistics parity | 8 | 1 |
| Vertex | 7 | 0 |
