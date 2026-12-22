# Work planner: synthetic replay protocol

[Architecture, proof boundaries and milestones](../../doc-for-human/agent-plan.md) · [CLI workload](../work_planner.rs) · [Model](../../verification/Coder/WorkPlanner.lean)

This is a deterministic test of the actual Rust command, not an experiment
on model quality. No worker runs and the supplied milliseconds are not a
measurement. `plan-work` reads an array and returns a trace for every entry.

## Reproduce the gates

From the repository root, with the pinned toolchain and MBX:

```sh
./scripts/mbx-cargo build --locked --release --bin coder --example work_planner
env -i PATH='' ./target/release/coder plan-work < benchmarks/planner/example.json
env -i PATH='' ./target/release/examples/work_planner ./target/release/coder
make lean-verify-model
make lean-verify-implementation-conform-to-model
```

`work_planner` supplies inputs, starts Coder with a cleared environment and
encodes the final observed state of each trace as one numeric row. It does not
call the planner implementation directly. The 48 cases, in observation order:

| Rows (1-based) | Focus |
| --- | --- |
| 1–10 | Four-worker wave, serial paid merge, capacity, missing worker/merge telemetry, zero slots and local-only mode |
| 11–19 | Deadline, money and quality limits, cost versus latency weighting |
| 20–27 | Cold and warm reads, invalid cache partitions, both write durations and a price tier switch |
| 28–33 | Empty set, authorization, missing forecast, invalid quality and mixed alternatives |
| 34–48 | Price surprise, success, retry, terminal absorption, stale or premature verdict, missing calls, time and cost overruns, ticket exhaustion, two-call settlement |

Rows encode ready `[0,tickets,money,ms]`, running `[route,ticket,cost,ms,risk_bp]`
(routes 1 local, 2 solo, 3 advised, 4 parallel), checking `[5,ticket,money,ms]`,
passed `[6]` and stopped `[7]`. The implementation gate checks equality with
`Coder.workPlanner` and rejects a changed row 2 charging 160 instead of 188.
The examples use synthetic integer rates, not a real provider's USD prices.

## Separate width-boundary smoke test

Use [example.json](example.json) as a template. For each width W, keep only
the first event and only its parallel proposal. Repeat its first worker W
times; use the same call as `merge`. Set slots to W, money to `28 × (W+1)`
and milliseconds to 15. The worker's 10 inputs include 8 reads, no writes and
one generated token: `2 × 4 + 8 × 1 + 1 × 12 = 28`. The forecast is 6 ms for
the concurrent wave, 6 ms for the merge and 3 ms overhead. Repeat each case
with exactly one change: one fewer slot, one less money unit, or null reads
for the final worker. Expect a stop in each case. These 24 release smoke cases
are separate from the 48 conformance rows, not additional Lean comparisons.

| Workers | Calls including merge | Quoted price units | Quoted ms | At limit | Invalid variants stopped |
| ---: | ---: | ---: | ---: | --- | ---: |
| 2 | 3 | 84 | 15 | Running | 3/3 |
| 4 | 5 | 140 | 15 | Running | 3/3 |
| 8 | 9 | 252 | 15 | Running | 3/3 |
| 16 | 17 | 476 | 15 | Running | 3/3 |
| 32 | 33 | 924 | 15 | Running | 3/3 |
| 64 | 65 | 1,820 | 15 | Running | 3/3 |

This fixture tests **admission for an isolated proposal**. It assumes perfect
overlap and deliberately equal worker durations. It does not show that a real
64-worker team can run in 15 ms or that larger teams are preferable. Test
actual startup skew, cache disruption, contention and merge failure separately.
