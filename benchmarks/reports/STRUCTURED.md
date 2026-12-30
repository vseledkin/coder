# Structured journal: a Rust repair and a shipping decision

One low-effort Codex call per view. One request batches two independent tasks:

1. Restore two expressions removed from [Coder's actual cache partition](../../src/usage/partition.rs)
   and predict the results of one valid case and two inconsistent cases.
   Score the explicitly required syntax (ignoring whitespace) and predictions
   separately. Never execute generated code.
2. Choose the cheapest shipment for 11 units under a $160 ceiling and a four-day
   deadline. Quotes changed mid-journal. B costs $125 but takes five days;
   A costs $142 and beats C at $149. Require both the letter and total.

The [runner](../context_once/structured.rs) creates a controlled
11-record journal, including archived diagnostics, old quotes, unrelated work
and detail samples. The host supplies dependencies and the core/detail split.
Each view is a **benchmark-side** transformation sent through the same Coder
`full` policy, not a new global CLI policy. No assistant-written notes, previous
model calls or tools. The question and answer format are identical. The
[Lean fixture](../../verification/Coder/MemoryTrial.lean) predicts that the first
four views retain every required key and the last one does not.

| View | What Coder receives |
| --- | --- |
| Full | All records and detail samples in journal order |
| Latest | Last write per key, excluding revision-stale records |
| Slice | Latest restricted to roots and transitive dependencies |
| Core | Slice without the optional diagnostic samples; IDs remain |
| Tail | Last four unfiltered records; negative control, missing source and deadline |

## Reproduce

```sh
make lean-verify-model
make lean-verify-implementation-conform-to-model
./scripts/mbx-cargo build --locked --release --bin coder --example context_once
./target/release/examples/context_once --coder target/release/coder --structured --model gpt-6.3-astra
```

Default: local loopback, numeric receipts, no model inference. Only append
`--live` to authorize five real Codex requests. Inspect a private trial locally
with `target/release/coder trace --task DIRECTORY/core --request 1`. Do not
publish session material. The runner disables retries and requires one complete
usage event per view. Provider time excludes local startup; wall time measures
CLI submission through process exit, excluding prompt assembly and trace checks.

## Live results

`gpt-6.3-astra`, Codex sign-in, low effort. Five requests in the order shown,
zero cache hits. All amounts are API-equivalent estimates, not account charges.

| View | Exact Rust repair | 3 predictions | Shipping | Input | Output | USD | Provider s | Wall s |
| --- | --- | --- | --- | ---: | ---: | ---: | ---: | ---: |
| Full | pass | pass | pass | 1470 | 39 | 0.013320 | 2.363 | 2.426 |
| Latest | pass | pass | pass | 990 | 39 | 0.009480 | 2.366 | 2.417 |
| Slice | pass | pass | pass | 771 | 39 | 0.007728 | 2.334 | 2.389 |
| Core | pass | pass | pass | 365 | 39 | 0.004480 | 2.735 | 2.790 |
| Tail | fail | fail | fail | 844 | 24 | 0.007712 | 2.039 | 2.092 |

All five estimates agree with `Coder.Pricing.estimate` at 8 microdollars per
uncached input token and 40 per output token: 4,440 input + 180 output =
$0.042720. The first four replies had identical output counts. Relative to
Full, replacing obsolete facts saved 480 input tokens, dependency selection
another 219, and omitting detail samples another 406. Core saved 75.2% of
input and 66.4% of estimated cost but took 0.372 s longer. Slice was only
0.029 s faster than Full. One sample per view cannot establish a speed winner.
Tail retained 844 input tokens yet lost required evidence: it did not solve
either task. A `?` due to missing data also counts as incomplete, not as
proof of a hallucination.

This tests *using* a structured journal, not extracting dependencies from raw
conversation or autonomously editing a repository. The coding task is based
on real source; the shipping task and timing samples in the prompts are
synthetic. All five views batch both tasks; there is no unbatched latency
baseline. Prefer starting with host-known invalidation and removing optional
details only where the host can identify sufficient fields. Keep the original
journal available for future queries that need different evidence.
