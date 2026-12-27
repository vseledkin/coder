# Five policies: observed Coder requests

This is an **offline smoke test**, not a quality, speed or price ranking.
The [Rust comparison driver](../context_compare.rs) ran the Coder
executable against a local fixture. The fixture returned `Ready`, then
`Failure reproduced.`, then a predetermined patch letter. When the request
asked for a note it appended `⏮mock fact⏭`. No inference was performed.

Each row summarizes the chronological `input` messages reconstructed with
`coder trace SESSION_ID --request N`. Both tasks (duplicates and words) gave
the same shapes. All 30 requests passed `coder trace SESSION_ID --verify`.
System instructions and request metadata are not included here.

| Policy | Request 1 | Request 2 | Request 3 |
| --- | --- | --- | --- |
| Full | Requirement | Requirement → Reply 1 → Log | Requirement → Reply 1 → Log → Reply 2 → Question |
| Marked | Requirement | Note 1 → Log | Note 1 → Note 2 → Question |
| Rolling | Requirement | Note 1 → Log | Note 2 → Question |
| Hybrid | Requirement | Requirement → Reply 1 → Log | Requirement → Reply 1 → Log → Note 2 → Question |
| Selective | Requirement | Requirement → Reply 1 → Log | Requirement → Reply 1 → Note 2 → Question |

- **Requirement**: the initial user message with the Rust function's rules.
- **Log**: repeated diagnostic text supplied as the second user message, not a Bash result.
- **Question**: the final user message asking which patch satisfies the requirement.
- **Note**: one projected assistant message; the fixture used the same body each time.

Hybrid pins the original user messages, so even the verbose log remains. The
first reply was not worth replacing on its own. Selective skipped the small
first exchange but requested a note for the large second exchange. The separate
[CLI tests](../../tests/cli/context_policy.rs) also cover Bash, recall, transcript edits
and projection across restarts.

For a live run with a model you choose, see the [guide](../../doc-for-agent/context-experiments.md#compare-the-five-policies).
`optimized.log` is from the earlier **two-policy** serialization microbenchmark,
not this test. Never commit live session data or provider traces.

## Private four-policy ACP benchmark archive

The [Rust coordinator](../trajectory/coordinator.rs) implements this protocol
with [trajectory run](../README.md#run-the-four-policy-acp-coordinator). Only
`run --live` requests paid inference. For manual orchestration, use the
following explicit `begin` and `seal` steps instead.
Coordinated runs automatically save [timestamped results and a journal](../experiments/README.md)
and preserve private `submissions.json` before removing verified scratch files.
Manual registration alone does not authorize workspace cleanup.
Normal `coder` invocations do not automatically create this second copy.
Use `gpt-6.1-sol`, `medium`, and one of `full`, `core`, `economic`, `adaptive`.
Never repurpose real user sessions as fixtures. Keep the budget and live
provider authorization separate from local archive verification.

```sh
./scripts/mbx-cargo build --locked --release --bin coder --example trajectory --example cache_replay
rec=./target/release/examples/trajectory
# Set FIXTURE_SHA256 to fixture_sha256 from usage_repair prepare.
batch=usage-repair-r01
policy=adaptive
```

1. Use the same Coder home and exact optimized Coder build throughout the
   batch. Run each policy on its own copy of the same trusted fixture. Keep
   the starting fixture, test suite, grading procedure and timing controls
   fixed. Set the selected policy on `coder acp`, not just on the archive.
2. **Before** sending `session/prompt`, take the ID from `session/new` and
   pipe it to the recorder privately. The variable below is supplied by the
   coordinator, not a literal to paste into source or a public transcript.
   If registration fails, do not dispatch.

   ```sh
   printf '%s\n' "$SESSION_ID" | "$rec" --batch "$batch" begin --policy "$policy" --fixture-sha256 "$FIXTURE_SHA256"
   ```

3. After the attempt, disconnect the ACP writer, independently grade the
   workspace, then seal **every** slot, including failures. `GRADE` is one
   of `passed`, `failed`, `interrupted`, `unscored`. The recorder stores that
   label, not proof of correctness. Keep the fixture revision and candidate
   patch/independent grader evidence separately. It does not copy workspaces.

   ```sh
   "$rec" --batch "$batch" seal --policy "$policy" --grade "$GRADE"
   ```

   A missing response or failed replay can return nonzero **after** preserving
   partial files. Never delete the source session on a capture error. A
   pending slot can be sealed after its writer stops. A sealed slot cannot be
   overwritten. Preserve failed trials and assign a new batch to repetitions.
4. Before cleanup or comparison, verify the entire batch. It fails on missing,
   pending, changed, incomplete, duplicate-session, mixed-build, mixed-fixture or unscored
   evidence. A failed task can have a perfectly valid archive. Keep its spend
   in the numerator when analyzing cost per success. No status permits assuming
   that missing reads or unknown costs are zero.

   ```sh
   "$rec" --batch "$batch" verify
   ```

Archives live under `${CODER_HOME:-$HOME/.coder}/benchmark-trajectories/`
**outside this repository**, in `<batch>/<policy>/`. Each contains a private
`plan.json` and `evidence/` with file hashes, timestamps, independent grade,
`trace/run/{requests,blobs}.jsonl`, `sessions/run/transcript.json`, the
chronological `sessions/run/log/journal.jsonl` and available `log/outputs`.
Use output basenames under the archived `log/outputs`, not original absolute
paths in journal entries. The journal includes usage, tool calls, projection
receipts, recoveries and terminal events. Trace responses represent Coder's
recorded provider payloads, not raw HTTP headers, network packets or hidden
reasoning. No authentication database, project config or session `.state`
is copied. Prompts and tool logs may themselves contain sensitive data:
keep all files private. No upload, external backup or retention expiry is
performed. Checksums detect corruption, not adversarial replacement of the
archive and its checksums. Do not run agents on untrusted content with access
to your archive; local mode bits are not a sandbox against the same user.

Recheck an archived attempt without the original workspace or another model call:

```sh
run="${CODER_HOME:-$HOME/.coder}/benchmark-trajectories/$batch/$policy/evidence/sessions/run"
./target/release/coder trace --task "$run" --verify
./target/release/examples/cache_replay analyze --journal "$run/log/journal.jsonl" \
  --model gpt-6.1-sol --verify-lean
```

Keep analysis local. For private request inspection, use `coder trace --task
"$run" --request N --output PRIVATE_FILE` rather than printing bodies. Do not
publish session IDs, traces, journals, outputs, or unredacted diagnostics.
