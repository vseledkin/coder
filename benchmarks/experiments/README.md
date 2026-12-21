# Laboratory journal

The [lab runner](../trajectory/lab.rs) writes one directory per coordinated
experiment. The path `benchmark/experiments/` points here as well. Directory
names start with the UTC record creation time (`YYYYMMDDTHHMMSSmmmZ`) and a
random ID. Each attempt also carries its original start timestamp, so importing
a prior rehearsal does not change when the measurements were taken.

- `journal.jsonl` is an append-only sequence of timestamped lifecycle events.
  A blocked teardown leaves the originals in place. Repeated teardown appends
  events, never a replacement journal.
- `results.json` is a write-once numeric and categorical report. It identifies
  the task, model, effort, fixture, Coder build, image, limits, grades, public
  and held-out checks, usage, wall time and archive status. `live: false` means
  the provider replies and usage were scripted. Never rank policies from these
  measurements. Logged costs are not invoices.
- The private batch's `experiment.json` links back to this directory. Keep
  personal paths, raw sessions, logs, transcripts, candidate code, private notes
  and credentials out of this tree. Review reports before sharing. The runner
  never commits, uploads or expires records.

## 2026-12-21 — Colima isolation and retention

**Question:** Can an isolated rehearsal finish without leaving duplicate
workspaces, while preserving independently replayable sessions and grades?

**Setup:** macOS ARM64, Colima default Docker profile, Linux ARM64 Rust 1.100.1,
scripted loopback provider, four concurrent Coder ACP sessions per repetition.
A synthetic isolation probe checked that the worker had only loopback networking,
no effective capabilities, no provider credential or Docker socket, and could
not read the sibling workspace, archive or grader markers. Only the workspace
change survived between containers.

| UTC record | Condition | Outcome |
| --- | --- | --- |
| [18:31:59](20261221T183159045Z-6cb24397ee3a4918bbf93454c93b81b8/results.json) | Import and teardown of an existing rehearsal | Sealed evidence still verified after removing scratch. |
| [18:32:22](20261221T183222330Z-708b8698e47f447a8b57b0f068b2b02b/results.json) | Running Colima and cached image | Both borrowed resources remained available. |
| [18:33:02](20261221T183302585Z-12de3f434b1243e59d683b0f740bebe0/results.json) | Stopped Colima and missing native image | Bootstrap pulled the pinned image. Teardown released the image and stopped the VM. |

**Result:** 12 sealed attempts, 14/14 held-out checks on each scripted repair.
All three batches could be compared with Colima stopped. No paid requests.
This establishes workflow behavior, not autonomous repair quality or savings.

## 2026-12-21 21:07 UTC — Task registry rehearsal

The [first versioned report](20261221T210756115Z-0742b7f719bc47ab978e015983553055/results.json)
records task `001`, version 1, from `run --suite core`. All four local scripted
workers passed. The [lab journal](20261221T210756115Z-0742b7f719bc47ab978e015983553055/journal.jsonl)
records preservation and cleanup. The schema 2 identity matched `tasks show 001`;
comparison with an unversioned batch was refused. This exercised task selection,
not live inference. See the [registry](../tasks/README.md) for versioning rules.

## 2026-12-21 21:39 UTC — Local compiler reuse

[Measurements](20261221T213908963Z-e5b0cc71-9d30-46d0-9ed1-32d8c627efd8/results.json) · [Journal](20261221T213908963Z-e5b0cc71-9d30-46d0-9ed1-32d8c627efd8/journal.jsonl) · [Reproduce](../../doc-for-human/build-acceleration.md#reproduce-the-comparison)

`make mbx-benchmark` produces a separate `build-reuse-v1` schema, **not** a
policy batch. Its five phases record fresh-target wall time, individual worker
durations and selected MBX counters. The local warm pair took 7,470 ms versus
23,287 ms for the ordinary Cargo pair. Both workers reported 350 hits each.
The cold single build took longer than plain Cargo. No inference or grading
was timed. Preserve incomplete journals as well as completed trials.

## 2026-12-21 21:57 UTC — MBX default and Rust 1.100.1

The [first control](20261221T215711621Z-b5eba3ee-b64f-4c10-b515-487b82cde431/results.json)
failed. The standalone runner launched the selected Cargo directly but resolved
`rustc` in a dependency with its own Rust 1.83.0 pin. The runner now selects
the compiler alongside Cargo for both arms before changing directories. No
additional compiler was installed. In the [completed retry](20261221T215743795Z-4a39fba8-12cf-4803-b2ab-62bb89f63ad7/results.json),
Cargo and rustc were 1.100.1 and MBX was 2.5.1. Each warm worker reported
350 hits. Both [failed](20261221T215711621Z-b5eba3ee-b64f-4c10-b515-487b82cde431/journal.jsonl)
and [successful](20261221T215743795Z-4a39fba8-12cf-4803-b2ab-62bb89f63ad7/journal.jsonl)
trials retained their journals and removed temporary build storage.
