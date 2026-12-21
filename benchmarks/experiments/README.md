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
