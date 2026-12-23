# Coder Scope: native desktop viewer

[All guides](README.md) · [Sigil design](sigil.md#4-coder-scope-two-linked-infinite-canvases) · [Verification](../verification/README.md#scope-replay)

From a source checkout on a desktop with a graphics display, run:

```sh
make scope
```

This builds and launches **`coder-scope`**, a separate Rust application using
native eframe/egui and OpenGL. It does not run Coder or execute a graph. The
examples are compiled in. No provider, login, session files, authorization,
socket, browser or Lean installation is needed at runtime. Cargo may need to
fetch build dependencies. `make build` still builds only the CLI.

## Watch the interpreter

```sh
make scope-live
```

This **developer example** pairs the read-only viewer with two local Rust
interpreter threads. It does not attach to your CLI, start a provider, use a
session, accept a program from the workspace or run Bash. The reviewed
[coder.sgl](../benchmarks/sigil/coder.sgl) is compiled in and checked against
the approved SHA-256. The control flow is real; the
[host replies and delays](../crates/coder-scope/examples/scope_live.rs) are
scripted. The interpreter is a development dependency, not part of the
standalone viewer. No discovery or external observation endpoint is opened.

1. Switch between **Run 1** and **Run 2**. Both run whether or not their tab
   is visible. The program is on the left. The right pane shows admissions
   in ID order, with **Running**, **Returned** or **Failed** states. Each
   tab has its own cursor, selection, cameras and pause state. No arrows imply
   causality, and a returned dispatch is not task acceptance.
2. Both hosts start with a cutoff. Each turn enters `Coder.auto`, invokes
   `CompactContext.measure` and returns to the caller. Click the child card
   to focus that definition. Click **Previous** or a numbered visit at the
   bottom to find an earlier page. **Latest page** follows new admissions.
3. Run 1 returns an answer on send two (38 visits, 76 notifications). Run 2
   fails at the second `Coder.ask` (31 visits, 62 notifications). **Feed
   closed** means only that observation stopped. Cost, reads, writes and token
   usage are unknown, not zero. No provider bill or saved session exists.
4. To see recovery, restart the example and **Pause view** on Run 2 before
   sequence 14. Leave it paused through the second send, then resume. Its
   48-event ring can no longer supply that prefix. **History incomplete**
   remains visible after the fresh snapshot; a finished run may have no
   remaining active cards. Run 1 retains 128 events. Closing the window
   drops the receivers; the harness still waits for both hosts to finish.

The producer consumes a bounded local queue independently of display pause.
Only the approved phase, one-based declaration and visit aliases, and lane 0
enter it. The queue can hold both notifications for all 256 possible visits
and one end marker. An unknown site, prohibited phase or full queue disables
the writer, not the graph. The viewer processes at most 128 updates per poll,
checks complete v1 frames, and updates at most 256 retained cards in pages
of 24 without relaying out the definition graph. No private session data,
control messages or credentials cross the channel. This same-process example
is not a security boundary for untrusted workers.

See [observation checks](../verification/README.md#scope-publication-and-dispatch)
and [measurement limits](../benchmarks/sigil/README.md#scope-pressure).

## Explore a definition

Choose **coder.sgl**. Program shows the [reviewed graph](../benchmarks/sigil/coder.sgl)
from the same validated `sigil_lang::Program` as `coder program graph`. The
Activity area explicitly says there is no replay. It shows the selected
site's operation, source line and links to neighbors, not execution results.
Click **Find next** with `CompactContext`, then double-click the composite
card or use **Open CompactContext** to see the summary subgraph. Select
**Coder** in the agent menu to return. **Fold exits** hides exit cards;
**Bindings** adds typed producer-to-consumer connections. The input types
come from the validator, including resolved polymorphic identities. Neither
option changes the layout. Select **bounded-loop.sgl** for a small self-loop,
a half-open guard range and its `otherwise` alternative.

## Replay the Brief illustration

**Brief is synthetic.** The viewer illustrates the successful control path
of [brief.sgl](../benchmarks/sigil/brief.sgl) and its analyst template.
Teams schemas are not executable in Sigil 0; the actual checker returns
`SG302`. These visits are neither a real session nor evidence of parallel
agent execution. The revision identifies the fixture bytes, not an approval.

1. Select **Brief / pass**, then **Replay**. Drag the slider to pause and
   inspect a time. The coordinator and both analysts use distinct lanes.
   Each column represents a start group, not a fixed number of milliseconds.
2. At **400 ms** click **Spawn Analyst**. Both visits light up. Click a
   visit to find its definition. Use the numbered chips below the panes to
   compare the two instances, elapsed time, predecessors and reported usage.
   Hover over the abbreviated revision for the full SHA-256.
3. At **1,300 ms** visit 3 has returned; visit 2 is still running. At
   **2,100 ms** both have returned. The join starts at **2,200 ms** with
   parents `[2, 3]` in input order, not completion order `[3, 2]`.
4. At **3,600 ms** the writer has returned. That is **not verified**. At
   **4,200 ms** validation passes. Switch to **Brief / fail** at that cursor:
   only the validation outcome changes. The panes, selection and graph
   positions stay put. This is the failure comparison for [review C2](../benchmarks/figures/sigil-scope.svg).
5. **Brief / interrupted** illustrates a separate denial at 800 ms, a retry
   at 1,000 ms, a sibling waiting at 1,300 ms and cancellation at 1,800 ms.
   The retry is not a successful dependency. No join or validation follows.

Each pane has its own camera. Drag to pan, wheel or pinch over a pane to
zoom about the pointer, or click it and use the arrow keys. **Fit** or the
Home key frames the graph; the **Home** button restores the origin at 100%.
Use **Stack panes** for a vertical split. **Follow** tracks the latest visible
start; manual navigation turns it off. Playback changes only the display.

The two synthetic analyst receipts each report 40 input tokens **including**
eight cache reads, two output tokens and unknown cost. Unreported metrics
are unknown, not zero. The viewer does not estimate a price or infer savings.
It never displays a final receipt before that visit ends.

## Limits

`make scope` still has only synthetic replays and checked definitions.
`make scope-live` observes only the two bundled fixtures. Neither supports
attachment to a production session, automatic launch, arbitrary file import,
editing, minimap, persistent history or execution controls.
No `--scope` switch is available on the CLI yet.
