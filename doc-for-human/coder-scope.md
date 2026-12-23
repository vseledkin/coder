# Coder Scope: offline desktop viewer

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

Unlike the mockup's proposed Live badge, this version always identifies
synthetic activity or a checked definition without activity. It has no
connection to a running session, automatic launch, arbitrary file import,
editing, minimap, persistent history or execution controls. The displayed
cards and labels are small-fixture views, not a measured performance claim.
No `--scope` switch is available on the CLI yet.
