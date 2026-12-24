# Coder Scope: native desktop viewer

[All guides](README.md) · [Sigil design](sigil.md#4-coder-scope-two-linked-infinite-canvases) · [Verification](../verification/README.md#scope-replay)

Open **Sessions** with `coder coderscope` or type `/coderscope` in a chat.
[Watch a terminal chat](#watch-a-terminal-chat) to see real execution.

For **developer examples only**, run from a source checkout:

```sh
make scope
```

This builds and launches a separate `scope_examples` window using native
eframe/egui and OpenGL. It does not run Coder or execute a graph. The
examples are compiled in. No provider, login, session files, authorization,
socket, browser or Lean installation is needed at runtime. Cargo may need to
fetch build dependencies. `make build` still builds only the CLI.

## Appearance

At the top right choose **Light** (sun), **Dark** (moon), or **System**
(monitor). The active icon is accented without an outline. Use Tab to reach
the switch and the arrow keys to move between choices.
System follows the desktop and falls back to dark when the OS gives no
preference. Both graph canvases, the expanded view, the session list and
floating controls use the same appearance.

A window with a private Coder home remembers your choice in `.scope-theme`.
The file contains only the appearance code, not your session selection or
any Coder configuration. Offline fixtures without a browser keep the change
in memory only.

![Light mode before a terminal connects, with sample saved metadata](../benchmarks/figures/scope-light.png)

## Open Sessions

Run `coder coderscope` from a shell, or type `/coderscope` inside Coder.
Both request the same window for your `CODER_HOME` (default `~/.coder`).
In an eligible Sigil terminal, **`/coderscope` also starts live observation**,
even during an answer. It is a local command, not a prompt. The shell
subcommand and ordinary native chats open **Sessions** only. Until a terminal
connects, the viewer shows **No live session** and the footer reads **Not
connected**. You can still browse saved sessions. The first terminal opens
its graph automatically. The `make scope` examples window is independent:
it never reads saved sessions or accepts live feeds.

To make the viewer available when closed, install it separately from a trusted
checkout with `make install-scope`. Use a Coder CLI built from this revision.
Both `coder-scope` and `coder-scope --sessions` open Sessions. Installation
is never automatic. Coder looks for `coder-scope` or `coderscope` in the account's
`.cargo/bin` and `.local/bin`, then `/opt/homebrew/bin`, `/usr/local/bin`
and `/usr/bin`. It checks owner, permissions and resolved paths, not `PATH`
or project configuration. It rejects group- or world-writable installations.
These checks are not code signing or isolation from other software you run.

![Sessions before a terminal connects, with sample saved metadata](../benchmarks/figures/scope-sessions.png)

- Click the panel icon beside **Sessions** in the lower-left footer or press
  **Cmd+B** on macOS / **Ctrl+B** on Linux to
  collapse or reopen it. Drag the three-dot splitter to change its width.
  The panel starts at 280 points and remembers its width within the window.
- **Refresh** rescans the latest 100 local sessions. Filter by ID or choose
  **Interactive only**. Repeating the command reveals the panel, clears
  filters and requests focus. The OS controls whether focus is granted.
- Click anywhere on a **Terminal sessions** row to switch to that live graph.
  The **Live** label matches the one in your Coder terminal.
- Click anywhere on a **Saved sessions** row for its ID, update time and
  saved interactive/agent flags. Use **Copy ID** or **Copy command** to
  resume it yourself in a terminal. Scope doesn't run the command. Click
  **Back to sessions** (or **Back to graph** if a feed exists), press Escape
  or select a live row to leave the detail view.
  A saved ID alone cannot identify a live feed or reconstruct its history.

![Saved-session details with an example resume command](../benchmarks/figures/scope-saved.png)

For the session list, the viewer reads only `sessions/ID/session.json`, not transcripts, prompts,
logs, configuration or credentials. It does not display titles or paths.
It skips nonstandard IDs, mismatched metadata, invalid timestamps, linked
files and metadata larger than 64 KiB. The Coder home must be owner-only.
The empty `.scope-window` file holds an OS lock; a timestamp change requests
refresh, not access to a session. It carries no data or authority. The lock
is released automatically on exit. Without an accessible home, graph-only
browsing still works. The separate live fixture does not join this browser.

## Watch a terminal chat

For a local, full-screen Sigil chat, use a matching CLI and
installed viewer from a trusted checkout. Installation is optional for Coder,
but required for this mode even if the standalone browser is open.

```sh
make build
make install-scope
./target/mbx/dev/debug/coder --session-program benchmarks/sigil/coder.sgl --scope on
```

For **Bash** use the terminal agent instead of `--session-program`:

```sh
./target/mbx/dev/debug/coder --terminal-program benchmarks/sigil/coder.sgl --allow-bash --scope on
```

**Bash is not sandboxed.** Commands run with your account's permissions,
including access to your files and other same-account processes. Use only a
trusted workspace and trusted inputs. Scope cannot approve commands or
isolate the shell. It shows `Coder.tools` and timings, not commands or output.
`/tools` can turn Bash off and back on in the original chat without stopping
observation. The grant and the feed do not transfer to another chat.
`--session-program` remains tool-free.

This uses your normal Responses connection. **Sending a prompt can incur
provider charges.** To test without a provider, use `make scope-live` instead.
No observer starts by default. With either profile you can also type
`/coderscope` to observe the current chat. During a turn, the graph starts
with the currently open visits; it does not reconstruct earlier activity.
Repeat the same command to reopen the viewer without restarting the feed.
`--scope off` disables live attachment for that invocation.

![Two local test terminals in one native Scope window, with dispatch times and session usage](../benchmarks/figures/scope-terminal.png)

### Switch and reconnect

1. Use a private `CODER_HOME` (owner-only, e.g. mode 0700). Close older or
   checkout-only viewers first. The installed viewer and relay must run from
   the same executable. Start a second terminal with the command above using
   the same Coder home. Each chat prints a random **Live** label, not its
   saved session ID. Use that label in **Sessions → Terminal sessions**.
2. Click either row to switch. Each has its own cameras, selection
   and **Pause view**. The other chat keeps running.
   Up to 16 feeds can be displayed; at
   capacity a new feed can replace a closed one, not an active one.
3. Close Scope while Coder continues. Run `coder coderscope` or type
   `/coderscope` in a terminal to reopen it. Relays for still-open chats
   reconnect automatically with their labels and up to 2,048 buffered
   packets. The desktop displays the latest 256 visits and flags incomplete
   history. This is in-memory only; a fresh desktop resets camera positions.
4. If a connection breaks while Scope is open, **Reconnecting…** appears
   in the lower-right footer.
   The relay retries automatically. If the relay itself exits, the terminal
   pairs a replacement in the background. After four seconds **Reconnect**
   lets you reopen the local listener without restarting Coder or the window.
   A matching feed resumes in place, preserving selection, pan and zoom.
   A missing range beyond the replay window is marked **History incomplete**.
5. Switching to a different chat with `/new` or `/resume` ends the binding.
   **Reconnect** cannot revive a closed chat, override permissions or recover
   events that were never recorded.

### Read a live graph

The footer spans the window, including in expanded mode. Its left side shows
Sessions and the selected terminal label. The right side distinguishes
**Connected**, **Connected · Running** and **Connected · Paused view** from
a lost or closed feed. Saved details show **Offline**, not the connection
behind them. Opening Sessions from an expanded graph restores the split view.

- Activity is one continuous graph across prompts. Live updates do not move
  your camera. A spinner marks the current visit and the matching visible
  definition. If the visit is outside Activity, click **Go to active node**
  to center it without changing zoom. This also works in expanded mode.
  No spinner is shown while paused, interrupted, or between turns.
- `Running` at `Coder.ask` means the send has not returned. It does not
  reveal provider-internal status. Click the latest visit to locate it in
  both panes. `Returned` is not verification. **Feed closed** is an explicit
  end of observation, not task success. **Disconnected** leaves last-known
  cards visible; they may no longer be current.
- Times are elapsed dispatch durations on the terminal's monotonic clock.
  Composite time includes children. Iterations count observed entries into
  `Coder.edit` after turn admission, not retries or physical requests. An
  incomplete count is a lower bound. **Pause view** does not pause Coder.
- **Session** totals come from the existing meter after settlement. Input
  includes cache reads and writes. `?` means unknown, not zero. Older saved
  usage may lack write evidence. A plan equivalent is labeled **at API
  prices**. Cost is never inferred from elapsed time or token count in Scope.

This mode excludes ACP, print tasks, manual `/compact`,
lifecycle hooks and remote terminals. No tools or approval controls are
available through Scope. See the [pairing boundary](scope-protocol.md#terminal-push-channel).

## Inspect a node or execution

The **Inspector** is the resizable panel on the right. Drag its three-dot
splitter or use the panel icon at the far right of the footer to hide and
reopen it. It works in split, stacked and expanded views. Each session keeps
its selection while other sessions run.

**Program → source.** Click a node to read the Sigil declaration, file and
line, outgoing routes and typed input bindings. Select text or use **Copy
code** to take the declaration into an editor. Scope never modifies or
restarts the running program. Selecting an exit shows the edge that defines
it. **Retained visits** links to individual executions of the selected site.

![Inspector showing the declaration and routes for Coder.ask](../benchmarks/figures/scope-inspector-source.png)

**Activity → artifacts.** Click a visit to see its exact number, phase and
recorded duration when available. **Input artifacts** identifies the typed
ports and their producers. **Observed uses** identifies later visits that
consumed those outputs. Click a numbered link to follow the flow or **Show
Sigil source** to return to the definition. For example, in the fixture
below, send #13 used the context from #11. Its attempt was read by #14
and #15, not by the consumers of the later send #31.

![Inspector for visit 13 with its context producer and attempt consumers](../benchmarks/figures/scope-inspector-artifacts.png)

Scope derives these references from the checked bindings and retained
control and call links. It never guesses across missing history or treats a
return as proof of a particular outcome. A missing consumer means none was
observed, not that there was no output. The terminal sends no prompt, reply,
command, tool output or raw artifact contents. Session costs are not assigned
to individual visits. The synthetic replay has its own parent, retry and
usage evidence, visible only as the replay reaches it.

## Navigate the graphs

Each pane has a floating control bar at the lower right. From left to right:

| Control | Action |
|---|---|
| Minus / plus | Zoom out or in by a factor of 1.15, between 10% and 1000% of the starting scale. |
| Percentage | Restore 100% around the center of the view without recentering. |
| Target | Restore the starting position without changing magnification. |
| Corners / close | Expand the pane in this window or return to the split view. |

Drag or scroll to pan. Pinch to zoom about the pointer. In a focused pane,
use `+`, `=` or `-` to zoom, arrows to pan by 64 points, and `0` to reset
both position and zoom. **Home** in a split pane frames the whole
graph. The **pane layout** button just left of the theme switch shows the
current arrangement. Click it to toggle between side-by-side and stacked
panes for the selected session. Only the synthetic timeline
has a **Follow** switch. Live navigation never pauses incoming updates.

Expansion uses the D3 Premise convention: anchor at the upper left and scale
to fill the window without stretching. Pan to see the rest. Click **Close**
or press **Esc** to restore the split layout and previous camera. The graph
remains interactive, and neither expansion nor collapse pauses the feed.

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

![Native Scope showing Coder.auto calling CompactContext.measure and continuing to Coder.recheck](../benchmarks/figures/scope-live.png)

1. Switch between **Run 1** and **Run 2**. Both run whether or not their tab
   is visible. **Program** shows the checked definition. **Activity** draws a
   distinct node for each actual visit on a single pannable canvas. Follow the
   arrows: rows alternate direction. The mint path shows control flow; amber
   leads to a running visit and red to a failure. A return is not verification.
2. Watch `Coder.auto` (#7) call `CompactContext.measure` (#8) on a separate
   branch marked **call**. The next step in the caller is `Coder.recheck`
   (#9), so the control arrow starts at #7, not #8. Each turn repeats the
   probe. **Home** frames the retained graph.
   Click a card to locate its definition, a numbered **Retained visits** link
   to find an earlier visit, or the latest status in the toolbar to focus both.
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
It receives only the approved phase, numeric site and visit aliases, lane 0
and a local caller alias (zero at the root). The queue can hold both notifications for all 256 possible visits
and one end marker. An unknown site, prohibited phase or full queue disables
the writer, not the graph. The viewer processes at most 128 updates per poll,
checks complete v1 frames, and retains at most 256 cards without moving the
definition graph. It checks control links against declared routes in the same
frame and child calls against the composite's declared start site. A gap
clears the links. The caller alias is local to this example and is **not**
a v1 wire field. No private session data,
control messages or credentials cross the channel. This same-process example
is not a security boundary for untrusted workers.

See [observation checks](../verification/README.md#scope-publication-and-dispatch)
and [measurement limits](../benchmarks/sigil/README.md#scope-pressure).

## Explore a definition

In `make scope`, choose **coder.sgl**. Program shows the [reviewed graph](../benchmarks/sigil/coder.sgl)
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

**Brief is synthetic.** In `make scope`, the viewer illustrates the successful control path
of [brief.sgl](../benchmarks/sigil/brief.sgl) and its analyst template.
Teams schemas are not executable in Sigil 0; the actual checker returns
`SG302`. These visits are neither a real session nor evidence of parallel
agent execution. The revision identifies the fixture bytes, not an approval.

1. Select **Brief / pass**, then **Replay**. Drag the slider to pause and
   inspect a time. The coordinator and both analysts use distinct lanes.
   Each column represents a start group, not a fixed number of milliseconds.
2. At **400 ms** click **Spawn Analyst**. Both visits light up. Click a
   visit to find its definition. Use the **Replay visits** links in the Inspector to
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

[Navigation and expanded view](#navigate-the-graphs) work during replay.

The two synthetic analyst receipts each report 40 input tokens **including**
eight cache reads, two output tokens and unknown cost. Unreported metrics
are unknown, not zero. The viewer does not estimate a price or infer savings.
It never displays a final receipt before that visit ends.

## Limits

Saved sessions are listed independently from synthetic replays and checked definitions.
`make scope-live` observes only the two bundled fixtures. The separate
[terminal observer](#watch-a-terminal-chat) is opt-in. Neither provides
file import, editing, minimap, persistent history or execution controls.
