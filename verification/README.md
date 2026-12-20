# Coder’s executable design

Run either command from the project root. Elan selects the
[pinned Lean toolchain](lean-toolchain). The model depends only on Lean.

```sh
make lean-verify-model
make lean-verify-implementation-conform-to-model
```

| Command | What a pass establishes |
|---|---|
| `make lean-verify-model` | Lean builds the design, evaluates the product scenarios and audits the listed theorems for unexpected axioms. This works without Cargo, tests or Rust sources. |
| `make lean-verify-implementation-conform-to-model` | The implementation passes the checked test plan. Lean checks the model proofs, the measured behavior, selected source files and the rejection of deliberate changes. This command works on its own. |

The implementation gate also needs Python 3.11+ and OpenSSH with `ssh-keygen -Y`.
[Release checks](../doc-for-human/release.md) compare observed archive and detached
approval decisions against [the Lean policy](Coder/Release.lean). The inventory
must contain exactly three archive/checksum pairs (Apple Silicon and both Linux
architectures). The checker rejects missing files and unlisted platforms.
The fixtures use synthetic executables and a temporary key; GitHub, Git tag
and platform trust responses are simulated. [macOS evidence](macos_evidence.py) exercises private
copying, digest checks, ZIP contents, operation selection and retries with synthetic
Mach-O inputs and simulated Apple tools. No real identity or submission is used.
A passing fixture is not approval for a real draft.

`make prove` is an alias for the second command. `make check` adds rustfmt
and Clippy. `make test` runs the default Rust tests without Lean. Neither
entry point needs a provider account or Freehand checkout. When the checkout
exists, conformance also runs the reference tests using Python 3. The runner
reports their omission in a standalone build. Harbor trials require a separate
environment and remain optional.

The [CI workflow](../.github/workflows/verification.yml) runs both commands
independently on pull requests targeting `master` and on pushes to `master`.
The model job checks out the Makefile, verification directory and four JSON
data files in an Ubuntu container without Rust.
The macOS job includes the platform-specific clipboard case. It also builds
an unsigned native executable with the release flags and checks its Mach-O
architecture. It rejects local symbols and private path markers. This check
does not sign, upload or promote the CI build. The job summary reports whether
Freehand was present and confirms rejection of a changed prediction. A standard checkout omits the optional reference tree.

## Model catalog and external evidence

`make lean-verify-model` checks the [typed catalog](Coder/Catalog.lean)
offline. Rates use thousandths of a US dollar per million tokens. Each row
has a snapshot time. The checked time is absent for inherited data with
no independent price review. Kernel proofs check identifiers, rate shapes,
tier order, dates and capacity bounds. [CheckCatalog.lean](CheckCatalog.lean)
renders both model tables and compares the exact JSON used at build time.
It also validates the shape and inventory of 5,142 capability entries
and 7,853 provider effort sets.

`make lean-verify-implementation-conform-to-model` needs Python 3, curl
and HTTPS access. The [evidence collector](catalog_evidence.py) reads
OpenAI model pages, Codex documentation and the models.dev API. It saves
the original responses, UTC fetch times, SHA-256 digests, exact ID coverage
and the numeric Lean replay below the run's `catalog/` directory. All 11
reviewed API profiles are checked against both sources. The comparison
covers windows, reported input and output caps, Standard rates and long
tiers. The models.dev comparison includes input capacity derived from
the combined window and output. ID matches alone give no pricing assurance.

To include your linked account, run the same command with an environment
variable. This lists models without sending a conversation or making an
inference call. It requires at least one visible documented Codex profile.

```sh
CODER_VERIFY_CODEX=1 make lean-verify-implementation-conform-to-model
```

A successful run checks the recorded facts. It relies on HTTPS, the
publisher, the parser and the account used. It cannot prove future prices
or a subscription invoice. A missing page or unrecognized price format
fails the check. Inspect the captured files, review effective dates and
units, then update the relevant typed rows and their timestamps. Use the
rendered `.expected` files to review the Rust data changes. Never advance
a verified date solely because a fetch succeeded.

The `sourceTrust` receipt checks the three lifetimes in seconds, then compares
250 combinations of source availability,
expiry, clock errors and offline fallback with Rust. The `resolvedCatalog`
receipt compares Rust's operational limits, trigger, tiers, checked dates
and Codex limits with Lean. Mutation checks deliberately prefer stale
information over fresh documentation and substitute a wrong window.

## Product conformance

### Standalone task

```text
Product.journey     one task, 11 separate launches
├── Startup         observe a lock before and after a successful launch
├── Faults + Retry  stop on quota, retry overload once per model call
├── Design          apply turn limits, empty replies and Bash authorization
└── Saved           keep prompt order and cumulative counters across exits
    ├── Lean        predict a row for each launch
    └── Rust        run the CLI and measure the same fields independently
```

[Product](Coder/Product.lean) proves that a busy launch leaves the saved
state unchanged and makes no requests. A denied launch cannot increase the
execution count. Replies stay within budget. Across any list of launches,
the prompt history gains exactly the accepted messages in order. These are
properties of the model. The scenario also has a proof that all admitted
launches reach a terminal state.

[Scenarios.lean](Scenarios.lean) emits pairs of inputs and predictions.
The [process test](../tests/cli/product.rs) uses the versioned
[fixture](../tests/product-scenarios.json) so plain Cargo works offline.
Conformance regenerates it and requires an exact match before testing.
For an intentional design change, inspect the new `scenarios.txt` in the
reported evidence directory before copying it over the fixture.

Each input specifies lock state, Bash permission, turn limit and provider
events. An observation records the launch index, exit code, result and saved
statuses, HTTP attempts, retries, cumulative model, tool and Bash counts,
bytes actually appended by Bash and the ordered prompt IDs on disk. Each
request adds the observed Bash advertisement and ordered prompt IDs. Lists
of IDs include their lengths. Lean compares every row again with the fresh
`productRuns` observation. An extra write during a denied launch must fail
this comparison.

### Terminal conversation

[Terminal](Coder/Terminal.lean) proves that a successful stdout size query
wins over any inherited terminal size at every resize. A failed query keeps
Crossterm's fallback. The [PTY tests](../tests/cli/terminal.rs) record the
one-based footer row and input rule width before and after resizing the same
PTY (`ptyGeometry`). This observes the rendered frame, not the OS query.

[Scroll anchoring](Coder/Rendering.lean) proves that appending rows below a
scrolled viewport preserves the first visible row, upward input still moves
it, and returning to the bottom resumes following. `scrollAnchor` compares
first and last line IDs from eleven [rendered frames](../src/terminal/tests.rs)
with the model. `scrollNotices` checks a live reply through intervening
notices and completion, both with and without an intermediate redraw.
`scrollRetention` checks the first and last visible notes after the 10,000-entry
log drops one, five and 25 entries in total. The proofs assume distinct entry
IDs, a retained anchor and a valid row offset; they do not model Markdown
reflow or recovery of discarded text. A PTY test scrolls with the mouse wheel
during an HTTP stream and checks the same top line after completion.

[Prompt reload](Coder/PromptReload.lean) models idle edits in a Responses
agent session. It proves ordered expansion, preservation of the source
placeholders and zero or one generated progress section per edit.
`promptReload` compares three consecutive edits (on, on, off), the number
of progress headings in each HTTP request, and the Unicode scalar values of
both the expanded instructions before the heading and `prompt.md` read back
after the reply. The second edit preserves the inode, size and modification
time of both the prompt and configuration. `PromptReload.fresh` shows that
reusing a cached edit under the content check agrees with reloading the disk
edit even when those stamps match. It assumes matching fingerprints identify
the same source. Only the temporary directory is normalized to `<session>`.
The model assumes parsed placeholders and excludes progress prose; Rust
also checks the actual transcript path and exact saved text.

The [interactive model](Coder/Interactive.lean) uses the same product
history and call accounting, plus [draft recovery](Coder/Draft.lean).
It proves that the sequence of user messages in the terminal transcript
agrees with product history across arbitrary lists of modeled turns.
It also proves that interruption restores the queued text and leaves the
completed call count unchanged. Restart clears the unsent draft and
preserves the saved session.

```text
Process 1   hey → completed reply
            escaped screenshot path → partial reply → queue follow-up → Ctrl+C
            Enter on restored draft → completed reply → quit
Process 2   coder --allow-bash -c → another question in the same session
```

The [PTY test](../tests/cli/terminal_product.rs) drives the compiled CLI
against a loopback Responses provider. It overwrites the screenshot after
capture and verifies the original PNG bytes in requests and on disk.
It submits the recovered draft without retyping it. Titles, status lines
and mid-turn steering are disabled to isolate the conversation.

[Scenarios.lean](Scenarios.lean) writes `terminal.txt` for comparison with
the [terminal fixture](../tests/terminal-scenarios.json). Each input names
the restart flag, typed prompt, dropped image, reply and queued prompt.
Zero for the typed prompt means Enter on the existing draft. Each observed
row starts with completed call count and current draft ID. Then come the
outgoing and saved messages, each sequence prefixed by its length. Every
message records role, text ID and attachment ID. An interrupt has its own
role. A changed screenshot ID in the resumed request must fail replay.

Both journeys use scripted local services. ACP, authentication, compaction
and Harbor have separate evidence. A proof of
the complete compiled program would also need to connect the Rust semantics
and external effects to the model.

### Context ruler

The [settings guide](../doc-for-human/context.md#check-your-settings)
shows the expected budgets. Two models connect those numbers to the UI.

1. [Compaction.resolve](Coder/Compaction.lean) checks a known window
   after the provider and model overrides have been resolved. For a valid
   budget, the retained history is smaller than the trigger and the
   trigger plus reserve fits the window. With automatic pricing it also
   fits the lower rate. The defaults fit every positive supported window
   with a positive price ceiling.
2. [ContextUI](Coder/ContextUI.lean) maps those boundaries to terminal
   cells. The default divider meets the price change. A custom threshold
   moves the trigger and reserve together. The label proofs establish
   that a countdown which fits its slot stays within it and that the
   three accepted label slots do not overlap.

The Rust tests read the actual Ratatui buffer. The `priceRuler` receipt
checks the horizontal stroke and the divider's leading edge in half cells.
`rulerLabels` checks regular weight and both label positions. `windowRuler`
checks alternative window sizes, current usage and invalid budgets. It
also covers a legacy Codex cache, discovery of a larger maximum, explicit
settings and gateway updates for the same model ID.
Run `cargo test --locked ruler_` to exercise these cases quickly, then
use the two Lean commands above to check the proofs and compare receipts.

These comparisons cover terminal cells and style attributes. A terminal
emulator controls glyph rasterization and strikethrough rendering. The
proofs cover token budgets given the supplied counts. A provider can
tokenize a request differently from Coder's local estimate.

## Component models

```text
User prompt and connection settings
├── Invocation         reject conflicting tasks and commands before startup
├── Launch             pick a previous session or start a new one
├── Preferences        separate launch options from saved choices
├── Switch             branch, start fresh or change the turn budget
├── Terminal           separate appearance replies, keystrokes and pasted text
├── Paste              distinguish a folded message from an explicit or private command
├── ImageBoundary      distinguish a file name from a prefix or a URL suffix
├── Draft              keep attachments with the current prompt during recall and retries
├── Hooks              validate all blocking entries before the first call
├── Manual             authorize a shell command and decide whether its output can be shared
├── Attachments        preserve image numbers across deletions and rewinds
├── Choice             select the primary alternative before handling tools
├── Progress           reminder timing, budget and reset on visible text
├── Vim                multiply counts on both sides of an operator
├── Imports            count repeated usage snapshots and message revisions once
├── Worktree           check live registrations and protect ignored files
├── Retry              select a retry layer and enforce a shared wait limit
├── Trust              remember a folder choice without changing adjacent keys
├── Startup            lock the task before loading saved state
├── Discovery          scope model suggestions to the active connection and login
├── Binding            resolve an MCP name against the editor's saved history
├── TraceDelta         recover a request from retained and appended items
├── Selection          resolve explicit session IDs before reading their metadata
├── Retention          keep live checkpoints, busy session data and their traces
├── ToolResult         distinguish a valid tool failure from a malformed reply
├── Pagination         publish an MCP tool list only at a valid final page
├── Framing            read one request across delayed writes on a persistent MCP socket
├── Steering           accept, withdraw, deliver or recover queued follow-ups
├── Summary            bound the preview and keep the full first line for replay
├── Playback           associate journal output with a command and restore legacy text
├── Pairs              recover interrupted calls and keep tool groups together
├── Compaction         account for summaries before deciding whether to replace history
├── ContextUI          project token budgets onto price bands, the divider and labels
├── Pricing            partition cache counters and reject invalid rates
├── Accounting         accumulate subtotals and report token and price completeness separately
├── Spending           check the session total before a prompt can enter history
├── Followup           keep the current step budget or start a new prompt after an answer
├── Transcript         keep a completed exchange or remove provisional entries on retry
├── Effort.fit         choose an offered reasoning level
└── Design.step        handle one provider exchange
    ├── Transport      submit → WebSocket → optional HTTP fallback
    │   └── failure    return control, preserve the reply count
    └── Agent          account for a reply and decide whether to continue
        ├── answer     finish
        ├── empty      stop on the third consecutive empty reply
        ├── cutoff     continue within the turn limit
        └── tool       check completeness and Bash permission
            └── Journal    reserve → launch → record
                └── interrupted reservation → report interruption on resume
```

## What the kernel checks

[Design](Coder/Design.lean) composes the connection and turn models. Each
completed exchange starting with a ready connection returns it to ready.
Successful delivery has the same effect on the agent for any sequence of
upgrade rejections. A failed exchange leaves the reply count unchanged.
For an active step within budget, the change in the agent's Bash count
equals the number of executions of the corresponding journal slot.

| Model and contract | Rust evidence required by the replay |
|---|---|
| [SessionFiles](Coder/SessionFiles.lean) proves that an unsafe entry rejects the layout, refusal makes no request or branch, and a fork leaves the parent metadata unchanged. | [Reopen tests](../tests/cli/history/links.rs) check 28 task and fork outcomes with missing or regular logs, links, named pipes and a journal with two hard links. The model assumes correct filesystem classification. |
| [Connection](Coder/Connection.lean) proves that changing a used session requires consent and a ready, valid target. Across switch attempts the visible history, tool pairing, call count and draft survive. An old Bash grant cannot transfer to a new identity. Named credentials resolve against current sources. | [Terminal and CLI](../tests/cli/setup.rs) record cancellation, live login, draft recovery, same-API and cross-API switches, key rotation and environment precedence in `terminalSwitch` and `providerSwitch`. [Conversion](../src/conversion.rs) records native slots, inline image and text counts, and omitted reasoning for all nine protocol pairs in `conversionPairs`. The model assumes normalized visible events and IDs, correct identity checks and successful storage. It does not verify JSON codecs, arbitrary media, OS persistence or remote token acceptance. |
| [Login](Coder/Login.lean) proves that unrelated callbacks preserve the pending state and only a real registration and a matching nonce can save a new login under its stated assumptions. | [SSH sign-in](../tests/cli/oauth.rs) compares 12 real callback sequences with loopback authorization and token servers. The port is OS-assigned or occupied. The test checks the SSH hint against the redirect URI, HTTP responses, exchanges, exit and saved credentials. |
| [Codex sign-in](Coder/Login.lean) reuses an existing ChatGPT session, rejects API keys and leaves the profile unchanged on cancellation. The model assumes that a completed interactive login supplies a usable ChatGPT session. | [Codex CLI tests](../tests/cli/codex.rs) compare eight outcomes using a local sign-in and app-server fixture. Separate tests exercise the terminal menu, Coder's own prompts and tools, independent credentials and rejection of changed workspaces or unrelated endpoints. |
| [Codex account management](Coder/Login.lean) proves that adoption requires matching both user and workspace. Disconnection is sticky and deleting the private cache preserves a shared link. | [Lifecycle tests](../tests/cli/codex.rs) compare 12 combinations of four external states and three cleanup actions. They check source selection, the private file, external bytes and native accounts in isolated homes. Live OAuth, the OS keyring and the remote service are outside this model. |
| [Faults](Coder/Faults.lean) proves code uniqueness, terminal precedence and bounds on retry waits. | Lean renders the [classifier](../src/transport/faults.rs). [Gateway tests](../tests/cli/gateway.rs) compare 24 error and delay observations. |
| [Summary](Coder/Summary.lean) proves the preview length, its stability after 100 characters and preservation of the suffix in full mode. In titles mode the last heading survives body chunks and part boundaries. | `thinkingFrames` checks the rendered title, note count and repaint request for 11 events in each display mode, including retry. `summaryModes` checks five Unicode line lengths across hidden, title and full modes. `summaryText` observes print output, the journal and live full output. [Terminal replay](../tests/cli/summaries.rs) checks the same suffix on screen. |
| [Pricing](Coder/Pricing.lean) proves that cache categories conserve input, flat prices are independent of the split, and invalid estimates without a quote block capped requests. | [Spending](../tests/cli/spending.rs) records the price, flags, second request and transcript in 20 sessions across three APIs. [Catalog sync](../tests/cli/catalog.rs) checks four proposed price tables. |
| [Accounting](Coder/Accounting.lean) proves that unknown prices persist and a higher provider quote remains part of the spending limit. It distinguishes a known zero from a missing value. | [CLI usage](../tests/cli/options.rs) covers a partial total across resume, two provider quotes and a positive charge below the displayed precision. [Harbor](check-harbor.sh) separately checks seven Docker trials, including both controlled stops. |
| [ImageBoundary](Coder/ImageBoundary.lean) checks the rest of an unquoted name, excludes embedded path starts and preserves a candidate across a two-way split. | [Interactive requests](../tests/cli/runtime.rs) cover 26 messages, seven terminal cases and eight file completions or drops. [Busy drafts](../src/terminal/tests.rs) exercise bracketed paste, single keystrokes and six batch widths. |
| [Rendering](Coder/Rendering.lean) models the four-line preview slot and its 200 ms release deadline. Turn notices keep a four-cell margin; standalone text has none. Copying drops the marker, and the interruption receipt replaces only the bare duplicate diagnostic. For an append-only reply with independent blocks, retaining completed block results and replacing the tail agrees with a fresh render. A width, theme or reply change discards the cache. | `contextGutter` and `noticeRows` check marker placement, visible widths and copy offsets across resizes. [Summary PTY tests](../tests/cli/summaries.rs) check the single interruption, restored draft and full replayed title. `previewHold` observes 52 rendered layouts across two commands at four heights. `streamCache` checks byte counts, retained prefixes and row counts across nine draws. [Differential tests](../src/terminal/transcript/stream.rs) compare styles, links and copy metadata with a whole Markdown parse at every character of example replies. The parser and independence of the selected blocks are not proved in Lean. |
| [Terminal](Coder/Terminal.lean) bounds discarded input at the recognized prefix and any earlier pause. It separates replies from paste and key events and tracks ownership of appearance notifications. The busy status stays above the composer as command previews change. Progress requires 200 ms of live activity. Identical cells and cursor require no frame write. Link activation requires an enabled, stationary click with an unchanged target and no word selection. | `activityRows` measures 16 layouts across four heights. `activityDelay` checks 22 timed observations including early completion and expanded tools. `frameWrites` checks eight backend outputs for cursor movement, visibility, repeated frames and cumulative counts with a synthetic draw duration. The PTY test checks opt-in totals against captured frame bytes; wall-clock performance is not a theorem. [Reader](../src/terminal/vt.rs) checks 64 splits, 93 paste chunk sizes and mixed keyboard and mouse events. [Process tests](../tests/cli/terminal.rs) check 11 first prompts and six notification modes. [Rendered link tests](../src/terminal/tests/wrapping.rs) compare 16 simulated press/release cases with Lean; OS browser launch is outside the model. |
| [Playback](Coder/Playback.lean) consumes each matched result once and rejects ambiguous legacy endings. | [Replay](../tests/cli/playback.rs) checks 18 ID and tool combinations, 11 boundaries, two terminal histories and seven sets of clipped prefixes. [Imported output](../tests/cli/runtime.rs) covers a moved file, an unreadable link and an interrupted command. |
| [Pairs](Coder/Pairs.lean) accounts for every result exactly once, proves that a second resume preserves recovered slots and selects the latest eligible cut with no open call. | [Tool histories](../tests/cli/pairs.rs) compare 48 two-resume histories, 15 compaction cases, three mid-turn edits and three duplicate replies. The [legacy checkpoint test](../tests/cli/runtime.rs) checks preservation of prior usage and absence of execution. |
| [Context ruler](Coder/ContextUI.lean) places the default divider at the price change and the reserve immediately before it. An earlier explicit threshold moves the divider and the start of the reserve together, independently of the color transition. | [Terminal tests](../src/terminal/tests.rs) compare 44 rendered rows with Lean across eleven settings and four widths. They read the marker column, its leading edge in half cells, the first red cell, the tinted interval and the number of horizontal strokes from the terminal buffer. Another 32 cases check label positions and regular usage weight. The [window matrix](../src/terminal/tests/context.rs) compares 60 rows across eight context windows and four rejected combinations. |
| [Billing](Coder/Billing.lean) connects submission evidence to cap admission, proves pending debit and merge idempotence, and deduplicates inherited receipts across arbitrary intervening entries. | `summaryAdmission` checks 13 HTTP, connection and SDK failures. `pendingBilling` checks two opens at each of four interruption points. `forkBilling` reads statistics before and after recovering both branches, including a one-day cutoff. |
| [SessionEconomics](Coder/SessionEconomics.lean) proves cache aggregation and rounding bounds, summary charge accounting and preservation of charges and counts when installing a compaction. | `sessionEconomics` compares normalized input, reads, removed tokens, session and summary charges, full compaction notices and the rendered footer. `economicRecovery` checks stale and duplicate responses, quoted summaries without read counts, model changes, seven damaged snapshots, unpriced attempts and successive compactions. `summaryRecovery` compares two restarts after an interrupted send and on both sides of journal append. [Terminal tests](../tests/cli/terminal.rs) also exercise `/compact`, exit, replay, `/usage` and export with a local provider. |
| [Compaction](Coder/Compaction.lean) proves the default limit leaves the reserve below the higher rate when it fits. An explicit limit takes priority. Summary batches leave the main turn count and context unchanged. A failed batch retains charges and cannot replace history. | [CLI tests](../tests/cli/compaction.rs) compare 22 price boundary decisions, exercise 36 compaction paths across three APIs and check nine unusable replies followed by a capped resume. [Runtime tests](../tests/cli/runtime.rs) capture the message order after overflow, a concurrent edit, an unexpected tool, a cutoff or an oversized summary. |
| [Spending](Coder/Spending.lean) characterizes admission and proves that a blocked session stays unchanged under a fixed cap. A charge can cross the limit once. Missing usage stops further submissions. | [Process tests](../tests/cli/spending.rs) compare 21 ACP, task and print cases plus ten cases with invalid settings, damaged totals or missing counters. They check requests, results, model call counts, the transcript, the journal, saved messages and image files. |
| [Steering](Coder/Steering.lean) assigns each send a position, consumes each position at most once and restores unconsumed positions in order. Up takes the newest draft while retaining shell results. | [WebSocket tests](../tests/cli/steering.rs) check thirteen histories covering all eight acknowledgement patterns for three messages, a tool call, failed HTTP fallback, two continuations, Escape and refusal. They compare visible replies with the journal and check resubmission of restored drafts. [Editor tests](../src/terminal/tests.rs) check sixteen interleavings of messages and shell results. |
| [Transcript](Coder/Transcript.lean) proves the ordered deletion algorithm keeps exactly the durable rows, preserves command positions after reindexing and shifts pending indices correctly when the oldest entry expires. | The [retry test](../src/terminal/tests.rs) records 32 outcomes at the 10,000-entry limit. Each case updates both running commands after committing or discarding a mix of provisional and durable rows. |
| [TraceDelta](Coder/TraceDelta.lean) proves that applying a request delta reconstructs every item in order, retries append no duplicate items and accepted deltas agree with the recorded size. | [Standalone task tests](../tests/cli/task_trace.rs) capture two real submissions across three interruption cases. Each test rebuilds the provider inputs independently from the stored blobs. The model also proves that per-item counts balance across edits. [A live edit](../tests/cli/trace_listing.rs) records removed, added and resulting item IDs in `traceEdits`. |
| [Selection](Coder/Selection.lean) proves the streaming scan accepts exactly one matching directory and requires valid matching metadata and confirmation for deletion. It also models format overrides and publication of completed exports. | [CLI tests](../tests/cli/history.rs) check ten deletion attempts, six export formats and three publication outcomes. [Link tests](../tests/cli/history/links.rs) exercise linked directories, locks, traces and data files. |
| [Retention](Coder/Retention.lean) proves lossless marker decoding, protection of live paths and locked data, and agreement between preview and apply for a fixed state. | [Snapshot tests](../tests/cli/snapshots.rs) check real Git undo and 24 age and lock combinations before and after release. [Trace tests](../tests/cli/runtime.rs) check an active session, recoverable trash and an orphan over three cleanup steps. |
| [ToolResult](Coder/ToolResult.lean) proves the success conditions, suppresses all output for an invalid block or flag, and rules out file writes in JSON mode. | [CLI tests](../tests/cli/runtime.rs) exercise 106 combinations of content, flags and output mode. The test also reads saved image and audio bytes and checks private permissions. |
| [Pagination](Coder/Pagination.lean) bounds the request count and proves that a successful list contains exactly the named tools in page order, through a valid final page with no repeated cursor. | [CLI tests](../tests/cli/mcp.rs) run 17 sequences against real stdio workers, including four outcomes on page 50. [Shared workers](../tests/mcp_interop.py) check the first request omits parameters and the next echoes the opaque cursor. |
| [Framing](Coder/Framing.lean) proves that splitting one line into timely chunks preserves its contents and identifies waits that expire. | [Persistent worker tests](../tests/cli/runtime.rs) send a real ping at once, after 120 ms, partly before a delay and with just the newline delayed. They verify that the same worker handles two tool calls across these probes. |
| [Followup](Coder/Followup.lean) preserves pending message order and gives a new budget only after a completed answer with pending input. A blocked session restores all pending input. | [Terminal budget tests](../tests/cli/limits.rs) compare model calls, saved checkpoints, restored drafts, answers and the number of user messages per request across twelve histories. They exercise three turn limits, tools, cutoffs, final answers and capped sessions at, above or without a known total. |
| [Hooks](Coder/Hooks.lean) proves that a malformed gate runs nothing, the first refusal stops the list, every entry must pass, and observers continue independently. | [CLI hook lists](../tests/cli/hook_parity.rs) record the invocation order and whether Bash ran for all 27 triples of successful, refusing or invalid entries in each of two modes. |
| [Bash grants](Coder/BashGrants.lean) proves restoration requires a matching terminal grant, revocation persists, other session keys are preserved, headless runs use explicit permission only, and recovered tool slots cannot be relaunched. | `bashGrants` measures provider tool availability and the terminal indicator across twelve selections. `toolsMenu` compares the same signals, actual foreground shell execution and saved grant presence across cancellation, enablement, resume, revocation and `--no-bash`. The menu model also proves failed storage cannot enable execution; PTY tests exercise invalid grant storage on both enable and revoke. [PTY tests](../tests/cli/terminal.rs) exercise both pickers, the manual shell, forks, redirected input, revocation, fabricated preferences, changed connection and folder identity. The model assumes reliable storage, identity matching and terminal detection. |
| [Manual](Coder/Manual.lean) requires a grant and an available session. Only an exited, shared command that escaped cancellation and timeout contributes context. Any history of private commands contributes none. The interpreter model proves Bash preference, the exact sh fallback condition and agreement with the availability check. | [Interpreter tests](../tests/cli/hook_parity.rs) run all eight combinations of Bash, sh and environment filtering. They measure doctor status, executed interpreter, login flags, inherited environment and exit status. [Shell policy](../src/shell/policy.rs) is checked against the Lean rendering. `shellReadiness` checks the visible editor and footer hints while a private command outlives the model turn, through its exit and successful `/quit`. [Terminal tests](../tests/cli/terminal.rs) hold a request open across ten combinations including permission, private mode, interruption, late completion, recovery and rewind of a mixed prompt. They record execution, copies of output in requests and transcripts, and attached image counts. |
| [Switch](Coder/Switch.lean) handles empty and populated forks, a fresh chat and the next prompt's turn budget. It composes the preference history and agent bounds. | [Branch tests](../tests/cli/options.rs) drive eight combinations of command, history and launch flags. They observe session creation, prior input, active settings and saved settings. [Budget tests](../tests/cli/limits.rs) count calls and stops across nine switches with a cutoff followed by a possible answer. |
| [Draft](Coder/Draft.lean) preserves drafts across retries and navigation. Recovered command output cannot change image selection. Recall excludes clipboard captures and command output while retaining file order. | [Terminal tests](../src/terminal/tests/attachments.rs) drive 32 combinations of file drops, clipboard images, busy turns, command output and recovery through the editor, session writer and replay. Another 32 cases submit after four Up or Down keys, starting with or without a capture. |
| [Preferences](Coder/Preferences.lean) projects any sequence of resumed runs, messages, explicit selections and external updates onto the saved settings. An unflagged resume sees exactly those settings. | [Options](../tests/cli/options.rs) compares provider requests, saved JSON and the next unflagged request for eight combinations of mode, model and effort. Two command cases check independent changes. A terminal case adds a concurrent writer and checks the refreshed transcript and route. |
| [Launch](Coder/Launch.lean) selects the first eligible record in any newest-first list. The default picker and terminal `-c` agree, both print flags agree, and a new session is needed exactly when no row qualifies. | [Launch tests](../tests/cli/history.rs) check which session file receives a submitted message across 16 cases. They drive terminal `-c`, the default picker, and both print forms with and without local chat and task history. A newer session in another directory is always present. |
| [Binding](Coder/Binding.lean) keeps an editor-owned server name reserved across arbitrary reconnect histories. An invalid marker requires reconnection. | [Editor matrix](../tests/cli/acp.rs) resolves the same name through the real CLI and a live ACP broker. Three session histories and five marker states yield 15 cases. The test checks which process answered, whether the global worker started and which failures the CLI reported. |
| [Attachments](Coder/Attachments.lean) proves that legacy image ranges are disjoint and earlier numbers stay reserved after a rewind. | [ACP session replay](../tests/cli/image_parity.rs) records `imageOwners` across a missing file, a rewind, a named attachment and a legacy handoff. The model assumes decoded numbers and excludes ambiguous files. Filesystem operations remain outside the proof. |
| [Invocation](Coder/Invocation.lean) proves that rejected launches leave the modeled home unchanged, ordinary chats stay available and both positions of the runner JSON flag agree. | Lean renders the [Rust dispatch decision](../src/invocation.rs). `launchConflicts` measures eleven [process invocations](../tests/cli/invocation.rs), including the exit code, unchanged home and presence of a result line. Clap and the filesystem remain outside the proof. |
| [Choice](Coder/Choice.lean) proves that a valid indexed packet selects a position exactly when it contains a unique primary, and that a missing index is allowed only in a singleton. | Lean renders the [Rust selector](../src/chat/choice.rs). `choicePackets` compares 85 arrays of zero to three choices. `primaryChoice` captures [real commands and replies](../tests/cli/limits.rs) from JSON and streamed alternatives, including billing and saved history. JSON decoding and the HTTP stack remain outside the proof. |
| [Progress](Coder/Progress.lean) proves when a note is due, the budget bound, rearming, visible reset and saturation. | Lean renders the [Rust scheduler](../src/progress/reminder.rs). `timedNotes` captures clock boundaries. `progressNotes` measures notes on twelve requests and their journal indexes in a [CLI run](../tests/cli/progress.rs). The model takes visibility as an input. Rust tests exercise ANSI stripping and Unicode widths. |
| [Vim](Coder/Vim.lean) proves bounds, multiplication before saturation and invariance under swapping counts. | [Composer tests](../src/terminal/tests.rs) capture remaining and restored word counts in `vimCounts`. Lean renders the [count functions](../src/terminal/vi/count.rs). The deletion examples start at the first word. Grapheme segmentation, folded content and input decoding are tested separately. |
| [Imports](Coder/Imports.lean) proves snapshot idempotence, conservation for nondecreasing totals and selection of the last complete usage across a revision history. | [Local usage logs](../tests/cli/stats_parity.rs) check per-model calls and totals with `uniqueUsage`. Lean renders the [duplicate decisions](../src/stats/duplicates.rs). Decoding, grouping by identity and reading files remain outside these proofs. |
| [Worktree](Coder/Worktree.lean) proves that incomplete listings and isolated stale records fail, successful merges exclude both directions of a path collision, and ignored files prevent removal. | [Git tests](../tests/cli/git_parity.rs) compare eight merge decisions, branch movements, file contents and removal outcomes in `ignoredPaths`. Lean renders the [registration predicate](../src/git/registration.rs). Git output, parsing, case folding, the Rust path index and filesystem operations are outside the proofs. |
| [Retry](Coder/Retry.lean) proves when a provider failure permits a request batch, network recovery or fallback and bounds accumulated waits. | [Loopback trials](../tests/cli/gateway.rs) compare ordered retry layers, attempt numbers, calls and outcomes for 11 failure schedules. `heartbeatDeadlines` compares the production stream timer at five fixed instants after pings, keepalives and reply deltas. `Heartbeat.stall` and `Heartbeat.reset` cover expiry and renewal of the four-interval grace period. `heartbeatRecovery` compares the stream layer, attempt and zero-wait flag after an expired HTTP date and a heartbeat-only stream. The live server schedules pulses from one monotone origin; late wakeups do not shift later deadlines. The kernel checks the [retry decision module](../src/transport/retry/plan.rs). Parsing headers, converting seconds to durations and operating system timers remain outside the model. |
| [Trust](Coder/Trust.lean) accepts only explicit grants, remembers refusals and preserves every other folder's decision over a sequence of writes. The model assumes canonical path keys and JSON decoding. | [CLI and terminal](../tests/cli/setup.rs) check malformed settings, refusal on restart and 16 choices across adjacent repositories with similar names. Lean also checks the [complete decision and update module](../src/project/trust.rs). |
| [Startup](Coder/Startup.lean) preserves saved contents across any sequence of busy and failed loads. A busy session retains its previous diagnostic. | [Standalone CLI](../tests/cli/history.rs) checks eight combinations of lock ownership, valid or malformed metadata, and text or JSON reporting. It checks exit codes, diagnostic creation and byte-for-byte preservation on failure. [Startup retries](../tests/cli/task_start.rs) compare crash counts and initial prompt delivery across lock contention, failed setup and recovery in both output modes. |
| [Discovery](Coder/Discovery.lean) keeps the gateway list route independent of the inference protocol. Only a named credential can produce an authentication header. Only direct Messages discovery uses the native key header. | [Discovery](../tests/cli/gateway.rs) checks the URL and headers at a loopback service for 18 combinations of direct or gateway routing, three protocols and three key settings. The model covers custom endpoints with a fixture key, a missing key name or explicitly disabled authentication. |
| [Picker](Coder/Discovery.lean) proves that every live suggestion belongs to the active connection and login's list. A missing result yields no suggestions. | [Picker](../src/terminal/picker.rs) records loading and result counts for 12 combinations of connection change, login change and provider outcome. [Terminal tests](../tests/cli/setup.rs) cover errors, empty lists, hidden models, retries and matching custom profiles. |
| [Transport](Coder/Transport.lean) preserves an installed TLS backend and excludes the modeled crash over arbitrary event histories. Eligible upgrade rejection disables further upgrades for that connection. | [Terminal](../tests/cli/terminal.rs) launches `coder --allow-bash`, sends `hey`, rejects two TLS ClientHellos, runs `/status`, checks zero model calls and quits normally. [Runtime](../tests/cli/runtime.rs) independently observes GET, POST, POST across two prompts after a rejected upgrade. |
| [Agent](Coder/Agent.lean) bounds model calls, tool requests and executions for arbitrary reply lists. Incomplete calls cannot increment executions. Terminal states are stable. | [CLI histories](../tests/cli/design.rs) record the scripted inputs, final status, persisted model and tool counts, and bytes appended by Bash. Cases include refused permission, incomplete arguments marked by the provider, a cutoff, empty replies and a reset of the empty-reply count. |
| [Journal](Coder/Journal.lean) bounds each reserved slot to one launch, preserves completed counts and ignores stale checkpoints. | [Crash recovery](../tests/cli/pairs.rs) kills a real process during its second Bash command on three APIs. Twelve observations cover legacy and current forks, parent recovery and a stale checkpoint. They include tool availability, interrupted results, appended bytes and tool, Bash and model counts. |
| [Effort](Coder/Effort.lean) minimizes a score encoding distance and upward tie-breaking for ranks 0 through 5. It preserves a supported request and never replaces a positive request with off if any positive level is available. | [Catalog](../src/catalog/tests.rs) runs the production cache lookup and model fit for all 64 subsets and all six requested levels. [Freehand comparison](../src/agent/conformance.rs) checks the source catalog separately with `make parity`. |

## What each test contributes

[Suite.lean](Suite.lean) compares [the test plan](rust-tests.txt) to
libtest discovery, then checks the name and outcome of each test in
the fresh reports. The first column is `core`, `macos`, `editor` or `reference`.
The second column names the Rust test. The optional third column names
its semantic observation file and matching definition in [Coder.lean](Coder.lean).
The [Rust writer](../src/receipts.rs) checks that the libtest thread owns
the observation in the plan and opens a new file exclusively. A second
writer fails before changing the first result. The Lean runner checks the
exact sets of compiled tests, outcomes and observation files.
The primary run ignores reference tests, checked separately when Freehand
is present. The `editor` case must pass if the pinned Neovim fixture was
provisioned before the run; otherwise it must be reported as ignored. The
runner records that prerequisite in `neovim-ready` independently of the
Cargo output. See [editor setup](../doc-for-human/parity-tests.md#neovim).

The inventory check is a Lean program that reads Cargo reports. It trusts
the assertions in each ordinary Rust test. Semantic replay additionally
compares measured behavior to an independent model with a kernel-checked
theorem. Preserve process, I/O and integration coverage when consolidating
tests. Remove a redundant scenario only when the remaining harness still
exercises its inputs and observes its effects.

## Replay and trust boundary

[The runner](check.sh) builds the proofs, runs the complete locked all-feature
Rust suite, then repeats the TLS witness without default features. The two
TLS captures must match. Each run writes fresh numeric arrays, revision,
working-tree status, toolchain information, proof source and logs under
`target/verification/implementation.*/`. A missing receipt fails the check.
[The case inventory](Coder.lean) computes the expected rows independently.
Generated theorems use `by decide` on exact list equality, including order and
multiplicity. For source files, `check_source` composes proofs for the rendered
fragments using `String.ofList_append`. This avoids repeatedly encoding long
prefixes as UTF-8. The kernel checks the original equality of the `include_str`
literal and the complete model rendering. Source mutations still require
`decide` to report the changed equality as false, independently of the tactic.
[The audit](Audit.lean) checks transitive dependencies against
`propext`, `Classical.choice` and `Quot.sound`. Model logs and predictions are under
`target/verification/model.*/`. The negative controls require Lean to reject
duplicate debits on recovery, a replay of an ambiguous gateway request, double-counting an inherited receipt,
overlapping labels, a one-token default budget, an impossible reserve, a misplaced reserve label, bold usage, a half-cell shift or a gap at the price divider, a custom reserve stranded at the end of the window, a misplaced default divider at the start of the reserve, delayed compaction for Astra, automatic adoption of another Codex user, a cancelled Codex login replacing the active connection,
a substituted screenshot in the resumed terminal request,
a filtered sh starting a login profile, a forwarding instruction using the wrong port, a fork following a linked prompt,
an extra Bash write during a denied launch, a terminal fault marked retryable,
lost retry advice, a reversed hook policy, an early hook invocation before a
malformed entry, a subcommand overriding a task, a changed home on rejection,
selecting an alternate choice, accepting two primary choices,
executing an alternate tool, a fourth reminder, an early reminder, suppression by invisible text,
reassignment of a missing image, addition of Vim counts,
deletion of too many words, an incomplete record replacing complete counts, a duplicated
charge, an edit losing repeated items, a stale worktree registration, a merge overwriting an
ignored file, an extra request after a zero wait budget, a new batch
without server advice, an unknown setting granting trust, a refusal changing another
folder’s trust, a missing test, a busy runner writing a diagnostic, an inverted Rust privacy check, a dead composer
after TLS failure, continuation of the wrong session, a clipboard marker
leaking into recall, a discarded reply remaining visible after disconnect,
an image selected by a recovered command, a follow-up charged to the
completed turn, an inclusive spending comparison, a rejected ACP prompt
in the transcript, a tool override, an uncharged refusal followed by a main
request, a stale summary that replaces a concurrent edit, a cut before
all results have arrived, a previous result masking an interrupted call,
an inverted checkpoint generation check, lost counters after recovery,
an inverted call ID comparison, a late result after an interrupt, a
conflicting command suffix, a lock surviving its last owner, deletion
of a busy session, an inverted terminal prefix bound, an unexpected editor
launch, a split report leaking into a prompt, a weakened filename check,
a URL selecting a local file, a backup name attaching a different image,
a file reusing a clipboard number, a subtotal reported as complete, a
discarded provider quote, a positive charge lost to rounding, an absent
counter treated as zero, a quote treated as a token count, a negative
price in an export, overlapping reads accepted as free input, a negative
rate authorizing a request, a negative rate imported from a catalog,
a long summary missing its ending, a reversed private paste guard, an
expanded paste becoming a command, a partial deletion of a folded block,
a private command reaching the provider after resume, a write shutdown
before the reply read, a queued reply lost on peer close, a malformed
MCP page treated as final, a partial list published on failure, a
malformed tool result accepted as successful and a media file written
before rejecting an invalid content block, trimming a live folder name,
ignoring a snapshot lock, prematurely deleting a trace, deleting a
live snapshot after preview, admitting a blank session ID, removing an
ambiguous session, publishing an incomplete export, accepting an
oversized trace prefix and duplicating an item after a crash.

[Paste](Coder/Paste.lean) uses the same ordered checks for its prefix
decision and the Rust it renders in [paste.rs](../src/terminal/paste.rs).
It proves the size boundary, protection of leading blocks, explicit
prefix handling, preservation on recall and the private route through
the manual shell policy. It also proves cut and yank restore the block
and checks numbering across refresh and session switch. The model assumes
normalized scalar counts, line counts and a matching leading block.
[Editor tests](../src/terminal/tests/attachments.rs) measure 48 combinations
of prefix, size, typing and expansion and six edit sequences. A
[terminal test](../tests/cli/terminal.rs) checks real queued and resumed
requests against a loopback provider. Parsing, keyboard input, shell
execution and persistence are tested at those boundaries.

[Pricing](Coder/Pricing.lean) interprets the subtraction expressions and
renders them into [partition.rs](../src/usage/partition.rs). The source
comparison also checks the rate validation and weighted sum against the
Rust template. The model uses signed integer microdollars per token.
`cachePrices` and `catalogRates` compare observations with the expected
behavior after normalization. Decoding provider fields, selecting a price
tier and evaluating the floating-point sum are tested at the process
boundary. Their general correctness remains outside the proof.

[Accounting](Coder/Accounting.lean) measures prices in billionths of a
dollar and rounds the displayed total to millionths. The `partialUsage`,
`usageQuotes` and `roundedUsage` observations read saved Rust metadata.
The history theorems prove that saving and reading the modeled flags
preserves the completeness of each total for arbitrary call lists.
Lean interprets the required fields and renders the same checks for
[evidence.rs](../src/usage/evidence.rs). The runner checks the entire file.
The `usageReports` and `savedUsage` observations compare the availability of
counts and prices in Markdown, HTML, statistics, status, usage and the exit
summary for five provider replies and nine saved records. The model uses
integer amounts and classifies fields as absent, valid or invalid. JSON
decoding, floating point conversion, formatting and the Rust compiler
remain outside the proof.

With [Harbor and Docker](../doc-for-human/harbor.md) installed,
`make prove-harbor` runs seven trials. [The exporter](../tests/harbor_results.py)
compares saved metadata with Harbor's published results and writes one
numeric row per trial. Each optional total uses zero for absence and the
successor of a known amount, including a measured zero. Lean checks the
exact rows, including the stop reason and request count, and rejects both an
invented zero cost and a turn cap reported as normal completion. This extra check trusts
Harbor, the adapter's environment and the exporter for measurement.
With Harbor installed, `make prove-harbor-native` uses the same exporter,
provider and Lean comparison against a [native run](../tests/harbor_native.py).
It measures the adapter context directly. Only Docker checks the Harbor
verifier reward. The ordinary `make prove` checks the accounting theorems
without the optional Harbor dependency.

[Draft.lean](Coder/Draft.lean) proves that searching through an available
number yields the first number free of visible markers. It also proves
the error bounds for truncated KB sizes and rounded MB sizes with ties
going to the even digit. The `attachmentLabels` observation compares the
rendered size characters with the model at eight file sizes. Each case
checks a clipboard capture followed by a dropped file removed before
submission. The [test](../src/terminal/tests/attachments.rs) compares the
saved bytes, displayed numbers and provider message separately. The model
uses integer arithmetic. The Rust decimal formatter is exercised by the
observations and remains outside the proof.

[ImageBoundary.lean](Coder/ImageBoundary.lean) renders the [filename rules](../src/images/boundary.rs).
It treats whitespace classification and path resolution as inputs. In the
model, two reads of a path with at least three characters always contain
one burst of two or more characters. A run of individual keystrokes stays
ordinary text. The proof assumes a contiguous edit and a complete path.
The regex, event dispatch, filesystem, renderer and compiler remain trusted.
`finder` checks actual request text, attachment counts and original PNG
retention through a file replacement. `imageMentions` checks image counts,
`fileCompletion` checks quoted characters and image delivery, and
`busyDrops` checks queueing and capture identity through recall.

[Terminal.lean](Coder/Terminal.lean) renders the [recovery rule](../src/terminal/vt/reports/policy.rs).
The proof takes the recognized length, pause and boundary flags as inputs.
It trusts the byte recognizer, timing, Rust renderer and compiler.
The `splitReports`, `pastedReports`, `terminalKeys`, `firstMessage` and
`terminalModes` observations check those interfaces on concrete inputs.
Split tests inject a timeout only after at least three bytes. A lone Escape
can be a key. Without a pause, digits in the draft can also be part of an
unfinished value. The recognizer takes the longest valid prefix in that case.

[Startup.lean](Coder/Startup.lean) also models ownership during a locked
operation. A refresh retains a managed reference while replacing the
session. The last owner explicitly unlocks, regardless of unrelated copies
of the file descriptor. The proof assumes successful operating system calls
and that the reference count matches the session owners. It excludes the
explicit release at the idle prompt. The [lock test](../src/history.rs)
tries a second real lock as each owner leaves, for one to four owners and
zero to three duplicate descriptors. The [picker test](../src/terminal/tests.rs)
compares the visible choices and trash marker with the model for both
confirmation keys, with and without a competing lock.

[Playback.lean](Coder/Playback.lean) models the serial execution journal.
Its rules render [playback.rs](../src/history/playback.rs). The model
assumes validated identifiers and one active tool. It proves a bound on
matched outputs for every event sequence. The legacy scan retains a count
and a possible common value. Its fold equals the full-list specification
and remains ambiguous after a conflict. These proofs assume correct event
parsing, argument escaping and extraction of candidate prefixes. File
access, UI rendering and the mapping from JSON to the model are tested by
running Coder. [Six handoffs](../tests/cli/pairs.rs) repeat real process
loss across three APIs, switching between ACP and standalone tasks in both
orders. The observations include editor status, the next provider request,
file effects and session counts.

[Journal.lean](Coder/Journal.lean) models the saved prefix as a list of
completed results. A Boolean records whether each result has a shell exit
code. The model proves the totals for arbitrary prefixes, restoration with
the matching generation, rejection of stale data, preservation of totals
for older files and idempotence for repeated recovery. It renders the same
ordered rules as [recovery.rs](../src/session/recovery.rs). The source check
trusts the renderer and Rust pattern matching. The model assumes the counts
fit in 64 bits and each successful commit advances the generation. File
replacement, process death, serializer correctness, external side effects
and construction of native result blocks remain outside this proof.

[Pairs.lean](Coder/Pairs.lean) projects the reverse history scan onto a
single ID. Calls consume later results one at a time. A user prompt clears
the available results. The proof for repeated IDs covers any number of
exchanges with one occurrence of that ID in each. The model uses the
journal's resume transition for saved and interrupted slots. It renders
the Boolean expression for [boundary.rs](../src/compaction/boundary.rs)
and assumes a chronological list of candidates inside the token budget.
Extracting IDs from native messages, computing the budget, merging result
blocks and persisting recovered rows remain process-tested boundaries.

[Compaction.lean](Coder/Compaction.lean) renders both lists of reserved
keys and the predicate in [options.rs](../src/agent/options.rs). This
comparison trusts Rust string equality, slice membership and the renderer.
The model uses the spending policy before each part. Its inputs distinguish
transport failure from a returned reply, and include the charge, retry count
and whether the reply is usable. It assumes the caller correctly determines
whether the transcript changed and whether the replacement is smaller.
Provider parsing, token estimation, the choice of cut point and file writes
are exercised by the process tests.

[Spending.lean](Coder/Spending.lean) interprets an ordered list of decision
rules and renders it as [admission.rs](../src/agent/admission.rs). The kernel
checks the full file. The history model assumes one successful call per
accepted prompt, nonnegative charges in a common unit and a fixed cap.
The comparison assumes the same ordering for Rust's floating-point amounts.
Decimal parsing, rounding, pricing, session I/O, the renderer and the Rust
compiler remain outside this proof. The process cases exercise those
boundaries with a local provider.

[SessionEconomics.lean](Coder/SessionEconomics.lean) takes normalized
counts and nonnegative integer prices as inputs. Rust converts rates to
picodollars, declining unsupported precision or overflow. Existing journal
costs and spending limits keep their own rounding. The lifecycle model
rejects repeated tickets and shows that an unknown summary charge stays
unknown across arbitrary event sequences. It models snapshot integrity as
a validation result; the Rust tests exercise serialization, version checks
and the checksum. The checksum detects mixed or damaged state, not forgery.
`upgrade_history` applies to verified version 1 ledgers: upgrading, saving and
reopening on another route preserves the durable result for the same future
events. `legacyLedger` compares the loaded counts, cache evidence, charges and
compaction history before and after a JSON round trip, and checks rendered
notices for the old savings, extra-cost and break-even variants. `compactionTotals`
compares the PTY footer metrics after a split summary, restart and continuation,
then the saved charges and token counts before and after a model change.
`sessionEconomics` also compares complete footer rows at 12, 40, 54 and 100
columns with Bash off and on. These samples do not prove every terminal layout.

The recovery proofs assume stable unique billing IDs, atomic metadata
replacement, a journal membership check and a single writer per session.
They do not establish filesystem durability or remote provider billing.
The process tests kill a running request and reconstruct committed receipt
states with and without a journal row. [Billing.lean](Coder/Billing.lean)
classifies request evidence and follows the debit, journal append and
transcript merge separately. Rust tests exercise HTTP responses, an idle
Copilot adapter and its synthetic 400, a refused connection, pending
checkpoints, fork recovery and original timestamps in `stats --days`.
The model checks arithmetic, not the accuracy of provider usage reports.
No charge can be reconstructed for a transport failure with no usage evidence.

[Hooks.lean](Coder/Hooks.lean) models a hook by its position, validity and
return status. It renders the two branches of [plan.rs](../src/hooks/plan.rs).
The proof assumes a fixed sequence of validation and command outcomes.
It trusts the renderer, Rust iterator and Result semantics, configuration
parsing, and the shell. The CLI comparison uses files written by real
commands to check the invocation order and the effect on Bash.

For the two pure shell predicates, [Manual.lean](Coder/Manual.lean) defines
the semantics of conjunctions over immutable Boolean parameters and renders
them as Rust. The kernel checks the entire policy file against that rendering
on every run, including the parameter names and negations. This link trusts
the small renderer and Rust's implementation of the Boolean operations.
Argument construction, parsing, queue scheduling, shell execution and the
compiler remain outside that source check. The PTY cases exercise those
boundaries with a loopback provider.

[Steering.lean](Coder/Steering.lean) also renders the four predicates and
the follow-up constructor in [origin.rs](../src/terminal/origin.rs). The
kernel checks the whole file, including the original spellings used for
display and the expanded prompts used on the wire. This trusts the renderer,
the Rust enum, `matches!`, iteration order, `Input::prompt` and string joining.
The delivery model assumes ordered
acknowledgements, one per send, with no consumption until a continuation
starts. The model counts positions even when two prompts have the same
text. The terminal comparisons exercise that case independently.

The follow-up model starts with the pending positions at a response
boundary. It composes the agent's per-turn bound with the decision to
continue, restore input or open one new turn. Cost admission uses amounts
in a common unit. Pricing, floating-point accounting, lock acquisition
and terminal scheduling are outside that proof.

The transcript proof starts with an ordered log tagged by ownership. It
assumes commands are durable, the removal list contains exactly the
provisional positions and the Rust operations on indices implement the
modeled arithmetic. The tests exercise tagging, terminal rendering, queue
recovery and persistence. The proof does not cover those effects or
retract text already written to plain stdout.

The trace model works with sequences of item identifiers. Its validity
checks render the Rust conditions in [delta.rs](../src/trace/delta.rs).
The kernel compares that file, including the iterator expression for the
common prefix. The theorems cover mathematical lists and natural numbers.
Tests exercise Rust iterator behavior, files, JSON, hashing
and transport. The paired runtime fixture also compares the rebuilt request
to every byte received by its local HTTP server.

The selection model assumes a fixed directory listing, valid string names
and Rust’s blank-input classification. It renders the directory checks
in [selection.rs](../src/history/selection.rs). The proof relates a streaming
scan to filtering the entire list before checking metadata. Publication
models an occupied destination and the result of rendering. Tests exercise
actual argument parsing, temporary files, permissions and link handling.
The model does not address concurrent filesystem changes.

The retention proof assumes reported filesystem states and lock outcomes.
It renders the path checks and compares the [lock helper](../src/maintenance/retention.rs)
to its Rust template. The process tests exercise real advisory locks,
modification times and filesystem deletions. The model does not prove
atomicity against simultaneous changes by other processes.

The tool outcome model starts with decoded content and flag categories.
It renders the [result check](../src/mcp/outcome.rs) and models whether
valid, printable or media-bearing results produce output. The block check
requires a type and checks the string in text blocks. Other typed blocks
remain extensible. Media decoding, file I/O, permissions, terminal formatting
and process exit codes are exercised by the Rust test.

The pagination model starts with decoded pages, named items and opaque
cursor identities. Its cursor rules and limit render the matching Rust
branches in [pagination.rs](../src/mcp/pagination.rs). JSON decoding,
filtering items without usable names and cursor string comparison are
exercised by process tests. The proof assumes the server reports an
accurate end of the list.

The framing proof starts with chunks of a valid request through its first
newline and a per-read timeout. The client model renders its send and
receive operations into [framing.rs](../src/mcp/persistent/framing.rs).
It proves a queued valid reply survives either peer state, shows how an
intervening write shutdown can lose it and counts one send in this exchange.
It assumes successful writes and a classified reply. The [Unix socket
test](../src/mcp/persistent.rs) forces an early close with a success,
a server error, empty input and truncated JSON. OS scheduling, socket
flags and parsing remain outside the proof.

The draft model starts with resolved text, file, clipboard and command
output parts. It assumes capture identity has already been resolved and
expansion produces an opaque text part. It
models one submission at a time and navigation through submitted rows.
The editor tests inject PNG fixture bytes at the clipboard boundary and
simulate recovery with a restore event. They check persisted image bytes
and both session and cross-session recall. Native clipboard access, parsing
and recovery of a draft cleared with Ctrl+C lie outside these proofs.

The launch model starts with decoded records in recency order. It assumes
valid IDs, stable storage and a fixed project during selection. It covers
implicit continuation and accepting the first picker entry. Explicit IDs,
picker edits and the plain line prompt have separate Rust coverage.

The switch model uses transcript occupancy to decide whether a fork can
proceed. It abstracts away file contents and locks. The terminal comparisons
also check that the parent transcript and configuration stay unchanged.
For an uncapped interactive run, the Rust agent uses the largest unsigned
32-bit integer. The budget proof uses that same upper bound.

The preferences model assumes a stable API protocol and supported choices
that require no change to the other setting. Model-specific defaults,
catalog fitting, transcript conversion and authentication are separate
operations. The concurrent test uses one completed turn between prompts.

The Rust harness, fixture setup, observation encoding, compiler and OS are
trusted. The TLS fixture observes ClientHello bytes before encryption. HTTP
methods come from a separate loopback fixture. The main agent model assumes ordinary
storage and scheduling, a fixed permission per prompt, distinct tool slots,
one tool at most per reply, no compaction or concurrent steering, and no
transport retries beyond the modeled fallback. It describes the dual-provider
startup hazard explicitly. It makes no claim about every possible Rust panic,
a remote service, or every path in Coder. The universal results apply to the
Lean definitions. Agreement with Rust covers the captured inputs and effects.

Register new Rust tests in `rust-tests.txt`. To extend semantic replay, specify
the rule and prove it, register the theorem in `Audit.lean`, add cases to
`Coder.lean` and collect observations through the real Rust entry point.
Add the observation name to the test's row in `rust-tests.txt` and verify
that changing a captured outcome fails replay.
