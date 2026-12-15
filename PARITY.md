# Coder compatibility with Freehand

The reference is the checkout under `external/FreeHand-main`. The Browser
and Desktop interfaces are excluded. Browser-based OAuth callbacks and
standalone HTML session exports remain part of the CLI.
Confirmed upstream defects and the behavior Coder must preserve are
tracked in [freehand-bugs.md](freehand-bugs.md).

## Reproduce the checks

Run the commands from the Rust project root. Each comparison that needs
Freehand runs a temporary copy. The Coder executable has no dependency on
that checkout.

| Command | Evidence | Limits |
|---|---|---|
| `make check` | Formatting, Clippy and `make prove`, including PTYs, isolated homes, loopback providers, snapshots and real shell commands | Eleven reference tests run when the checkout is present. |
| `make lean-verify-model` | Build the design, generate both product journeys and audit 360 Lean declarations | No Rust execution or reference checkout required. |
| `make lean-verify-implementation-conform-to-model` (also `make prove`) | [Lean design](verification/README.md), every Rust test result against the checked-in plan, TLS with and without Vertex, 100 observation comparisons including an 11-launch task journey, a four-turn terminal journey, shell, input, spending, request and compaction policies, and 104 negative controls | The kernel checks model proofs, observation equality and 28 complete rendered Rust files. The Lean test runner checks test identities and outcomes. |
| `make parity` | 1,656 request bodies and 34 decoded replies across three APIs, 215 pricing checks, 5,148 context windows, 7,853 effort lookups, streamed output limits, tool effects, shared locks, alternating turns with a live Freehand agent, custom prompt reloads, both directions of session handoff, compaction, snapshots, replay and trace verification | Uses scripted replies and a local Python runtime. |
| `make parity-cli` | 71 selected upstream cases per executable including eight discovery errors and timeouts, four [cross-client MCP tests](tests/mcp_interop.py), three [export and trace comparisons](tests/export_interop.py), ten [print continuation, preference, skill and retry comparisons](tests/launch_interop.py) and three [summary and price comparisons](tests/summary_interop.py) | The bridge maps product names and home paths and enables Bash for agent tasks. It selects tests that can invoke another process. |
| `make parity-runtime` | 222 shared cases per implementation including eight [shell comparisons](tests/shell_interop.py) and 21 [provider retry cases](tests/retry_interop.py) covering byte-exact standalone request replay, Vertex AI setup and inference, standalone tasks, locks, damaged metadata, HTTP headers, follow-ups, resume, hooks, tool effects, rejected edits, images, service tiers, WebSockets, token refresh, limits and retries | Local providers and temporary homes. The [bridge](tests/task_bridge.py) seeds some sessions using Python, checks each program's own version and requires a Rust process invocation for every Coder case. One case sends the Rust event stream to Freehand's retry renderer. Another uses Python to simulate a crash and verifies the recovering runner's next request. Four shared image rejection cases use an HTTPS URL. The original four file URI cases run on Freehand. Two [Coder cases](tests/private_images.py) require local omission on edit and resume. |
| `make parity-terminal` | Eight upstream process cases, forty-four [editing and session cases](tests/terminal_editing.py) and five [queue comparisons](tests/terminal_queue.py) per executable, plus one [long-turn comparison](tests/terminal_notifications.py) with four concurrent sessions | Uses pseudo-terminals, simulated appearance reports, captured OSC 52 writes and loopback HTTP and WebSocket models. The notification test waits 30 seconds and checks the bell and off settings. It does not display a macOS notification. |
| `make parity-acp` | 14 upstream process cases and four [HTTP MCP cases](tests/acp_http.py) per executable, 19 ACP SDK 1.1.0 cases across the two programs and one 0.8.1 smoke test per executable. Covers cancellation, disconnects, simultaneous clients, loaded messages, interrupted and rewound tools, images, retries, stateful MCP tools and removed server names. | The SDK validates real stdio traffic. Tests of private Python objects are omitted. |
| `make parity-neovim` | Each executable runs in the CodeCompanion ACP client on headless Neovim. Checks a file edit, a client-supplied MCP tool, running output, cancellation, idle state, process restart, history replay and a follow-up. | The plugin uses a local model. Graphical editor controls are outside this check. |
| `make parity-copilot` | Two upstream SDK contract tests and four native SDK process cases. Each runner returns a Bash result to a loopback model and withholds tool calls when a managed setting arrives during inference. | Uses the pinned SDK with simulated authentication and policy input. Requires a supported platform and a runtime download on first use. |
| `make parity-harbor` | Native adapter checks and seven non-root Docker trials verify output, transcript, tool count, stop reason and usage. Five trials make two calls covering complete, missing, quoted, zero and unpriced usage. Turn and cost limits each stop after one call. | Builds for the engine's Linux architecture unless a binary is supplied. Uses a local model service. See [Harbor setup](doc-for-human/harbor.md). |
| `make prove-harbor-native` | The seven accounting trials run with the native Rust executable and the same provider fixture and Lean expectations. | Uses local temporary directories. Container setup and reward collection require Docker. |
| `make prove-harbor` | Runs those trials and checks the [saved and published totals](tests/harbor_results.py) against [Lean](verification/Coder/Accounting.lean). | Rejects two altered reports that turn an unknown charge into zero or count a turn limit as completion. |

## Coverage by feature

| Area | Examples of behavior checked | Test files |
|---|---|---|
| Home and sign-in | Private home beside a Freehand installation, explicit overrides, trust, masked key entry, canceled sign-in, provider changes, selective logout, OAuth callback and refresh | [Setup](tests/cli/setup.rs), [CLI](tests/cli.rs), [gateway](tests/cli/gateway.rs) |
| Terminal | Multiple search matches on a line, narrow activity labels, built-in command discovery, drop capture with escaped filenames, image previews, folded paste edits, prefix handling and private shell isolation, undo, queue recovery, missing credentials, model confirmation, theme reports, scrollback, wrapped text selection, suspend and resume, interrupt and terminal restoration | [UI](src/terminal/tests.rs), [Input](src/terminal/vt.rs), [Comparison](tests/parity-terminal.sh), [Job control](tests/cli/terminal.rs), [runtime](tests/cli/runtime.rs) |
| Provider summaries | Fragmented titles, multiple steps, three display modes, interrupted titles, replay and print mode. Plain chat and print-mode resume check OpenAI and Anthropic request fields. | [Process tests](tests/cli/summaries.rs) and [paired terminals](tests/terminal_editing.py) |
| Pricing | Compare per-call and accumulated amounts for all 52 Freehand models at and above their thresholds, including gateway aliases, conflicting quotes, custom rates, synced rates and unknown models. Spending limits retain higher quotes across resume. | [Runtime fixtures](tests/provider_requests.py), [accounting comparison](src/agent/conformance.rs) and [limit tests](tests/cli/options.rs) |
| Cost display | ChatGPT plan estimates retain the API-equivalent label through resume, status, usage and export. Charges for direct API sessions use the regular dollar label. | [Cost tests](tests/cli/summaries.rs) and [paired price checks](tests/summary_interop.py) |
| Tool recovery | Reused IDs across prompts, interrupted parallel calls, in-flight edits, native result order, repeat resume and rejection of duplicate live calls | [Provider processes](tests/cli/pairs.rs), [checkpoint migration](tests/cli/runtime.rs), [Lean model](verification/Coder/Pairs.lean) |
| Context compaction | Three APIs, refusal and malformed payload accounting, split summaries, retry, silent stream timeout, request isolation, concurrent edits and overflow recovery | [Compaction](tests/cli/compaction.rs), [runtime](tests/cli/runtime.rs), [Lean model](verification/Coder/Compaction.lean) |
| Context edits | A real terminal displays a viewed PNG before the next response, chains edits, keeps manual command results after rejection and distinguishes estimated context from measured usage. The 85% warning and Anthropic cache counts have regression tests. | [Terminal sessions](tests/cli/terminal.rs) and [provider checks](tests/cli.rs) |
| Agent templates | Edits between submissions preserve whitespace, expand provider placeholders and enable or disable progress instructions. A shared session compares the rendered prompt with Freehand on three successive loads. | [Live reload](tests/cli/terminal.rs) and [reference comparison](tests/cli/runtime.rs) |
| Commands during a turn | A held request allows usage and theme changes, leaves a session switch in the draft and returns pending messages after an error. A queued custom command keeps the prompt captured on submission even if its file changes. | [Terminal process tests](tests/cli/terminal.rs), [Commands](src/console/live.rs) |
| Command output | Group summaries, failure tails, live scrollback, full multiline scripts, stopped commands and replay after restart | [Command rendering](src/terminal/transcript/commands.rs), [Terminal process tests](tests/cli/terminal.rs) |
| Interactive rewind | Turn selection, cancel, conversation only, files only, combined restore, conflicting local edits and the next model request | [Rewind](src/console/rewind.rs), [Terminal process tests](tests/cli/terminal.rs) |
| Interrupted replies | A loopback provider ends a stream after the first paragraph appears. The native terminal must display that paragraph once after retry and send it once in the next request. | [Terminal process test](tests/cli/terminal.rs) |
| Vertex AI | Project selection, sign-in guidance, workload credentials, retrying a stalled exchange, token reuse, refreshing a rejected token, Claude streaming and separate editor sessions | [Google SDK](tests/cli/vertex.rs), [ACP](tests/cli/acp.rs), [reference bridge](tests/task_bridge.py) |
| Copilot | Streaming, cancellation during pipe writes and reads, session reuse, account changes, retry limits, tool handoff, policy checks and refusal handling | [Adapter process](tests/cli/copilot.rs), [native SDK](tests/copilot_native.py) |
| Providers | Gateway routing and model switches, metadata refresh, tool pairing, cached usage, quota failures, stream recovery, proxy tunneling, plan diagnostics | [Request comparison](src/agent/conformance.rs), [Freehand fixtures](tests/provider_requests.py), [provider settings](tests/cli/options.rs), [gateway](tests/cli/gateway.rs), [runtime](tests/cli/runtime.rs) |
| Turn limits | Output cutoffs across three APIs, continuation, incomplete streams, skipped tools, empty replies, usage accounting and timeout validation | [Limits](tests/cli/limits.rs), [streamed task](tests/cli/runtime.rs) |
| Sessions | Two idle terminals, busy draft recovery, editor locking, delayed titles, external removal, resume, fork, locks, damaged metadata, untitled sessions, interrupted tools, transcript edits, context limits, compaction, rewind, export, trace and cleanup | [History](tests/cli/history.rs), [terminal processes](tests/cli/terminal.rs), [runtime](tests/cli/runtime.rs) |
| Progress | Silent tool calls, elapsed time, reminder limits, native message roles, saved preferences and model request counts | [Scheduling](src/progress.rs), [provider requests](tests/cli/progress.rs) |
| File recovery | Checkpoint timing, Git object sharing, live comparisons with path filters, plain folders, nested repositories, cleanup under active locks, paths ending in whitespace, stale locks, timeouts, oversized files, multi-turn merges, conflict recovery, concurrent sessions and undo after a legacy fork | [Snapshots](tests/cli/snapshots.rs), [runtime](tests/cli/runtime.rs), [timeout tests](src/snapshots.rs) |
| Agent tools | Bash preference and sh fallback, filtered login behavior, character limits, shell policies and hooks, saved project opt-outs, trusted skills, MCP stdio and HTTP, persistence, media, worktrees and file restoration | [Runtime](tests/cli/runtime.rs), [MCP](tests/cli/mcp.rs), [shared MCP server](tests/mcp_interop.py), [CLI comparison](tests/parity-cli.sh) |
| Editor | Protocol negotiation, concurrent projects, cancellation, history, images, shared locks, and private MCP tools with separate workers | [ACP](tests/cli/acp.rs), [ACP comparison](tests/parity-acp.sh), [SDK client](tests/acp_client.py) |
| Benchmarks | Harbor setup, task delivery, execution and usage reporting | [Adapter](coder_harbor.py), [trial](tests/parity-harbor.sh) |

## Intentional differences

- Coder starts [automatic compaction](doc-for-human/context.md#configure-automatic-compaction)
  below a higher input rate by default. The ruler and the agent use the
  same limit. An explicit opt-out restores the window-based fallback.
  For small windows Coder scales the default reserve and retention. It
  validates the active model budget before accepting a prompt or changing
  models. A threshold without an explicit opt-out activates the custom limit.
- Coder uses `~/.coder` by default. It leaves the previous Freehand home alone.
  Explicit `CODER_HOME` takes priority over `FREEHAND_HOME`.
- When the Unix socket path would exceed 96 bytes, Coder uses a private
  `/tmp/coder-mcp-…` directory keyed by home. Freehand uses a per-user
  temporary path. The two programs can share a running worker through a
  home-local socket. Long-path fallback workers stay separate.
- Coder checks the MCP result envelope, content blocks and error flag
  before rendering or saving media. Malformed replies fail without output
  on stdout. See [FH-026](freehand-bugs.md#fh-026--invalid-mcp-call-results-can-look-successful).
- Coder requires a tools array on each MCP page and rejects invalid
  cursors, including `false` and `0`, before publishing any tools.
  See [FH-025](freehand-bugs.md#fh-025--a-malformed-mcp-page-silently-truncates-tool-discovery).
- Coder reads a persistent MCP reply as soon as it sends the request line.
  This preserves queued replies when a peer closes early on macOS.
  See [FH-024](freehand-bugs.md#fh-024--a-fast-mcp-reply-can-be-lost-on-macos).
- Folded blocks starting with `!` or `/` are messages. A leading `!!`
  stays visible in private shell mode even for large pastes.
  See [FH-023](freehand-bugs.md#fh-023--large-private-shell-pastes-reach-the-model).
- Coder adds **Continue with ChatGPT (codex)** as a separate credential
  source for its native Responses client. Only authentication uses the
  Codex credential store and CLI. [Login tests](tests/cli/codex.rs) cover the menu,
  private and shared accounts, prompt isolation, cancellation, endpoint
  restrictions and disconnection.
- The welcome screen uses the product name without a logo. Coder uses
  Ratatui for the terminal. Layout, status messages and statistics formatting
  can differ, including exact token counts in place of rounded millions.
- Readable exports omit rewound turns. HTML keeps the original screenshot
  association across rewinds and only embeds saved local attachments. A
  journal entry cannot point the exporter at an arbitrary image on disk.
- Implicit continuation includes worktrees linked to the selected project.
  The plain line prompt can continue scripted tasks. An invalid explicit
  resume ID stops startup even in the terminal. Coder rejects its own
  `--auth` override on resume to avoid silently changing authentication.
- A gateway model change that switches API protocols converts the transcript.
  Coder saves the new model with that conversion, including on a command-line
  resume. Within a protocol the launch flags on resume are temporary.
- Bash requires `--allow-bash` on each run, including ACP and resumed sessions.
  The Harbor adapter enables it in the task environment.
- The rewind confirmation starts on “Never mind”. Only interactive confirmation
  permits overwriting conflicts. Coder saves the recovery checkpoint across
  restarts and offers to restore only the replaced files on the next undo.
- Coder bounds live command previews to the first and last 64 KiB and
  preserves the full output in the session log.
- An idle terminal refreshes the conversation on submission. It requires a
  restart if the connection has changed to a different service. If another
  process removed the session, the terminal preserves the draft in a new one.
  Project files require both current folder trust and session permission.
- Coder skips calls individually marked incomplete, in progress, or failed
  even if their arguments parse successfully. Each receives a paired result.
- Cleanup preserves snapshots for names ending in whitespace and skips
  busy snapshots, sessions and trash in both preview and apply. See
  [FH-027](freehand-bugs.md#fh-027--cleanup-deletes-snapshots-for-live-folders-ending-in-whitespace)
  and [FH-028](freehand-bugs.md#fh-028--cleanup-ignores-active-repository-and-session-locks).
- Coder moves a removed session and its trace into private trash for recovery
  until garbage collection. It refuses to overwrite exports and redacts
  provider diagnostics. Old Coder traces remain readable by Coder.
- Coder accepts custom prices in home settings as well as session config.
  Freehand uses the session config for custom prices. Coder retains its
  extra GPT-6.3 Astra estimate when neither synced rates nor a provider
  quote are available. A higher quote counts against a spending limit
  separately from the displayed total.
- Coder records known charges as a subtotal if any calls lack prices or
  usage. It keeps the total marked unknown and stops capped runs before
  another call. The [spending tests](tests/cli/spending.rs) check that
  rejected prompts and images stay out of saved history in ACP, standalone
  tasks and print mode. See [FH-006 and FH-007](freehand-bugs.md#fh-006--unknown-cost-allows-another-capped-request).
- Coder checks spending between summary requests and excludes legacy
  function overrides from Chat Completions. See [FH-008 and FH-009](freehand-bugs.md#fh-008--a-split-summary-can-exceed-the-spending-limit).
- Coder matches each saved result to one occurrence, rejects duplicate
  live tool IDs before dispatch and skips compaction of ambiguous tool
  groups. See [FH-010 through FH-012](freehand-bugs.md#fh-010--reused-call-ids-hide-interrupted-work).
- Coder saves completed results and counts before starting the next tool.
  See [FH-013](freehand-bugs.md#fh-013--a-hard-exit-loses-completed-work-from-a-tool-batch).
- Replay skips mismatched tool results and keeps ambiguous legacy text
  clipped. See [FH-014 and FH-015](freehand-bugs.md#fh-014--journal-replay-can-give-a-command-the-wrong-output).
- An unfinished appearance reply can be interrupted by a paste, a new
  report or the first prompt. See [FH-016](freehand-bugs.md#fh-016--an-unfinished-color-reply-can-swallow-the-first-prompt).
- Coder checks the entire unquoted image name before choosing a file.
  A backup suffix or query string prevents a shorter match.
  See [FH-017](freehand-bugs.md#fh-017--a-longer-name-can-send-a-different-image).
- Installation and updates use Cargo. Harbor uses a Python adapter on the
  host and a compiled Rust binary inside the task. The optional Copilot
  bridge uses its separately installed SDK.
- Harbor preserves the distinction between a measured zero and an
  unknown total. See [FH-018](freehand-bugs.md#fh-018--harbor-publishes-an-incomplete-cost-as-the-trial-total).
- Coder marks incomplete token counts in statistics and reports unknown
  totals in session summaries. It tracks prices separately from counts.
  See [FH-019](freehand-bugs.md#fh-019--missing-usage-looks-like-a-free-call).
- Coder rejects negative rates and inconsistent cache counts before
  estimating a charge. See [FH-020 and FH-021](freehand-bugs.md#fh-020--a-negative-cache-price-can-bypass-a-spending-limit).
- Full summaries keep the entire first line, including text beyond the
  title preview. See [FH-022](freehand-bugs.md#fh-022--full-summaries-lose-the-end-of-a-long-first-line).

- Standalone tasks use Freehand’s sibling trace layout. Coder adds
  `trace --task DIR`, repairs interrupted final records on resume, displays
  trailing edits and refuses to export a request that fails verification.
  See [FH-031 through FH-033](freehand-bugs.md#fh-031--resuming-a-trace-can-lose-the-next-request).
- Coder recognizes manual skill flags after long headers and before inline
  YAML comments. Listings preserve literal closing tags and display each
  entry on a single line. See [FH-034 through FH-036](freehand-bugs.md#fh-034--manual-skills-can-appear-in-model-context).

- Folder trust keeps exact path keys, model names stay on one line,
  loopback inference bypasses proxies even on fallback, CONNECT retries
  honor backoff, and quoted file completions keep the requested path.
  See [FH-041 through FH-045](freehand-bugs.md#fh-041--trailing-whitespace-can-merge-two-repositories-trust-decisions).

- A new API endpoint needs its own credentials. Coder also handles
  partial logout, filters terminal output, restores shell modes on
  termination, preserves healthy MCP sessions after tool errors and
  accepts retry waits exactly at the cap. See [FH-046 through FH-055](freehand-bugs.md#fh-046--changing-the-api-address-forwards-a-saved-credential).

- Coder checks linked checkout identity and protects ignored files during
  merge and removal. ACP rejects unsupported audio and keeps the editor's
  output limit separate from model clipping. Gateway conversion preserves
  parallel tool results and images. Throttling leaves history intact.
  See [FH-056 through FH-062](freehand-bugs.md#fh-056--merging-a-linked-branch-can-overwrite-ignored-files).

- Regional presets check the service address and credentials before use.
  Skill expansion preserves literal paths. Trace edits count repeated
  messages, and usage reports handle repeated snapshots and revised counts.
  See [FH-063 through FH-071](freehand-bugs.md#fh-063--changing-an-azure-deployment-can-preserve-the-old-model)
  and the additional [manual skill cases](freehand-bugs.md#fh-034--manual-skills-can-appear-in-model-context).

- Coder reserves image numbers after deletion, rejects redirected image
  directories, distinguishes file redirects from quoted text in command
  summaries and sends previews without requesting streaming usage. Vim
  deletions with an empty range or missing target preserve the draft.
  See [FH-072 through FH-076](freehand-bugs.md#fh-072--a-missing-attachment-shifts-later-images-to-earlier-messages).

- Coder selects the primary Chat Completions choice before dispatch and
  preserves refusal signals across Responses events. It combines reasoning
  fragments by index and type, and matches provider domains on label
  boundaries. See [FH-084 through FH-087](freehand-bugs.md#fh-084--chat-alternatives-share-one-stream-accumulator).
- A blocked MCP write consumes the request deadline. Snapshot undo rejects
  redirected lock files and ambiguous path aliases. See
  [FH-088 through FH-090](freehand-bugs.md#fh-088--mcp-timeout-omits-a-blocked-request-write).
- Slash commands support multiline arguments. Only images chosen in the
  draft can be attached. An explicit null project stays personal on fork.
  See [FH-091 through FH-093](freehand-bugs.md#fh-091--slash-commands-fail-on-multiline-arguments).

- Coder rejects a mixed print task and subcommand before either can run.
  Cleanup refuses to infer that every trace is orphaned when an archive
  directory is damaged. Provider checks accept only the fixed shell probe.
  See [FH-094 through FH-096](freehand-bugs.md#fh-094--a-subcommand-silently-replaces-a-print-task).
- Model discovery handles pagination and catalog collisions. Markdown
  exports adapt code fences to the enclosed data. A closed terminal
  cancels a pending turn cleanly.
  See [FH-097 through FH-101](freehand-bugs.md#fh-097--a-catalog-alias-replaces-an-exact-models-price).

- Coder checks blocking hooks before invoking any entry, verifies hidden
  edits before worktree removal, preserves image detail on gateway switches
  and keeps local fallback paths out of image requests. Auto theme handles
  the xterm grayscale ramp. See [FH-102 through FH-108](freehand-bugs.md#fh-102--a-misspelled-allowlist-restores-full-shell-inheritance).
- Coder stops retries after account changes, isolates persistent MCP
  workers, limits the text sent for automatic titles, clips complete
  graphemes and checks nested provider failures for terminal codes.
  See [FH-109 through FH-115](freehand-bugs.md#fh-109--a-retry-can-cross-accounts-or-reuse-a-removed-key).

- Coder prevents cross-session MCP bindings, rejects redirected session
  artifacts and preserves complete characters during transpose. It protects
  ignored worktree paths and remembers snapshot exclusions literally.
  Regional presets require resolved settings. SSH instructions use the
  bound callback port. See [FH-116 through FH-122](freehand-bugs.md#fh-116--an-editor-binding-can-select-another-sessions-tools).

- When settings move to another endpoint, Coder drops account aliases and
  model-specific options. Coder estimates imported costs per request,
  suppresses impossible cache percentages and strips multiline commands
  from saved output. See [FH-123 through FH-125](freehand-bugs.md#fh-123--imported-usage-can-miss-long-context-rates),
  [FH-021](freehand-bugs.md#fh-021--cache-reads-and-writes-can-exceed-total-input)
  and [FH-046](freehand-bugs.md#fh-046--changing-the-api-address-forwards-a-saved-credential).

## Verification boundaries

The [standalone journey](verification/Coder/Product.lean) checks one task
through 11 launches. The [terminal journey](verification/Coder/Interactive.lean)
checks the live draft, saved conversation and outgoing requests across
an interruption and restart. It uses a pseudo-terminal and a local provider.
The test inventory also includes ordinary Rust assertions. Only tests with
a third column in the [test plan](verification/rust-tests.txt) supply
observations for comparison against a Lean prediction.

A passing comparison covers the selected behavior. Live subscription
billing, production cloud credentials, provider-specific deployment
settings, other editors, and arbitrary Harbor task images require
separate checks. The repository tests use local fixtures for these services.
Neither a passing Rust suite nor a count of upstream tests certifies every
upstream behavior.
