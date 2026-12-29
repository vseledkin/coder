# Build and verify Coder

[Agent guides](README.md)

Use `make check` for formatting, linting and conformance. Run the model and implementation checks independently while investigating a failure.
The MBX adapter defaults to 10 Cargo jobs and 10 Rust test threads. Verification
uses up to 10 [evidence slots](../verification/README.md#parallel-evidence-collection),
10 Lean threads and 10 single-threaded mutation workers in separate stages.
Use `make check-serial` for serial evidence and negative controls or set
`CODER_VERIFY_JOBS` to tune the [mutation pool](../verification/README.md#parallel-negative-controls).
Run one full verification at a time; the worker pool is internal to each run.

[Mr Boxington](build-acceleration.md) is required for Rust development. The Make targets invoke MBX by default.

## Use a key or ChatGPT from the repository

For development commands, [install MBX](build-acceleration.md) first. To use an OpenAI API key from the command line, run these commands from the repository root.
When `make login-openai` asks for the key, paste it and press Enter.
The terminal hides the input.

```sh
make login-openai
make status
make run-openai PROMPT="Hello"
```

For ChatGPT sign-in, use `make login`. Run `make hello` to send a short
prompt with the default credentials, or `make run PROMPT="Your question"`
to supply your own. Run `make help` for all targets.

## Run a development build

The development Make targets use [MBX](build-acceleration.md) by default.

```sh
make build
./target/mbx/dev/debug/coder login
./target/mbx/dev/debug/coder status
./target/mbx/dev/debug/coder -p "Explain Rust ownership in one paragraph."
```

Use `./scripts/mbx-cargo build --locked --no-default-features` to omit the Google SDK.

## Common Make targets

```sh
make chat                      # direct questions
make chat-agent                # enable unsandboxed Bash
make sessions                  # list conversations in this directory
make continue                  # latest local conversation, tools off
make continue-agent            # latest local conversation with Bash
make resume ID=20261213-104215-abc  # substitute a unique prefix from make sessions
make stats                     # usage across sessions for the last seven days
```

`make hello`, `make run`, and `make run-openai` send direct questions without
tools or automatic project instructions. Both direct questions and agent
tasks save a local transcript. The following example grants **unsandboxed Bash**.
Use only in a trusted checkout. `make agent` uses the [Freehand prompt](../src/prompt.md).
Interactive sessions also use [progress instructions](../src/progress.md) by default.

```sh
make trust
make agent PROMPT="Run make test and summarize the results."
```

## Verify the Lean model and Rust implementation

Use Elan for [Lean verification](../verification/README.md). Both commands
can run independently from the project root.

```sh
make lean-verify-model
make lean-verify-implementation-conform-to-model
```

The first command checks the design, its proofs and the bundled catalog
without Cargo or network access. The second needs Python 3, curl and HTTPS
access to OpenAI and models.dev. Set `CODER_VERIFY_CODEX=1` on the second
command to compare the visible models of an existing Codex sign-in as well.
See [catalog verification](../verification/README.md#model-catalog-and-external-evidence)
for source timestamps, evidence files and how to review changed rates.

The second command builds and tests Coder against the model. It follows a standalone
task across 11 launches and a terminal conversation across four turns.
The terminal test drops a screenshot, interrupts a streamed reply, submits
the recovered draft and resumes the conversation in a fresh process.
The [CI workflow](../.github/workflows/verification.yml) runs the two commands
as separate jobs on pull requests targeting `master` and on pushes to `master`.
`make prove` runs the second command. `make check` adds formatting and Clippy.
Lean checks every compiled
test name and result against the [test plan](../verification/rust-tests.txt).
The runner repeats the first secure WebSocket turn with Vertex disabled.
With the local Freehand checkout present, it also runs the reference tests
using Python 3. The following commands use the project MBX adapter,
the Rust toolchain and the usual native build dependencies.

```sh
./scripts/mbx-cargo test --locked
./scripts/mbx-cargo test --locked --all-features
./scripts/mbx-cargo fmt --check
./scripts/mbx-cargo clippy --locked --all-targets --all-features -- -D warnings
```

## Test environments

The tests use temporary homes, loopback HTTP servers, simulated browser
callbacks, a test Copilot adapter, and real local Bash commands. They require
no provider accounts. Building and running Coder does not require the
reference checkout.

### Codex sign-in verification

The [Lean model](../verification/Coder/Login.lean) covers sign-in outcomes,
source selection and cleanup. The [CLI tests](../tests/cli/codex.rs)
compare 8 sign-in cases and 12 lifecycle cases with Lean. The remote
OAuth service and OS keyring are outside the model.

## Measure rendering

Ratatui renders the screen and Crossterm handles terminal events and raw mode.

For development, run `CODER_TUI_METRICS=1 coder` in a terminal. After
leaving full-screen mode, Coder prints one line to standard error. It counts
completed draws (`requested`), frames sent (`written`), changed cells
(`cells`), frame bytes including synchronization markers (`bytes`), total
draw time including output (`draw_us`), and average frame bytes per second
across the session (`bytes_per_second`). A cursor-only update counts as a
frame but changes no cells. The counters exclude terminal setup, teardown
and the scrollback copy. They record no prompts or screen text.

## Maintain the guides

Keep the [project README](../README.md) focused on installation and the
first successful run. Put detailed instructions in one guide per task.
When behavior changes, update the guide and its examples in the same
change. Keep usage, features and high-level explanations in the
[user guides](../doc-for-human/README.md). Put build and test procedures,
implementation details, design proposals, verification, benchmarks and release
instructions in the [agent guides](README.md). Link each new page from its
own index and back to it. Use relative links and show how to verify the result.

For a user-facing change, follow the [feature checklist](features.md). Run
`make -j2 check-docs` for navigation, examples, command coverage, images and
proof references. `make proof-index` alone needs only Lean and the model
checkout. Before handoff, run `make -j2 check-system` once.

## Package a release

`make dist` produces a local candidate only. Before distribution follow
[the release gates](release.md).

`make install` is for local use. To redistribute Coder, build an archive with
its [MIT license](../LICENSE), [third-party notices](../THIRD_PARTY_NOTICES.md)
and dependency license texts. Packaging requires Python 3.11+ and two Cargo
tools in addition to the normal Rust build prerequisites:

```sh
cargo install --locked cargo-deny --version 0.22.3
cargo install --locked cargo-about --version 0.9.3
make licenses
make dist
```

`make licenses` checks the [license policy](../deny.toml) and writes a report
for Apple Silicon and Linux GNU (ARM64 and x86-64) under `target/dist/`.
The reports cover the locked normal dependencies of the CLI and voice
helper, including Metal on macOS and the embedded whisper.cpp notice. Each report must account for every package in `cargo tree`.
Review changed licenses, bundled data and attribution files when updating
dependencies. A passing automated check cannot establish redistribution rights.

The Cargo release profile uses fat link-time optimization, one codegen unit
and symbol stripping to reduce download size. This costs extra build time.
Use a debug build for local debugging. Never strip a signed executable.

Run `make dist` on each release host. It checks policy, generates notices for
that target and packages a native release build. It does not publish anything.
Distribute the complete `coder-VERSION-TARGET.tar.gz` and its `.sha256` file.
From their directory, verify the checksum before extracting the archive:

```sh
shasum -a 256 -c ./*.tar.gz.sha256
```

The [license workflow](../.github/workflows/licenses.yml) checks the source
package, all three reports and a Linux release archive on pull requests targeting
`master` and on pushes to `master`.

## Data sources and licenses

[Microsoft Freehand](https://github.com/microsoft/FreeHand) supplies the
agent design, CLI behavior and service presets. Coder builds and runs
independently. The [comparison suites](parity-tests.md) use temporary
copies of the reference checkout. The [historical issue log](https://github.com/vseledkin/coder/blob/aa29271d58f0120cc1131a4bab7147b9df7566a8/freehand-bugs.md)
documents defects found in that checkout and the behavior Coder should
preserve. See the [Freehand MIT license](../LICENSE-Freehand).

```text
models.dev ── model data ───────┐
                                ├─ Freehand (Python) ──► Coder (Rust)
pi-mono ───── compaction logic ─┘

models.dev ── optional catalog refresh ───────────────► coder models --sync
```

### Model data

Freehand's [snapshot script](https://github.com/microsoft/FreeHand/blob/main/scripts/model-metadata.py)
reads the [models.dev catalog](https://models.dev/) and writes
`src/freehand/model-metadata.json`. Coder bundles its `efforts` table as
[`efforts.json`](../src/efforts.json) and its `models` table as
[`capabilities.json`](../src/capabilities.json). The snapshot records
SHA-256 `54c11b505e87be6cc09a8a40dd19a85f3767652624e5c27e7299f79942755a36`
for the original catalog download.

Running [`coder models --sync`](../src/catalog.rs) fetches fresh metadata
and prices directly from models.dev by default. It updates the local cache
and leaves the bundled tables intact. See [how Coder selects a value](../doc-for-human/models.md#find-the-context-window-and-price-profile)
and the [models.dev MIT license](../LICENSE-models.dev).

### Context compaction

Freehand [credits pi-mono](https://github.com/microsoft/FreeHand/blob/main/THIRD_PARTY_NOTICES.md)
for the rules that choose where to split a conversation, estimate tokens
and summarize older messages. The [pi-mono repository](https://github.com/badlogic/pi-mono)
now lives at [earendil-works/pi](https://github.com/earendil-works/pi).
Pi also uses models.dev in [its own catalog](https://github.com/earendil-works/pi/blob/main/packages/ai/README.md).
Coder gets its bundled data through Freehand.

Coder's [Rust implementation](../src/compaction.rs) adapts Freehand's
Python version but changes when compaction runs. By default, Coder tries
to compact before crossing into
a higher input price tier. See [compaction settings](../doc-for-human/context.md#configure-automatic-compaction)
and the [pi-mono MIT license](../LICENSE-pi-mono).

---

[Compare Coder with Freehand](parity-tests.md) · [Install Coder and send your first message](../doc-for-human/getting-started.md)
