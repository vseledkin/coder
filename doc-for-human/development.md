# Build and verify Coder

[All guides](README.md)

Use `make check` for formatting, linting and conformance. Run the model and implementation checks independently while investigating a failure.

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
using Python 3. Building and using Coder and
running the following Rust checks require only the Rust toolchain and
the usual native build dependencies.

```sh
cargo test --locked
cargo test --locked --all-features
cargo fmt --check
cargo clippy --locked --all-targets --all-features -- -D warnings
```

## Test environments

The tests use temporary homes, loopback HTTP servers, simulated browser
callbacks, a test Copilot adapter, and real local Bash commands. They require
no provider accounts. Building and running Coder does not require the
reference checkout.

## Maintain the guides

Keep the [project README](../README.md) focused on installation and the
first successful run. Put detailed instructions in one guide per task.
When behavior changes, update the guide and its examples in the same
change. Add new guides to the [index](README.md), use relative links
and include a way to verify the result.

Run `cargo test --locked --test cli docs::` to check guide navigation,
local links, headings and fenced JSON examples.

## Package a release

`make dist` produces a local candidate only. On a trusted Mac, configure
`CODER_RELEASE_DIR` and run `make macos-preflight`. Follow the [release
gates](release.md) before using `make sign`, `make notarize` or the combined
`make sign-and-notarize` command. `make release` also packages and verifies
the local native macOS archive. It does not publish to GitHub.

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
under `target/dist/` for each binary release target: macOS on Apple Silicon,
Linux ARM64 and Linux x86-64. The dependency audit also covers Intel Mac source
builds, but no Intel Mac package or report is required for publication.
The reports cover the locked default build's normal dependencies. Each report
must account for every package in `cargo tree`.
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
package, all three release reports and a Linux release archive on pull requests
targeting `master` and on pushes to `master`.

## Data sources and licenses

[Microsoft Freehand](https://github.com/microsoft/FreeHand) supplies the
agent design, CLI behavior and service presets. Coder builds and runs
independently. The [comparison suites](parity-tests.md) use temporary
copies of the reference checkout. The [issue log](../freehand-bugs.md)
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
and leaves the bundled tables intact. See [how Coder selects a value](models.md#find-the-context-window-and-price-profile)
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
a higher input price tier. See [compaction settings](context.md#configure-automatic-compaction)
and the [pi-mono MIT license](../LICENSE-pi-mono).

---

[Compare Coder with Freehand](parity-tests.md) · [Install Coder and send your first message](getting-started.md)
