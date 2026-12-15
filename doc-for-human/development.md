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
as separate jobs on pushes and pull requests.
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
no provider accounts. The reference checkout under `external/` is read-only
and is unnecessary for building or running the port.

## Maintain the guides

Keep the [project README](../README.md) focused on installation and the
first successful run. Put detailed instructions in one guide per task.
When behavior changes, update the guide and its examples in the same
change. Add new guides to the [index](README.md), use relative links
and include a way to verify the result.

Run `cargo test --locked --test cli docs::` to check guide navigation,
local links, headings and fenced JSON examples.

## Package a release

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
for each supported macOS and Linux target (ARM64 and x86-64)
under `target/dist/`. The reports cover the locked default build's normal
dependencies. Each report must account for every package in `cargo tree`.
Review changed licenses, bundled data and attribution files when updating
dependencies. A passing automated check cannot establish redistribution rights.

Run `make dist` on each release host. It checks policy, generates notices for
that target and packages a native release build. It does not publish anything.
Distribute the complete `coder-VERSION-TARGET.tar.gz` and its `.sha256` file.
From their directory, verify the checksum before extracting the archive:

```sh
shasum -a 256 -c ./*.tar.gz.sha256
```

The [license workflow](../.github/workflows/licenses.yml) checks the source
package, all four reports and a Linux release archive on pushes and pull requests.

## Data sources and licenses

Ported behavior, service presets and the bundled data in `src/efforts.json`
and `src/capabilities.json` come from Microsoft Freehand. The two files
contain the effort and model tables from its offline models.dev snapshot
(upstream source SHA-256 `54c11b505e87be6cc09a8a40dd19a85f3767652624e5c27e7299f79942755a36`).
See [the models.dev MIT license](../LICENSE-models.dev).
See [the upstream MIT license](../LICENSE-Freehand) and [the pi-mono license](../LICENSE-pi-mono) for compaction.

---

[Compare Coder with Freehand](parity-tests.md) · [Install Coder and send your first message](getting-started.md)
