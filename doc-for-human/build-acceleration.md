# Rust builds use Mr Boxington

[All guides](README.md) · [Build and verify](development.md) · [Agent skill](../doc-for-agent/skills/rust-build-acceleration/SKILL.md)

**MBX is the default for Coder development.** Run `make build`, `make test`,
`make benchmark` or `make check` with no flag. The [adapter](../scripts/mbx-cargo)
calls MBX explicitly, even in a noninteractive shell without a Cargo shim.
MBX wraps the active Cargo and rustc, shares matching compiler work across
trusted projects and schedules simultaneous compilations together. It does
not cache tests, Lean proofs or provider responses. Keep rustup and existing
Rust pins installed.

## Set up a development machine

Coder [pins Rust 1.100.1](../rust-toolchain.toml). For a new machine run
`rustup toolchain install 1.100.1 --profile minimal --component clippy,rustfmt`
and check `rustc -V` and `cargo -V` here. `rustup default 1.100.1` selects it
for unpinned projects without replacing other repositories’ toolchain files.

If `mbx --version` works, skip installation. Otherwise follow the
[official instructions](https://mr-boxington.jdx.dev/installation). Verify a
prebuilt archive for your host against its published `SHA256SUMS`, or bootstrap
the tested version with `cargo install mbx --locked --version 2.5.1` on Rust
1.100.1. Do not change a project's toolchain pin to install a tool.

```sh
make mbx-doctor
make build
make benchmark
make mbx-stats
```

| Goal | Command | Output or effect |
| --- | --- | --- |
| Develop | `make build` | `target/mbx/dev/debug/coder` unless you set `CARGO_TARGET_DIR` |
| Run tests | `make test` | Same development target |
| Rehearse offline | `make benchmark` | Rust checks and registry calibration, no live model |
| Check Rust against Lean | `make prove` | `target/mbx/verification/` for compiled code; evidence stays in `target/verification/` |
| Format, lint and verify | `make check` | Includes `make prove` |
| Check just the model | `make lean-verify-model` | No Rust or MBX required |
| Compare build times | `make mbx-benchmark` | Separate controlled experiment |

For standalone commands like `./scripts/mbx-cargo build --locked --release`,
Cargo's normal output paths apply unless a target directory is configured.
Do not use `make CARGO=mbx`: Make exports `CARGO`, which can cause recursion.
The adapter unsets that variable. Resolve compiler-wrapper conflicts before
building; do not stack MBX and sccache. Missing MBX is an error, not a reason
to silently change build mode.

## Use MBX across Rust projects

Use `mbx build`, `mbx test`, `mbx check`, `mbx clippy` and `mbx run` with the
project's usual arguments. For scripts that invoke `cargo`, the official shim
routes commands through MBX. On a new machine review existing settings before
making these **user-wide** changes. They protect real target directories and
prevent automatic garbage collection or hard-linked restores:

```sh
mbx settings set target.views false
mbx settings set gc.auto false
mbx settings set restore_hardlink false
mbx setup
mbx setup --status
mbx doctor
```

Choose standalone shim setup if using rustup. Follow the printed instructions
to put the shim directory first on `PATH`. Check `command -v cargo` in both
the agent shell and your terminal. If using symlinks, the shim expects its
companion `mbx-target` in the **same directory**. Leave rustup's own `cargo`
untouched. Restart the editor to reload rust-analyzer background checks.
`mbx setup` handles editor settings unless they are already customized. An
editor can warn about `check/overrideCommand` even when the override applies.
A tool calling an absolute Cargo path or resetting `PATH` can bypass the shim;
check real hits rather than relying on `cargo --version`.

The global shim is not a security boundary. Run untrusted builds in separate
isolated environments without access to the trusted cache. Installation,
packaging and signed releases stay separate from the development cache.
`make mbx-benchmark` alone compares against a deliberately uncached control.

## What we measured

One [recorded trial](../benchmarks/experiments/20261221T213908963Z-e5b0cc71-9d30-46d0-9ed1-32d8c627efd8/results.json)
on Apple Silicon, Rust 1.100.1, MBX 2.5.1. Each build compiled `coder` and
`trajectory` in the dev profile with `--frozen` into its own empty target.

| Workload | Plain Cargo | Cold MBX | Warm MBX | Warm hits |
| --- | ---: | ---: | ---: | ---: |
| One build | 16.29 s | 19.91 s | 5.86 s | 350 |
| Two simultaneous builds, time until both finished | 23.29 s | Not measured | 7.47 s | 350 per worker |

The empty cache **cost extra time**. With the cache populated, the pair finished
about 3.1 times as fast in this trial. These are concurrent compiler processes,
not two AI agents. The warm phases can also reuse checkout-local incremental
state. No timing here predicts inference speed, cost, or the time to execute
the test suite. Repeat on an idle machine before drawing broader conclusions.

## Reproduce the comparison

Run `make mbx-benchmark` from the project root with the tested stable tools,
downloaded locked dependencies and several GiB of local scratch
space. The [Rust harness](../benchmarks/build_reuse.rs) is compiled outside the
timer. It launches seven builds in five phases: plain, cold, warm, plain pair,
warm pair. It uses one disposable MBX store, independent target and intermediate
paths, and `--frozen` for the timed commands. It never cleans the existing cache.

The command prints the new `benchmarks/experiments/<UTC>-<UUID>/` location.
Read `wall_ms` for elapsed time, **not** the sum of worker durations or MBX's
estimated compiler seconds. Check `complete`, every `valid` field and the
[cleanup event](../benchmarks/experiments/20261221T213908963Z-e5b0cc71-9d30-46d0-9ed1-32d8c627efd8/journal.jsonl).
A warm build must succeed, produce both executables and report actual hits,
zero transferred bytes and zero reported divergences. Zero divergences alone
does not prove binary identity. A missing report is not a cache hit. Keep
partial journals after failures or interruptions; they are not completed trials.

Run full conformance suites **one after another**. Independent build directories do not isolate CPU or memory pressure.
During validation an ordinary CLI test timed out waiting five seconds for a
local MCP request while the gates overlapped. The unchanged test passed alone
and on the serial rerun. Do not lengthen a timeout or skip a test to claim a
performance gain.

## Storage and trust

- The adapter disables managed target moves, automatic collection, remote
  caching and remote build servers for its invocations. It also disables
  hard-link restoration and optional test scheduling. The adapter itself makes no persistent changes. The compiler scheduler remains available across builds.
- The persistent local store is shared across trusted projects, **not** across
  untrusted workers. Only matching inputs can be restored. Toolchain, profile,
  feature and flag changes may reduce hits. Keep Colima workers and isolated
  grading separate; never mount your trusted cache in a candidate container.
- `make mbx-stats` inspects local storage. `./scripts/mbx-cargo gc --dry-run`
  previews collection. Other MBX invocations may prune ordinary target
  directories too. Inspect before reclaiming space. Never delete `target/`
  wholesale: it can contain verification evidence. Keep diagnostics private.
- If results disagree, stop, preserve both sets of evidence and rerun the
  normal [verification gates](development.md#verify-the-lean-model-and-rust-implementation).
  Use `./scripts/mbx-cargo explain --last` to investigate misses. Do not
  change a test, proof or Rust pin just to obtain a hit.

For another Rust project, follow the [portable skill](../doc-for-agent/skills/rust-build-acceleration/SKILL.md).
Coder's Make targets are repository-specific. To undo standalone activation,
use `mbx setup --uninstall` in the original scope and remove only the PATH
entry or shim links you added. Restore prior user settings, not other build
outputs. Coder development still requires the MBX executable.
