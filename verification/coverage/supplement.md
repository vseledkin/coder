# 01.1 — checkout delta (supplement-v1)

**Source review only.** This supplements `coverage-v1`; it does not supersede the matrix or add theorem, level, test or receipt associations. In matrix terminology use `source-note` for reviewed boundaries, `excluded` for non-product material, and `-` for absent links. A user-selected runtime path is not necessarily a Cargo feature. Owners identify the state or boundary under review, not the writer of every downstream effect.

## Reproduce without a build

From the repository root with Python 3.11+ and existing indexes:

```sh
d=verification/coverage
python3 -B "$d/check_supplement.py" --probe
python3 -B "$d/check_supplement.py" --expand
```

Default: read Git's cached and nonignored local names; run the **inventory generator only** (`python3 -B verification/coverage/matrix.py`, stdout in memory). No Cargo, Lean, producer or file generation. `--matrix FILE` instead takes a previously generated matrix, `--matrix -` reads stdin. Prefer the implementation run's own `--matrix "$dir/coverage.tsv"` after integration. The integrated snapshot has 7,030 rows, including 1,945 local syntax rows.

**Accounting:** 886 names = 456 distinct base paths (218 modules, 148 external sources, 70 scripts, 13 graphs and seven manifest entries) + **430** names not directly identified. Count a module with a bin and function rows only once. The 46 supplement groups comprise 23 path sets and 23 additional site reviews, not 46 new files. `--expand` gives every exact `(id, path)` pair. `paths` consists of semicolon-separated case-sensitive `fnmatchcase` selectors over the **difference only** (`*` can cross `/`). Every selector must match and every delta path must have exactly one assignment. A dash indicates no new path; `sites` points to inclusive line intervals in existing source or supporting material. These intervals can overlap between concerns, but a production guard requires one owner.

| Delta scope | Paths | Interpretation |
|---|---:|---|
| shipped | 8 | Six JSON inputs and two agent instruction fragments compiled into the CLI |
| optional | 8 | Winc plugin resources and license, three embedded Scope images, and this checkout's potential trusted project instructions |
| build | 10 | Toolchain, lock, native project hook configuration, policy and notices |
| verification | 233 | Lake inputs, 215 model files, and 15 review registries/baselines |
| test | 31 | Guides and feature map, generated journey baselines and Harbor task inputs |
| experiment | 47 | Scripts' inputs, lab records, prompts and task locks, not production behavior |
| excluded | 90 | Remaining artwork, docs, research, reports and ignore rules |

## What the existing inventory obscures

* **Operations.** No additional standalone executable script was missing under the current checkout policy. The 70 script rows include 38 operational, 31 test and one experimental script. The missing boundaries are *inside* files or activated by data: Winc's process declaration and save trigger, Python import and bridge snippets, macOS AppleScript, Harbor remote shell commands, workflow Python/shell blocks and generated Lean source. `coder_harbor.py` is an optional real adapter; `tests/harbor`, parity scripts, embedded Neovim Lua and reference Python are not shipped adapters. `benchmarks/sigil/build-master.sh` is experimental despite launching a real build. Its pinned revision starts `24456e37`; `baseline.toml` records `0157bac4` for another comparison.
* **Selection.** The six features and two target dependencies already exist. The new checks cover their manifest values, 32 dependency declaration lines with explicit feature/default or optional switches, and all 33 workspace guard locations, not 99 test sites. `cfg!(...)` selects behavior, not necessarily code removal. `linux_clipboard` has a mixed production/test condition. The minimal TLS invocation is not a Vertex-off behavior proof. None of the GPU goals prove working acceleration. Ordinary build selects the CLI; checkout `make install` also requests helpers; the release archive packages `coder` with notices. Cargo's `.cargo/config.toml` hook can inject **compiled** private Whisper C++ and Metal Objective-C copies. Ignoring target output must not imply those transformations cannot affect runtime.
* **Experiments.** `context_bench.rs` is pulled into the CLI under `cfg(test)`. A historical lab result is also included by a Pareto test; archive paths alone cannot classify reachability. Conversely, the loopback host and restricted commands are real CLI code, and `coder.sgl`, `bounded-loop.sgl` and `brief.sgl` already have base graph rows. No new proof link follows from these facts.

## Guardrails and remaining work

The checker pins all fields and cited source ranges, path memberships, guard-to-group mapping, feature requests, source kinds and 29 literal inclusion sites across Rust modules (including tests). For model files, registries, guide assets, historical reports and excluded artwork/docs it pins **names**, not payloads (`NAMES` in the checker); other delta files include byte digests. This avoids a pin cycle through `verification/coverage/pins.tsv`. The 16 in-memory probes challenge missing/duplicate records, redirected scope, entry, effect and owner, empty selectors, overlap, orphan ranges, missing guard/feature/include information and new paths. `--summary` prints candidate digests only, never refreshes expectations. Review any changed groups by source and membership first. The checker is a base script and the TSV/Markdown are review inputs. Re-review changed membership, call-site lines and base pins. Keep the isolated model gate independent of this checkout scan.

The function review covers all **1,945** production `(symbol,guard)` keys (1,939 distinct symbols). Four symbols have multiple guards. The rows remain separate even when the same owner note describes the alternatives. The [matrix](matrix.py) requires an individual state owner, entry and effect or a reviewed replay binding for each key; module-only attribution is not accepted. All 33 production guard sites point to one source-reviewed selection group. Each of the 38 operational scripts has a named owner and action. [Negative controls](probe.py) remove records, substitute module context, redirect an effect, alter guard ownership and delete one function across all five mutually checked inputs.

Read the effects as boundaries, not implications:

* `Network::run` in `voice/src/isolation/graph.rs` invokes inference inside `ensure!`; a search of parsed call names alone misses it.
* `Link::send` in `src/coderscope/terminal/link.rs` can enqueue output; the free `send` writes the socket. Neither proves remote receipt. `Output::draw` encodes cells; `flush` writes the frame.
* `Screen::apply_updates` in `src/terminal.rs` takes queued input and displays it before a best-effort channel send. If the receiver has gone away, a displayed line is not proof of delivery. The live-editor handoff proof does not cover this shutdown case.
* `Trace::record` in `src/trace/shared.rs` invokes the send callback even when recording fails. A missing trace is not proof of no dispatch. Observe the provider boundary independently.

**Evidence gap.** The 103 replay links cover 59 production keys; **1,886** have no link. The syntax visitor does not determine callees, aliasing, mutation order, generated functions or transitive effects. Review these per declaration and profile, starting with admission, physical submission, recovery and delivery. The inventory covers the local adapter entry points and explicitly classified checkout material, not arbitrary runtime servers, interpreters, provider implementations, user scripts, ignored downloads or compiler expansions. A source note cannot discharge profile support, execution, safety or implementation refinement.

## Independent inventory challenge

At `b8a75ee`, a separate review compared the checkout partition, Cargo targets, scripts, lexical Rust declarations and balanced configuration sites to the indexed records. It found 2,393 textual function candidates: 2,392 declarations plus one `fn main() {}` string inside a rendering test. The 216 module paths comprise 197 production and 19 test-only paths. All 55 inline module names and 119 configuration sites reconciled (33 production, 86 excluded). This cross-check is not a second compiler or a macro expansion pass.

The review changed 13 adapter records and seven operation descriptions. Three counterexamples now have [permanent controls](probe.py):

* [Ordinary shell dispatch](../../src/shell.rs) applies `hooks::environment` to the tool command, not the [lifecycle hook](../../src/hooks.rs). A variable set only by the tool policy need not reach the pre-hook. An empty inheritance policy for the tool does not clear the hook environment.
* The [voice launcher](../../src/terminal/voice.rs) can create or append `CODER_VOICE_LOG` before launching the helper. Failed launch does not imply no file effect.
* The [voice model script](../../scripts/publish-voice-model.sh) can download and stage data even when printing a plan. Only `--publish` as the first argument requests publication.

All 44 inventory controls, including these reversals, failed for the expected reasons and the original passed. Review is required on drift; a pinned source note is not a proof that the described effect occurs.
