# 01.1 — checkout delta (supplement-v1)

**Source review only.** This supplements `coverage-v1`; it does not supersede the matrix or add theorem, level, test or receipt associations. In matrix terminology use `source-note` for reviewed boundaries, `excluded` for non-product material, and `-` for absent links. A user-selected runtime path is not necessarily a Cargo feature. Owners identify the state or boundary under review, not the writer of every downstream effect.

## Reproduce without a build

From the repository root with Python 3.11+ and existing indexes:

```sh
d=verification/coverage
python3 -B "$d/check_supplement.py" --probe
python3 -B "$d/check_supplement.py" --expand
```

Default: read Git's cached and nonignored local names; run the **inventory generator only** (`python3 -B verification/coverage/matrix.py`, stdout in memory). No Cargo, Lean, producer or file generation. `--matrix FILE` instead takes a previously generated matrix, `--matrix -` reads stdin. Prefer the implementation run's own `--matrix "$dir/coverage.tsv"` after integration. The integrated snapshot has 5,614 rows, including 1,945 local syntax rows.

**Accounting:** 870 names = 454 distinct base paths (216 modules, 148 external sources, 70 scripts, 13 graphs and seven manifest entries) + **416** names not directly identified. Count a module with a bin and function rows only once. The 46 supplement groups comprise 23 path sets and 23 additional site reviews, not 46 new files. `--expand` gives every exact `(id, path)` pair. `paths` consists of semicolon-separated case-sensitive `fnmatchcase` selectors over the **difference only** (`*` can cross `/`). Every selector must match and every delta path must have exactly one assignment. A dash indicates no new path; `sites` points to inclusive line intervals in existing source or supporting material. These intervals can overlap between concerns, but a production guard requires one owner.

| Delta scope | Paths | Interpretation |
|---|---:|---|
| shipped | 8 | Six JSON inputs and two agent instruction fragments compiled into the CLI |
| optional | 8 | Winc plugin resources and license, three embedded Scope images, and this checkout's potential trusted project instructions |
| build | 10 | Toolchain, lock, native project hook configuration, policy and notices |
| verification | 222 | Lake inputs, 204 model files, and 15 review registries/baselines |
| test | 31 | Guides and feature map, generated journey baselines and Harbor task inputs |
| experiment | 47 | Scripts' inputs, lab records, prompts and task locks, not production behavior |
| excluded | 90 | Remaining artwork, docs, research, reports and ignore rules |

## What the existing inventory obscures

* **Operations.** No additional standalone executable script was missing under the current checkout policy. The 70 script rows include 38 operational, 31 test and one experimental script. The missing boundaries are *inside* files or activated by data: Winc's process declaration and save trigger, Python import and bridge snippets, macOS AppleScript, Harbor remote shell commands, workflow Python/shell blocks and generated Lean source. `coder_harbor.py` is an optional real adapter; `tests/harbor`, parity scripts, embedded Neovim Lua and reference Python are not shipped adapters. `benchmarks/sigil/build-master.sh` is experimental despite launching a real build. Its pinned revision starts `24456e37`; `baseline.toml` records `0157bac4` for another comparison.
* **Selection.** The six features and two target dependencies already exist. The new checks cover their manifest values, 32 dependency declaration lines with explicit feature/default or optional switches, and all 33 workspace guard locations, not 86 test sites. `cfg!(...)` selects behavior, not necessarily code removal. `linux_clipboard` has a mixed production/test condition. The minimal TLS invocation is not a Vertex-off behavior proof. None of the GPU goals prove working acceleration. Ordinary build selects the CLI; checkout `make install` also requests helpers; the release archive packages `coder` with notices. Cargo's `.cargo/config.toml` hook can inject **compiled** private Whisper C++ and Metal Objective-C copies. Ignoring target output must not imply those transformations cannot affect runtime.
* **Experiments.** `context_bench.rs` is pulled into the CLI under `cfg(test)`. A historical lab result is also included by a Pareto test; archive paths alone cannot classify reachability. Conversely, the loopback host and restricted commands are real CLI code, and `coder.sgl`, `bounded-loop.sgl` and `brief.sgl` already have base graph rows. No new proof link follows from these facts.

## Guardrails and remaining work

The checker pins all fields and cited source ranges, path memberships, guard-to-group mapping, feature requests, source kinds and 28 literal inclusion sites across Rust modules (including tests). For model files, registries, guide assets, historical reports and excluded artwork/docs it pins **names**, not payloads (`NAMES` in the checker); other delta files include byte digests. This avoids a pin cycle through `verification/coverage/pins.tsv`. The 16 in-memory probes challenge missing/duplicate records, redirected scope, entry, effect and owner, empty selectors, overlap, orphan ranges, missing guard/feature/include information and new paths. `--summary` prints candidate digests only, never refreshes expectations. Review any changed groups by source and membership first. The checker is a base script and the TSV/Markdown are review inputs. Re-review changed membership, call-site lines and base pins. Keep the isolated model gate independent of this checkout scan.

The function review covers 875 production `(symbol,guard)` keys (870 distinct symbols). The remaining 1,070 keys still use module-level attribution. [The matrix](matrix.py) rejects a return to module-level attribution for any production function under `src/{agent,compaction,console,control,goal,history,program,session,usage}` (Rust file or subtree), `crates/{coder-scope,scope-window}` and `voice/`: 782 keys in this snapshot. Guard alternatives remain distinct rows even where a source note describes all alternatives. [Negative controls](probe.py) remove individual desktop, context, inference, checkpoint, history, usage and compaction records and confuse queuing with socket output. For example, the native call in `voice/src/isolation/graph.rs::Network::run` occurs inside `ensure!`; a search of parsed call names alone misses it. `Link::send` in `src/coderscope/terminal/link.rs` can enqueue output; the free `send` writes the socket. Neither proves a remote application received the packet.

**01.1 remains open.** Of 1,945 distinct production `(symbol,guard)` keys in the fresh snapshot, 59 have 86 replay links and **1,886** remain unlinked. The local footprint visitor records syntax, not actual callees, aliasing, mutation order, generated functions or transitive effects. Review these per declaration and named profile, starting with foreground admission, physical submission, recovery and delivery. Resolve actual target/feature combinations and transitive dependencies separately. Repository names and lexical scans cannot enumerate runtime-selected servers, interpreters, provider behavior, user scripts, ignored downloads or compiler expansions. This is not an exhaustive dynamic adapter audit, a full matrix-pin check, execution evidence, or a reason to mark 01.1 complete.
