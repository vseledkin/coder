# 01.3 — non-core producer bindings (external-v1)

**Checked producer map, not an execution report.** Fifteen observations cover six resources without core pairings. Ten `joint` rows cover narrow interactions on `offline`, `fixture`, `candidate`, `trial`, `harbor` and `installed`. Four `policy` rows for `trial` and one `plan` row for `installed` are **not** joint witnesses.

## Static review

From the checkout root, with Python 3.11+:

```sh
d=verification/coverage
python3 -B "$d/external.py" --probe
```

The default index is `target/verification/proof-index.tsv`. `--indexes DIR` selects the directory containing the matching index, `--table FILE` substitutes a candidate table. No producer is executed or imported. `--summary` **only** prints candidate hashes after structural checks, not a successful pin comparison. Compare diffs and re-read the command, scenarios, claims and data projection before changing pins. `--receipts DIR` optionally checks an existing implementation run's observations list and unsigned-array shapes/counts. It does **not** check data equality, freshness, execution history or provenance. The implementation gate supplies its own fresh directory; the standalone static command does not.

`external.tsv`: literal tabs, one record per unique receipt stem. `producer` is the evidence-plan owner, example test ID or named Python script, never a substitute Rust core test. `capture` distinguishes stdout, explicit companion flag and receipt directory. `sources` uses repository paths with optional inclusive line intervals; `prediction` is an indexed **definition**, `lean` lists separate indexed **theorems** under `Coder.`. `cases` counts top-level receipt elements, not independent launches or proofs. Scope is `edge` under the given hypotheses, not every property in a source file. The checker binds the entire row together with exact indexed source, level, domain, role and other index fields. Separate pins bind actual producer and prediction source files, fixture inputs, capture and comparison scripts. Whole-file pins are deliberately conservative: unrelated edits in a pinned file also require review. This does not freeze all compiler inputs, callee bodies or dependencies.

## Exact dispatch and ownership

Read `verification/check.sh:48-52,100-130,143-177,215,424-437` and `verification/evidence.py:23-56,62-109`. `$dir` is the run directory, `$stage=$dir/producers`, `$debug=$CARGO_TARGET_DIR/debug`, `$mbx_cargo=./scripts/mbx-cargo`. Commands below describe the existing implementation phase; **the validator does not run them**.

* `sigilReplay` owns the stdout of `$debug/examples/sigil_replay $debug/coder $stage/sigilReplay/sigilGraph.json $stage/sigilReplay/sigilFrames.json`. The two companion files are distinct observations, **not** the scripted replay. `CheckSigil.lean` independently checks the five granted retry cases, not the parser or grant enforcement. `sigilReplay.json` contains 9 executions (including SG301) then 6 rejected graphs. The ordinal rejection vectors in `SigilReplay.witnesses` are fixed expectations; only the overlap/gap entries compute guard witnesses.
* `sigilFull` is **one** process: `$debug/examples/sigil_full --coder $debug/coder --program benchmarks/sigil/coder.sgl [--parallel-comparisons] $outputs`. Brackets mean present unless `CODER_EVIDENCE_SERIAL=1`. `$outputs` concatenates `--KEY-observations $stage/sigilFull/VALUE.json` for **every** ordered key/value of `plan`'s literal `sigil` mapping, not just the selected four. Ordered expansion:

```text
--loopback-observations $stage/sigilFull/sigilLoopback.json
--recovery-observations $stage/sigilFull/sigilRecovery.json
--tool-observations $stage/sigilFull/sigilTools.json
--repair-observations $stage/sigilFull/sigilRepair.json
--projection-observations $stage/sigilFull/sigilProjection.json
--steering-observations $stage/sigilFull/sigilSteered.json
--manual-observations $stage/sigilFull/sigilManual.json
--checkpoint-observations $stage/sigilFull/sigilCheckpoint.json
--queue-observations $stage/sigilFull/sigilQueue.json
--disconnect-observations $stage/sigilFull/sigilDisconnect.json
--storage-observations $stage/sigilFull/sigilStorage.json
--billing-observations $stage/sigilFull/sigilBilling.json
--replacement-observations $stage/sigilFull/sigilReplacement.json
--progress-observations $stage/sigilFull/sigilProgress.json
--joint-observations $stage/sigilFull/sigilJoint.json
--overhead-observations $stage/sigilFull/sigilOverhead.json
--lease-observations $stage/sigilFull/sigilLease.json
```

  `sigilLoopback` and `sigilLease` use dedicated writes in `benchmarks/sigil_full.rs:813-867`. `sigilManual` and `sigilTools` are zipped comparison results (`:706-739,791`). `--tool-observations` uses `repair=false`, not the repair suite. The denied command is graph-only. The manual receipt serializes native Full rows after comparing bodies, receipts and archives with default and graph. Capped and admitted retries are not two automatic retries. Contention checks compare bytes and extra requests, but resumed wire length alone cannot establish resumed content. Neither CLI boundary assertions nor distinct test-owned `sigilManualSession` are evidence for a different receipt. The pool verifies the exact output set before publishing with exclusive links; its stdout for `sigilFull` is not the four companions.
* The **trajectory example test binary** is invoked once from the root with the command in the five `trajectory:` rows (search `check.sh` for `--example trajectory`). `benchmarks/trajectory.rs:23-45` binds modules. `registry::tests::admission_receipt` and `login::tests::routes` enumerate the same predicates called at `benchmarks/tasks/registry.rs:186` and `benchmarks/trajectory/login.rs:103`. `coordinator::decisions` tests synthetic grading decisions. `evidence::tests::receipt` constructs records directly and supplies the failing-grade bit by position, not a real trial. Do not use `task-registry` stdout (`trajectory tasks validate`), core CLI tests or successful runs of other example tests as their producer.
* `coordinator::matched_drill` is a separate, normally ignored test. `--include-ignored` is mandatory. Its [local rehearsal](../system.md#local-benchmark-trial-custody) runs two batches of four ACP attempts against a synthetic loopback. `trialCustody` contains eight 28-field attempts in policy order and one 15-field cross-batch control row, not nine trials. `Trial.removed` proves a requirement on cleanup retries, not a measurement of arbitrary faults.
* `python:release_evidence` runs from root, stdout to `$dir/releaseGate.json`. `verification/release_evidence.py` builds artificial packages for three targets and signs the baseline manifest in a temporary directory. Hosted API/platform behavior is mocked. `ok` and `team-reviewed` are positive rows. `notes` and `replace` reach approval with a changed manifest, `absent` lacks the approval; skipped attestation and a changed microphone purpose are challenged outside the 28-element vector. Missing, invalid and untrusted voice helpers, incorrect entitlements and an Intel Mac asset are rejected. This binds candidate facts to draft/approval checks, **not** real platform verification or publication. `python:install_probe` runs from `verification`, stdout to `$dir/installPlan.json`; it counts `make -n` package paths. Full and combined goals predict `[1,1,1]`. There is no rejected installation case here.

* `python:harbor_local:offline` and `python:harbor_local:loopback` use isolated Python, separate output directories and an empty environment except for a minimal PATH. Their [adapter observations](../system.md#local-adapter-and-installed-cli) link one-use entry to a local child or denial. Host classes are doubles, not an installed Harbor environment.
* `python:installed_local` captures stdout from the [native temporary installation](../system.md#local-adapter-and-installed-cli). The recorder refuses each rebuild; this is distinct from predicting Make recipes or installing a release candidate.

## Integration and exclusions

Keep `resources.tsv` Rust `tests` and `receipts` positional. `joint.tsv` accepts registered core owners and the two separately pinned Sigil library pairs (`mixedRuntime`, `privateHandles`). Join this table by resource and distinct receipt, not by combining unordered theorem and test lists. Keep `boundaries.py`'s core registry untouched. The implementation gate runs the validator with `--indexes "$dir" --probe`; shape validation must come **after** all observations have been registered. Only the implementation replay creates `<stem>Agrees : Coder.<stem> = …` and audits it; that generated equality is not a pre-existing proof-index theorem. Existing `reject_changed_observation` controls perturb captured values; the scratch mutations instead challenge source and binding integrity.

* `snapshot`: see the [independent core rewind witness](../system.md#rewind-after-a-paid-edit), not a trajectory receipt.
* `evidence`: `evidencePool` checks slots and file counts for the separate example pool, not the `src/receipts.rs` registered-test owner, exclusivity and fidelity boundary. Its own counts cannot authenticate the underlying executions.
* `desktop`: viewer state, IPC and resume observations do not link trusted installed path selection to process launch. Do not substitute standalone Scope rendering tests.

Remaining gaps also include arbitrary offline input/isolation, loopback directory and endpoint races, live admission versus actual service use, container isolation, real signer trust and installation of a reviewed artifact.
