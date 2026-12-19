# Coder release plan — 0.1.1

**Decision: NO-GO as of 2026-12-19.** The full Rust conformance run failed.
There is no approved release commit. Start with [the CLI failures](#1-reproduce-and-resolve-the-cli-failures).
Do not tag, sign, upload or publish while a required check is failing.

This plan tracks work, not authorization. The [maintainer guide](doc-for-human/release.md)
and [security policy](SECURITY.md) govern the release. Use a private copy of this
checklist for each candidate. Do not edit the frozen source to record progress.
Record each decision with its date, owner, exact revision and evidence reference.
Keep private logs, session data, credentials, personal identifiers and signing
configuration out of the repository, CI output and release assets.

## Starting point

Snapshot **before this plan update**, not evidence for a future candidate:

| Area | Observed result | What remains |
| --- | --- | --- |
| Source | Local `master` at `a8740b9`, 11 commits ahead of the local `origin/master` reference; 20 modified files | Refresh remote state, review the entire difference and select an approved revision. |
| Version | `Cargo.toml` says `0.1.1`; no tag pointed at local HEAD | Confirm the version is appropriate and the intended tag is unused. |
| Savings removal | Six focused tests passed; focused Rust observations matched Lean | Repeat on the final candidate and verify migration and display behavior. |
| Local quality | Formatting, Clippy and the Lean model audit passed (450 declarations) | Rerun on the clean release SHA. |
| Full verification | Unit tests: 132 passed, 4 ignored. CLI: 362 passed, 66 failed, 7 ignored | Fix or resolve failures and complete the remaining conformance and mutation checks. |
| Distribution | No verified four-platform release set for this source | Verify licenses, provenance, signing, installation and draft approval. |

**Order:** resolve failures → review and merge → verify the exact protected
`master` tip → authorize the tag → build and test four native packages →
review a draft → obtain signed approval → publish and verify. The maintainer
can check access, tools and test hosts in parallel with debugging, without
using signing identities or submitting anything.

## 1. Reproduce and resolve the CLI failures

**Owner:** CLI/terminal engineer. **Exit:** all required CLI cases pass under
normal suite settings, with a documented cause and regression evidence for
each failure group.

All 66 failing cases also failed when rerun on the unmodified `a8740b9` revision.
That comparison rules out treating these as new failures unique to the savings
change, but does not establish a root cause or waive the release gate. Of the
66 failures, 61 surfaced in `Terminal::wait_for`; 58 waited for `Ask anything`.

- [ ] Reproduce on clean, separate checkouts of the baseline and proposed fix.
  Use locked dependencies, separate fresh build directories, synthetic fixtures
  and no signing credentials. Record the OS, architecture, Rust version, terminal
  dimensions, concurrency and failing **test names**. Retain raw output privately.
- [ ] Start with the three cases below. Check that all three are discovered and
  executed; a zero-test run is not a pass. Compare serial and normal parallel runs.

```sh
cargo test --locked --all-features --test cli -- --exact --test-threads=1 \
  catalog::implicit_current_profile_stays_offline_until_its_endpoint_changes \
  terminal::idle_prompt_reloads_expand_placeholders_without_rewriting_the_file \
  terminal::tools_changes_bash_for_the_selected_chat
```

- [ ] For startup failures, compare the expected first frame with the rendered
  terminal buffer, emitted PTY bytes and reconstructed `vt100` screen. Check
  composer visibility, cursor placement, row clipping and redraw order at the
  failing sizes. Compare with the passing 140-column compaction fixture.
- [ ] Separate missing prompts from missing provider requests, permission-state
  mismatches, replay text and draft restoration failures. Determine whether each
  occurs in rendering, the test harness, fixture setup or the host environment.
  Do not assume that one fix resolves all 66 cases.
- [ ] Add a minimal regression case for each confirmed defect. If intended behavior
  changes, update the affected Lean model, proofs and independent Rust observations.
  Register new tests in [the test inventory](verification/rust-tests.txt).
- [ ] Repeat the previously failing cases, then run the full CLI suite without
  filters: `cargo test --locked --all-features --test cli`. Investigate flaky or
  environment-specific results on a clean host. Do not remove assertions, skip
  tests, increase timeouts without evidence or accept a serial-only workaround.

## 2. Verify the proposed product changes

**Owner:** usage and terminal reviewers. **Exit:** the following checks pass on
synthetic sessions, and [Lean verification](verification/README.md) agrees with
independently captured Rust observations.

- [ ] Check wide and narrow footers with Bash on and off. Preserve the model,
  effort, shortcut hints, permission indicator, cache-read ratio and cost according
  to available width. No savings, extra-cost estimate or empty placeholder appears.
- [ ] Exercise `/usage`, `/compact`, restart, model switching and session export.
  Verify the fixture's `16.4% · $0.65` after compaction and `15.2% · $0.73` after
  continuing. The `$0.170` compaction cost is included once, not added again.
- [ ] Load an intact version 1 ledger, save as version 2, reopen it and compare
  charges and cache evidence. Confirm old forecast strings do not reappear in
  rendered history. Check corrupt metadata, missing reads and unknown charges.
- [ ] Exercise failed and retried summaries, quoted costs, spending limits and
  plan-price labels. Confirm an unknown expense does not become a free request.
- [ ] Review the full release delta, not only the latest change. Include the
  savings removal and any user-visible compatibility changes in the release notes.

```sh
cargo test --locked --all-features --bin coder --test cli -- \
  economics changed_transcript_without_rollback compaction_cost_and_cache_ratio
make lean-verify-model
make lean-verify-implementation-conform-to-model
```

Confirm the six existing focused tests ran, along with any new cases. Require
`Conformance passed.` from the complete gate, including observation replay and
rejection of deliberately altered results. Account for ignored or conditional
cases (including optional reference checkouts); document coverage gaps.

## 3. Review, merge and freeze the source

**Owners:** code reviewer and maintainer. **Exit:** one full, approved commit SHA
with clean local checks and successful protected-branch push workflows.

- [ ] Refresh the remote references. Review `git log --oneline origin/master..HEAD`,
  `git diff --stat origin/master...HEAD`, staged and unstaged changes, and untracked
  files separately. Preserve development work. Do not push local `master` directly.
- [ ] Review version, lockfile, bundled catalogs, dependency changes, required
  notices, release notes, build scripts, workflow permissions and release tooling.
  Confirm `v0.1.1` is unused locally and remotely; if not, select a new version
  through review. Never repoint a tag.
- [ ] Use the protected PR process with explicit authorization for remote writes.
  Require resolved discussions, applicable approvals and all three required checks
  on the up-to-date branch. Run untrusted changes only on disposable hosted runners
  with read-only permissions and no release secrets.
- [ ] After merge, record the full protected `master` SHA and freeze it through
  publication. Use a fresh checkout of that SHA, no custom build flags, Cargo
  overrides or unreviewed caches. Verify Rust 1.100.1, the pinned Lean toolchain,
  Python 3.11+, OpenSSH with `-Y`, current `gh`, `actionlint` and the
  [pinned packaging tools](doc-for-human/development.md#package-a-release).

Run in order; stop on any failure. Both status checks must be empty.

```sh
git status --porcelain --untracked-files=all
git rev-parse HEAD
make lean-verify-model
make check
make licenses
actionlint
git status --porcelain --untracked-files=all
```

`make check` includes formatting, Clippy and the full implementation gate via
`make prove`. Verify all four `target/dist/licenses-TARGET.txt` reports against
the locked dependency inventory. Inspect required license files and notices.

- [ ] Record the latest successful **push** runs at that same SHA on `master`:
  [verification.yml](.github/workflows/verification.yml) must pass `Lean model without Rust`
  and `Rust conformance and mutation checks`; [licenses.yml](.github/workflows/licenses.yml)
  must pass `licenses`. A green PR alone, a skipped job or a canceled run is insufficient.

## 4. Recheck trust and authorize the tag

**Owner:** maintainer. **Exit:** local and remote signed annotated tag objects
match and point directly to the approved protected `master` SHA.

- [ ] Confirm private reporting, account recovery and MFA, trusted collaborators,
  immutable releases, read-only default tokens and full-SHA Actions pinning.
- [ ] Recheck [master protection](https://github.com/vseledkin/coder/rules/29971012),
  [tag creation](https://github.com/vseledkin/coder/rules/29971087) and
  [tag immutability](https://github.com/vseledkin/coder/rules/29971086), including
  bypass actors. Require at least one PR approval before adding collaborators.
  The solo-owner exception never replaces signed release approval.
- [ ] Verify trusted signer lists outside the checkout and fingerprints out of band.
  Confirm macOS identity disclosure is approved, private notarization access is
  available, Linux protected-tag builds are configured and all test hosts are ready.
- [ ] Obtain explicit authorization to sign and separately to push the annotated
  `vMAJOR.MINOR.PATCH` tag matching `Cargo.toml`. Verify the tag signature locally
  and on GitHub, tag object ID, peeled commit SHA and current `master` tip.
  The tag triggers candidate builds, **not publication**.

## 5. Build and verify four native packages

**Owners:** platform builders and independent verifier. **Exit:** every row below
has verified bytes, platform trust and a clean installation result.

| Target | Required source and trust | Archive + checksum | Trust | Clean install |
| --- | --- | --- | --- | --- |
| `aarch64-apple-darwin` | Native ARM Mac, Developer ID, accepted notarization | Pending | Pending | Pending |
| `x86_64-apple-darwin` | Native Intel Mac, Developer ID, accepted notarization | Pending | Pending | Pending |
| `aarch64-unknown-linux-gnu` | Protected tag, native Ubuntu ARM runner, attestation | Pending | Pending | Pending |
| `x86_64-unknown-linux-gnu` | Protected tag, native Ubuntu x86-64 runner, attestation | Pending | Pending | Pending |

- [ ] **Linux:** require both native `Package` jobs and the separate `attest` job
  in [release-build.yml](.github/workflows/release-build.yml). Use only that
  successful protected-tag run. Verify each attestation against the repository,
  workflow, tag and full SHA as described in [SECURITY.md](SECURITY.md). Never
  promote a PR build or a license-check archive. Test the advertised glibc baseline.
- [ ] **macOS:** `make dist` creates an unsigned candidate on each native host.
  Record the executable digest and verify the transferred copy on an isolated
  signing Mac. Obtain separate authorization for Developer ID signing and Apple
  submission. Follow [the signing procedure](doc-for-human/release.md) using
  Keychain only. Require strict signature verification, an **Accepted** result,
  online notarization and Gatekeeper checks. Repackage the verified signed binary
  without rebuilding and verify it against the matching target license report.
- [ ] **Every archive:** independently verify SHA-256, architecture, file modes,
  expected members, license texts, dependency report, executable identity and
  absence of private paths or data. Record the supported OS versions tested.
- [ ] **Clean machines:** verify before extraction. Test `coder --version`, startup,
  login with synthetic credentials, Bash permission boundaries, MCP, clipboard,
  `/usage`, compaction, restart and export. Check displayed costs and cache ratios.
  Do not bypass quarantine or platform trust checks.
- [ ] Retain reviewed originals outside the checkout: exactly four regular files
  named `coder-VERSION-TARGET.tar.gz` and four matching `.tar.gz.sha256` sidecars.
  No raw executables, logs, installers, symlinks or other assets.

## 6. Review the draft and authorize publication

**Owners:** maintainer and authorized reviewer. **Exit:** a fresh approval check
succeeds against the exact unchanged draft and independently reviewed originals.

- [ ] Obtain explicit permission to create or change a **draft only**. Use the
  existing verified tag, final title, notes, supported versions and publisher
  identity. Stage the eight reviewed files, not a prerelease or a public release.
- [ ] On a trusted Mac, follow [the draft review procedure](doc-for-human/release.md).
  Run `scripts/release_gate.py review` with the approved SHA, numeric draft ID,
  original assets, trusted license reports and expected Apple team. Save the
  manifest privately outside the repository. Inspect downloaded bytes, hashes,
  platform evidence, notes and smoke-test results. Review is **not** approval.
- [ ] Obtain the authorized reviewer's detached signature for that exact manifest
  using the dedicated release key and namespace. Freeze other writers. Run
  `scripts/release_gate.py check` with fresh evidence, the external allowlist
  and signature immediately before publication. Any edit invalidates approval.
- [ ] Obtain explicit publication authorization. Only the maintainer publishes,
  manually, once. No script or prior authorization substitutes for this decision.

## 7. Verify distribution and handle failures

- [ ] From a clean client verify the immutable release, each downloaded asset,
  published digests and Linux attestations using [the verification commands](SECURITY.md).
  Repeat installation checks on the four supported targets. Retain the signed
  manifest, workflow references and results in the private release record.
- [ ] **Before publication:** stop on missing evidence, changed source, modified
  drafts, mismatched bytes or failed checks. Fix the cause and repeat affected
  gates. Source changes require a newly reviewed SHA. Never move or reuse a failed
  release tag for different source.
- [ ] **After publication:** if trust is in doubt, stop distribution, warn users
  and follow the private security response process. Never replace assets in place.
  Revoke compromised credentials where applicable and ship a reviewed new version.

## Prior preparation — historical evidence only

The earlier checklist recorded repository trust and security documentation,
build-path remapping, packaging checks, Lean release-policy proofs and packaging
fixtures. A native macOS ARM64 candidate passed archive, notice, checksum and
version checks; its ad hoc signature was correctly rejected for distribution.
An earlier full verification run passed, including rejection of a mutation permitting
mutable releases. Private reporting, repository protections, immutable releases, full-SHA
pinning and a local approval signer were previously recorded as configured.

These results do not certify this candidate. The earlier checklist left Apple
identity disclosure and notarization access, protected Linux provenance and the
clean-machine matrix open. Revalidate all controls for the approved SHA. A fixture
cannot establish real platform trust or maintainer approval.
