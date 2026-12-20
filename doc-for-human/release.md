# Release Coder safely

[Guide index](README.md) · [Security](../SECURITY.md)

Only the maintainer can authorize signing, external submissions, tag pushes,
draft changes and publication. These are **separate decisions**. Stop if a
check fails, evidence is missing, the source changes or a draft is edited.
Never use a force push, substitute a PR build or bypass a failed check.

## 1. Establish trust before the first tag

- Enable a private reporting channel, mandatory full-SHA Actions pinning,
  read-only default tokens and GitHub immutable releases. Restrict repository
  write access to trusted maintainers. Review account recovery and MFA.
- Require a PR on `master` with resolved discussions. Block deletion and force
  pushes without bypass. Require the up-to-date branch checks `licenses`,
  `Lean model without Rust` and `Rust conformance and mutation checks` from
  GitHub Actions. Dismiss stale approvals when new changes are pushed.
- While the owner is the sole collaborator, PRs can merge without a second
  reviewer. **Before adding a collaborator**, require at least one approval.
  GitHub does not switch modes automatically. The release checker rejects zero
  required approvals unless it can confirm the owner is the only collaborator.
  This exception never waives the signed release approval. Review build scripts,
  workflow permissions, dependencies, GitHub environment rules and release
  code separately. Never put signing credentials on public CI runners.
- Configure active repository tag rulesets for `refs/tags/v*` with no
  exclusions. Restrict creation to the release maintainer. In a separate
  ruleset forbid updates and deletions **without a bypass**. Inspect actors
  manually. The checker tests rule presence, not who may bypass them.
- Keep trusted public signer lists outside the checkout, controlled by the
  maintainer. Set up Git tag verification with trusted signers. For draft
  approval use a dedicated SSH key and an OpenSSH allowed-signers file with
  a line `coder-release namespaces="coder-release-v1" ssh-ed25519 PUBLIC_KEY`.
  Confirm fingerprints out of band. Never trust public keys supplied by a PR.

## 2. Freeze the source

Review the version, [changelog](../CHANGELOG.md), dependencies, notices and CI at the exact
approved `master` tip. Work from a clean checkout without custom build flags,
Cargo overrides or unreviewed caches. Use Python 3.11+, OpenSSH with `-Y`,
Rust 1.100.1, the pinned Lean toolchain, current `gh` and the
[packaging prerequisites](development.md#package-a-release). Run:

```sh
git status --porcelain
make check
make licenses
actionlint
```

Require a clean status and green `master` push runs for both `verification.yml`
and `licenses.yml`, not just PR checks. Resolve cancellations and investigate
any omitted optional tests. With separate approval, create and push a **signed
annotated** `vMAJOR.MINOR.PATCH` tag matching `Cargo.toml` at that exact SHA.
Verify the signer, tag object and target locally and on GitHub. Keep `master`
stable until publication. A tag triggers builds, **never publication**.

## 3. Prepare the four native archives

The release set is exactly `coder-VERSION-TARGET.tar.gz` and an adjacent
`.tar.gz.sha256` for each target in [deny.toml](../deny.toml): ARM64 and
x86-64 on Linux GNU and macOS. Do not upload raw binaries, logs, build trees,
installers or additional assets. A format change requires a policy review.

**Linux:** use only the successful protected-tag [Linux workflow](../.github/workflows/release-build.yml).
It builds on native Ubuntu 24.04 runners, checks the archive and runs the CLI.
A separate job without checkout attests archive bytes. Download from this run,
not a PR or the license job. Verify [provenance](../SECURITY.md) before use.
Test on the advertised glibc baseline rather than inferring it from the ABI name.

**macOS:** use a clean native build for each target. `make dist` creates an
**unsigned candidate**, not a release. Record the SHA-256 of the executable at
`target/TARGET/release/coder` against the approved tag and build record.

The same trusted Mac may build and sign. Isolate the **signing session**:
finish the build first, close untrusted processes, and use a clean, reviewed
tooling checkout with the verified release tag, never a PR checkout or CI
artifact. Use a trusted local terminal and toolchain, not a shared runner.
Keep keys and notarization credentials in Keychain. Confirm that disclosure
of the certificate holder name and Team ID is acceptable. A matching digest
alone does not prove where the input came from.

1. **Sign only after authorization.** Run `make sign`. It defaults to the
   native executable above; to use a separate approved build or handoff, run
   `env UNSIGNED_BINARY="/absolute/path/to/coder" make sign`. Supply the Team ID
   and the unsigned SHA-256 from the independent build record. Confirm `SIGN`.
   The tool requires one valid Developer ID Application identity for that team,
   signs a private copy outside the checkout with hardened runtime and a secure
   timestamp, verifies it, and reports the copy's path and signed SHA-256.
   It does not build, execute, submit or change the original binary.
2. **Submit only after separate authorization.** Run `make notarize`. Enter the
   Team ID, signed copy path and signed digest from step 1, and the name of the
   existing `notarytool` Keychain profile (never a password). Confirm `SUBMIT`.
   Only the signed `coder` is zipped and sent to Apple. Keep the private JSON
   receipts beside the signed copy. If interrupted, check submission history
   and the receipt before retrying; a request may still be processing.
   A submission ID is not acceptance. Require `Accepted` and successful online
   signature verification. Standalone CLI executables cannot be stapled.

Both commands require a local interactive terminal. Prompts also accept values
from local environment variables `APPLE_TEAM_ID`, `UNSIGNED_SHA256`,
`SIGNED_COPY`, `SIGNED_SHA256` and `NOTARY_PROFILE`. Never commit or log their
values. Neither command approves or publishes a release.

On the matching build host, set `SIGNED_COPY` to the verified path, compare
its digest with the record, and package **without rebuilding**:

```sh
python3 scripts/dist.py --archive --signed-binary "$SIGNED_COPY"
python3 scripts/verify_release.py "$ARCHIVE" --target "$TARGET" \
  --binary "$SIGNED_COPY" --licenses "target/dist/licenses-$TARGET.txt"
```

The packaging check enforces allowed members, executable architecture, file
modes, notices, dependency report, checksum and common private path markers.
It is not a comprehensive secret scanner. Independently inspect contents,
signature identity, build inventory, supported OS versions and privacy before
uploading. Smoke-test a fresh installation on all four targets with synthetic
credentials: version, terminal, login, Bash permissions, MCP and clipboard.

## 4. Review a draft and verify approval

Use an authorized, separate account or session to create a **draft only** for
the existing tag, with final notes, supported versions and publisher identity.
Stage exactly eight files. Keep the independently reviewed originals outside
the checkout. Do not use copies downloaded from the draft as originals.

On a trusted Mac with read access to the draft, rulesets, Actions settings and workflow runs,
set `COMMIT` to the approved full SHA, `DRAFT_ID` to the numeric GitHub release
ID, `ASSETS` to the originals directory and `APPLE_TEAM_ID` to the expected ID.
Generate the four trusted reports with `make licenses`. Run from the reviewed,
clean checkout in Bash, with `PRIVATE` pointing outside it:

```bash
set -eu
umask 077
args=(--commit "$COMMIT" --draft "$DRAFT_ID" --assets "$ASSETS"
      --licenses target/dist --team "$APPLE_TEAM_ID")
python3 scripts/release_gate.py review "${args[@]}" > "$PRIVATE/manifest.json"
```

The gate checks protections, the signed tag, workflow results, exact asset
set and GitHub digests. It downloads the draft again without running it,
checks archive contents and verifies Apple or Linux platform trust. Review the
manifest including notes and hashes, the clean-machine results and signer
identity. `review` is **not approval**. Only the authorized reviewer may sign
the reviewed manifest on a trusted device, using a dedicated approval key:

```bash
ssh-keygen -Y sign -f "$APPROVAL_KEY" -n coder-release-v1 "$PRIVATE/manifest.json"
```

Immediately before publishing, regenerate all evidence and verify the detached
signature against the external allowlist, not against a supplied manifest:

```bash
python3 scripts/release_gate.py check "${args[@]}" \
  --signers "$ALLOWED_SIGNERS" --signature "$PRIVATE/manifest.json.sig"
```

## 5. Publish once, then verify

There is no publication command in CI or in the checker. A successful `check`
applies only to that snapshot. Freeze other writers and confirm the exact
draft, tag, settings and approval are unchanged before the maintainer manually
publishes. Local checks are not a GitHub access control or atomic transaction.
Any change requires verification and fresh approval. From a clean client,
[verify the release and each asset](../SECURITY.md), compare digests and test
installation again. Keep the manifest, detached approval and audit evidence.

If a release is suspect, stop distribution, warn users and investigate via
[the security policy](../SECURITY.md). Do not move a tag or replace binaries.
Revoke compromised credentials, issue a security notice and ship fixes as a
new reviewed version. Never reuse a failed release tag for different source.
