# Coder release checklist

This is a readiness tracker, not authorization to sign or publish. Follow the
[maintainer guide](doc-for-human/release.md). Keep credentials, personal IDs,
private logs and unpublished vulnerability details out of this file.

## Repository preparation

1. [x] Document public-repository trust boundaries, reporting and release ownership.
2. [x] Remap build paths and validate archive contents, checksums and notices.
3. [x] Formalize release policy in Lean and compare independent packaging observations.
4. [x] Exercise local packaging and the verification gates without signing or uploading.

## Maintainer actions before the first release

5. [x] Enable private vulnerability reporting (verified through the GitHub API).
6. [x] Complete GitHub repository protections:
   - [x] Protect `master` with [ruleset 29971012](https://github.com/vseledkin/coder/rules/29971012):
     mandatory PRs, resolved discussions and all three required GitHub Actions
     checks on an up-to-date branch. Block force pushes and deletion, with no bypass.
     Solo owner: zero required PR approvals. Restore one before adding collaborators.
   - [x] Protect `v*` release tags: [admin-only creation](https://github.com/vseledkin/coder/rules/29971087)
     and [no updates or deletion](https://github.com/vseledkin/coder/rules/29971086) with no bypass.
   - [x] Enforce full-SHA pinning for Actions.
   - [x] Enable immutable releases.
7. [x] Configure the local trusted approval signer. Verify key permissions,
   passphrase protection and the release-only signer binding.
8. [ ] Approve public certificate identity disclosure and validate private Apple
   notarization access. Keep keys out of GitHub.
9. [ ] Establish protected tag builds for Linux with build provenance; check
   platform baselines, dependency inventories and a clean-machine install matrix.

## Each release (repeat on a fresh copy)

10. [ ] Review the exact release commit, lockfile, version, licenses and release notes;
   require green remote and local checks. Authorize and verify the signed tag.
11. [ ] Build the four native archives from that revision. Sign and notarize the
    macOS binaries with explicit approval. Validate final bytes and checksums.
12. [ ] Verify provenance and smoke-test each platform. Stage a draft only with
    permission; download and compare the entire asset set against the originals.
13. [ ] Obtain explicit approval of the final draft and digests. Publish once,
    verify the immutable release and its downloaded assets, then document results.

## Local verification record

- The native macOS ARM64 candidate passed archive, notice, checksum and
  version checks. The signed-package path rejected its ad hoc signature.
- The model audit and full implementation gate passed, including the
  [release evidence fixtures](verification/release_evidence.py) and a rejected
  mutation that allowed mutable releases. The fixtures do not contact Apple
  or GitHub and cannot certify a release.
- The live repository protection check passed after enabling full-SHA pinning
  and immutable releases. This does not verify a release candidate or authorize
  publication. Platform checks and approval remain outstanding.
