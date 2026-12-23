# Coder

Use [Lean](verification/README.md) to formalize the intended behavior
of Coder’s subsystems, prove their invariants, and establish consistency
across subsystem boundaries. When intended behavior changes, update the
affected models and proofs accordingly.

Verify that the Rust implementation conforms to the models by comparing
independently observed behavior with Lean’s predictions. Cover subsystem
interactions, edge cases, and failure paths.

Run `make lean-verify-model` to check the models and their proofs, and
`make lean-verify-implementation-conform-to-model` to check Rust against
them. Investigate discrepancies rather than weakening a proof or test to
make it pass.

## Voice input

`/voice` runs Whisper in the separate `coder-voice` helper in [voice/](voice/).
Read [doc-for-agent/voice.md](doc-for-agent/voice.md) before changing it,
keep its protocol in step on both sides, and update
[Voice.lean](verification/Coder/Voice.lean) when the composer's voice keys
change. Build and test the helper with `cargo test -p coder-voice`; Linux
needs `libasound2-dev` and CMake. Never commit model files.

## Public repository and releases

Follow the [release guide](doc-for-human/release.md) and [security
policy](SECURITY.md). Treat tracked files, CI logs and artifacts as public.

- Never commit, print or upload private keys, credentials, local signing
  configuration, real session data or unredacted diagnostics. Keep Apple
  signing keys and notarization credentials in the local macOS Keychain.
- Treat pull requests, their build scripts and artifacts as untrusted. Use
  disposable hosted runners, read-only permissions and no release secrets.
  Pin third-party Actions to reviewed full commit SHAs. Never run untrusted
  code in the signing environment or promote pull-request artifacts.
- Build from a clean, approved revision with locked dependencies. Preserve
  required notices, sign and notarize macOS distributions, and verify final
  archives, checksums and provenance independently. Stop on any failed gate.
- Get explicit maintainer authorization before using signing identities,
  submitting to Apple, pushing tags or commits, changing repository security
  settings, or creating, modifying or publishing a GitHub release.
- Model changes to release policy in Lean and test actual packaging behavior.
  Never substitute a simulated approval for platform or maintainer checks.
