# Coder

Use [Lean](verification/README.md) to formalize the intended behavior
of Coder’s subsystems, prove their invariants, and establish consistency
across subsystem boundaries. When intended behavior changes, update the
affected models and proofs accordingly.

Use negative controls to show that the proofs detect implementation errors.

For user-facing changes, follow the [feature checklist](doc-for-agent/features.md).
Update the human guide and [feature map](verification/features.tsv) together.
Include a sanitized screen for visual tasks when possible. Assign the smallest
applicable [Lean level](verification/system.md#abstraction-levels); mark state
invariants explicitly. Use `make -j2 check-docs` for fast feedback and
`make -j2 check-system` for both gates plus lint without duplicate replay.

Verify that the Rust implementation conforms to the models by comparing
independently observed behavior with Lean’s predictions. Cover subsystem
interactions, edge cases, and failure paths.

Run `make lean-verify-model` to check the models and their proofs, and
`make lean-verify-implementation-conform-to-model` to check Rust against
them. Investigate discrepancies rather than weakening a proof or test to
make it pass.

## Rust development

Use Rust 1.100.1 as pinned in `rust-toolchain.toml`. Prefer MBX for all trusted
Rust projects. In this checkout use `make build`, `make test`, `make benchmark`
and `make check`, or `./scripts/mbx-cargo` for individual commands. See the
[build skill](doc-for-agent/skills/rust-build-acceleration/SKILL.md). Preserve
the uncached measurement control, release isolation and candidate sandboxes.
Never mount a shared developer cache into an untrusted worker.

## Provider cache and context decisions

Cache is always in scope. For **every Lean proof of provider cost or savings**,
use `Coder.ProviderCache` and its shared `Pricing.estimate` kernel. Register new
price-producing definitions and comparisons in `CacheAudit` in
`verification/Audit.lean`. Importing the module alone is not enough. Explicitly
model cache hits (including measured zero), writes by duration, generated output
and the applicable tier for each request. Zero hits is a cold-cache case, not
an exemption. Model unknowns as unknown. Prove any flat-rate simplification
against the cache model. Raw token counts, bytes and latency are not money.
Ledger and cap proofs may quantify over already billed or quoted amounts.

Keep provider cache economics in scope for all prompt, memory, compaction and
benchmark changes. See [ProviderCache.lean](verification/Coder/ProviderCache.lean).
Preserve stable prefixes and append new information. A shorter prompt can cost
more: compare avoided input charges with lost cache discounts, cache writes,
extra output, retries and retrieval. Respect correctness and window limits first.
Use the applicable provider/model price tier; distinguish observed cache reads
from projected reuse. Missing telemetry is unknown, not a zero-cost hit. Report
cache reads, writes, output and cost per successful task, not token counts alone.

## Voice input

`/voice` runs Whisper in the separate `coder-voice` helper in [voice/](voice/).
Read [doc-for-agent/voice.md](doc-for-agent/voice.md) before changing it,
keep its protocol in step on both sides, and update
[Voice.lean](verification/Coder/Voice.lean) when the composer's voice keys
change. Build and test the helper with `./scripts/mbx-cargo test --locked -p coder-voice`; Linux
needs `libasound2-dev` and CMake. Never commit model files.

## Public repository and releases

Follow the [release guide](doc-for-agent/release.md) and [security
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
