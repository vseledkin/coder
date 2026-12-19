# Review fixes — progress checklist

Baseline: `63ea338`, `b720793`, `fe86b49`. Work in order. For each fix, reproduce the failure, update Rust and Lean, and check focused tests against independently observed behavior. Final verification covers the combined tree.

1. [x] **Credential lifecycle.** Refuse missing named keys on resume and on each attempt. Preserve explicit anonymous access, rotation, and draft recovery.
2. [x] **Provider migration and pricing.** Keep past charges, replace the pricing basis for future calls, enforce caps, and prevent partial migration from mixing routes and transcripts.
3. [x] **Compaction recovery.** Prevent automatic replay of uncertain summary submissions across retries, overflow, and restart. Preserve charges, allow explicit recovery, and block capped requests with unknown cost.
4. [x] **Portable history.** Remove opaque encrypted provider state while retaining visible text, compatible media, and tool pairs. Check all nine protocol combinations.
5. [x] **Bash revocation.** Retry durable removal even when execution is already off. Keep cancellation, failure, and session isolation safe.
6. [x] **Combined verification.** Run both Lean gates, Clippy, formatting and whitespace checks. Verify negative controls and review the final diff.

## Verification record

Verified the combined implementation at `d54ca0f` (including the `coder check` diagnostic follow-up). The fixes, in checklist order, are `b3c52a8`, `7b2bce7`, `80a095b`, `a77b210`, and `86e13cd`.

- `make lean-verify-model`: 463 declarations audited.
- `make lean-verify-implementation-conform-to-model`: 560 Rust results, 11 reference results, minimal TLS rerun, 28 source checks, and 124 behavior comparisons passed.
- Lean rejected all five altered observations: anonymous fallback, stale rates bypassing the cap, duplicate summary submission, encrypted history transfer, and a retained Bash grant after repair.
- `cargo clippy --locked --all-targets --all-features -- -D warnings`, `cargo fmt --check`, and `git diff --check` passed.
