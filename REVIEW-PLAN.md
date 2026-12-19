# Review fixes — progress checklist

Baseline: `63ea338`, `b720793`, `fe86b49`. Work in order. For each fix, reproduce the failure, update Rust and Lean, and check focused tests against independently observed behavior. Final verification covers the combined tree.

1. [x] **Credential lifecycle.** Refuse missing named keys on resume and on each attempt. Preserve explicit anonymous access, rotation, and draft recovery.
2. [x] **Provider migration and pricing.** Keep past charges, replace the pricing basis for future calls, enforce caps, and prevent partial migration from mixing routes and transcripts.
3. [x] **Compaction recovery.** Prevent automatic replay of uncertain summary submissions across retries, overflow, and restart. Preserve charges, allow explicit recovery, and block capped requests with unknown cost.
4. [x] **Portable history.** Remove opaque encrypted provider state while retaining visible text, compatible media, and tool pairs. Check all nine protocol combinations.
5. [x] **Bash revocation.** Retry durable removal even when execution is already off. Keep cancellation, failure, and session isolation safe.
6. [ ] **Combined verification.** Run both Lean gates, Clippy, formatting and whitespace checks. Verify negative controls and review the final diff.
