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
