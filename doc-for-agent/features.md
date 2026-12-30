# Change a feature

[Agent guides](README.md) · [Feature map](../verification/features.tsv) · [Proof levels](../verification/system.md#abstraction-levels) · [Human guides](../doc-for-human/README.md)

## Find the contract

From the repository root, with [the project tools](build-acceleration.md):

```sh
rg -F '/goal' verification/features.tsv
make proof-index
rg -F 'Coder.System.Stale.resume' target/verification/proof-index.tsv
```

The map gives the human section, Rust file, related theorem and visual decision.
`terminal#work-toward-a-goal` means [this exact section](../doc-for-human/terminal.md#work-toward-a-goal).
`gap` means no related proof is claimed. A nearby theorem is not evidence for
an unrelated behavior. Read the statement and its assumptions before editing.

For `/goal`, check [resume identity](../verification/system.md#identity-at-idle-resume)
separately from `System.Session.engines_agree`. Test both an identity-only edit
and a peer edit that forces reload; the latter can hide a stale fast path.

For [reported HTTP errors](../verification/system.md#when-a-failed-request-reports-usage),
compare the actual POST count and each debit’s request number in
`goal::goal_retry_usage`. An unwanted retry can produce the right totals
from the wrong response. Keep error reports out of tool dispatch, summary
recovery, request repair and successful response bodies.

For [delayed stops](../verification/system.md#which-run-did-enter-target),
run `agent::tool_cut::retarget::delayed_goal` and `terminal::tests::goal::`.
Check the peer's objective **before** the fresh command. A stale clear and
a fresh clear can produce the same final screen. Test cancellation separately
with the old screen and the new run sharing one flag.

Test Enter before the busy indicator (`terminal::prebusy::`) and between a
status update and redraw. A mouse hit-test is not a draw. For two stops,
`successive_stops` checks each write: a missed lock drops one command, but
a refused pause can consume permission for both. For `idle_edit_requires`,
compare plain and full-screen edits before and after peer completion. Check
actual requests, image collection and billing, not just the final label.

For a [refused goal launch](../verification/system.md#who-pays-when-a-goal-loses-permission-to-launch),
run `sigil_tty_guard::goal_park` as well as `goal_prefix`. Check usage **before**
reopen and after two reopens. A single lifetime charge can hide lost goal units.

For [idle recovery](../verification/system.md#why-reload-if-the-session-files-have-not-changed),
run `dirty_refresh` and `checkpoint_refresh`. Keep the same revision across
unlock and reclaim. Inspect the first gate, not just the final reopen. Compare
raw usage IDs in order. Use `goal_refusal` for a route-only change.

For [a tool error before cleanup](../verification/system.md#what-if-a-tool-fails-before-console-cleanup),
run `console_returned`, `missing_transcript` and `session::returned`.
Check the exact saved result, not just totals. Compare the first prompt after
failure with two reopens. Never infer that an interrupted tool had no effects.
For task checkpoints, also run `sigil_full`: compare completed compactions
as well as charges. Reporting an error must not retry the failed save.
`task_conflicting_transcript` checks that a conflicting edit cannot cause
recovery to discard a paid result behind unchanged totals.

For [Chat retries](../verification/system.md#credential-changes-during-chat-retries),
keep one credential selection per `chat_request`, not per body. Check both
`gateway::retry_identity` and `System.ChatAttempts.bridge`. A local trace slot
is not proof of a POST. Never copy headers or real traces into the guides.

## Change checklist

1. **Human:** describe the task, command, expected result and how to stop or recover. Mention costs and permissions before the first risky step. Link new pages from the [guide index](../doc-for-human/README.md) and back.
2. **Visual:** for a stable UI, embed a local PNG with meaningful alt text in that section. Use a disposable home and synthetic data. Capture only the relevant state. Remove paths, credentials, real prompts and session IDs. Label re-rendered or illustrative output. Check that the text also works without the image.
3. **Agent:** update the tab-separated [map](../verification/features.tsv). Group exact command spellings with `;` only when they share the same guide, owner and proof boundary. Use `image` for a required screenshot, `cli` for text-only commands, `private` for sensitive views or `variable` for host-dependent output. Prefer a sanitized example to a waiver.
4. **Lean:** check the module level and use `@[coder_level 3]` for an interaction claim, for example. Tag maintained state predicates with `@[coder_invariant]`, not mere guards. Review changed declarations and update the [level register and file hashes](../verification/system.md#declaration-review). Register important proofs in [Audit](../verification/Audit.lean), capture independent observations and reject a realistic mutation. Map a real theorem without the `Coder.` prefix; record `gap` instead of inventing a guarantee.
5. **Verify:** `make -j2 check-docs` runs the index and focused Rust tests in parallel. For a changed function inventory, review the new row against [the baseline](../verification/system-functions.txt). Run `make -j2 check-system` for the full gates before handoff. Do not run both targets at once.

## What the checks see

The command test reads the terminal menu, three built-in aliases, Clap's
public subcommand tree and root long options including aliases. It checks
exact spellings inside the assigned Markdown section, not a repository-wide
substring. Required images need a readable local image header and alt text.
The Lean index verifies the Rust owner and resolves each named theorem.
Only the implementation gate reads live guides and images.

Keyboard-only actions, nested option flags, desktop controls, custom commands
and translation quality still need manual review. A passing check cannot tell
whether a screenshot is current, prose is true or a theorem is relevant.
