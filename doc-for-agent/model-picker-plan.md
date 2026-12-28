# Unified model picker implementation plan

[Agent guides](README.md) · [Backlog](backlog/backlog.md) · [Current picker behavior](../doc-for-human/models.md#which-models-appear-in-the-picker)

**Implementation checklist.** This work contributes to CODER-003 (provider
switching) and exercises CODER-002 (authentication) and CODER-008 (billing).
It does not by itself close those items.

## User contract

Open `/model` or Alt+P, search by model or connection, and select one row.
Show the model ID, connection and billing method on each row. Mark the current
pair. If two connections list the same model, show both. For example, choosing
`example-model · Copilot` while using `example-model · API key` is a connection
change even though the model name stays the same.

| Selection | Result |
| --- | --- |
| Current connection | Keep existing `/model` behavior, gateway routing and preference rules. |
| Another connection, fresh empty session | Adopt the selected connection and model together. |
| Another connection, existing or resumed session | Name the destination and billing method. Warn that future requests share earlier messages and tool output. Require explicit confirmation; default to keeping the current connection. |
| Cancel, stale selection or failed validation | Keep the session, draft, preferences and home default unchanged. Never fall back to a different connection. |

A cross-connection choice changes this conversation only. Ordinary resume must
restore the chosen pair. `/new` still uses home defaults and launch options.
Keep `/provider` available. For the first release, only an explicitly selected
row may change connections via `/model`. Preserve manual `/model NAME`, typo
confirmation, scripts, `--model` and `coder models` on their existing routes.
Defer qualified command syntax and automatic routing of typed names. Model
IDs may already include `/` or `:`.

## Implementation sequence

- [x] **1. Resolve connection candidates.** Extract reusable, read-only route
  construction from [setup](../src/setup.rs) and [config](../src/config.rs).
  Include the actual session (even a resumed or overridden route), home default,
  saved profiles and authenticated built-in services with complete settings.
  Use existing credential precedence and endpoint checks. A saved key without
  a profile must work for a known preset. Do not prompt, change defaults, guess
  regional endpoints or bind arbitrary environment keys to hosts. Keep ChatGPT
  plan, Codex, API key and Copilot distinct. Deduplicate equivalent candidates
  only when effective authentication, endpoint and profile settings agree.
  **Check:** list two working connections after saving the second key without
  making it default; verify no writes to configuration.

- [x] **2. Discover per connection.** Extend the [picker](../src/terminal/picker.rs)
  to request visible models via [existing discovery](../src/agent.rs) on open.
  Bound concurrency and timeouts. Publish results progressively, current
  connection first, without waiting for slow or failed services. Reuse valid
  in-memory results per connection and login revision, not per model name.
  Discard results after logout, credential rotation or profile edits; retain
  Codex reopen checks and retry failed or empty lists on reopen. Only use
  explicit custom lists for their matching profiles. Do not use pricing data
  as proof of access. For non-listing services such as Vertex, explain how to
  select the connection and enter a manual ID. Discovery sends no transcript
  or inference requests. **Check:** a slow endpoint, a 403 and a successful
  list can coexist; filtering does not launch new requests.

- [x] **3. Carry selection identity through the terminal.** Replace name-only
  picker results with a connection reference, model ID, discovery revision and
  safe display labels. Update [input](../src/terminal/input.rs), rendering,
  [dialog validation](../src/terminal/dialog.rs) and the [terminal input
  event](../src/terminal.rs). Never reconstruct a choice from display text,
  provider prefixes or a row index. Preserve the highlighted pair as results
  arrive. Clear any pending selection on edits, cancellation or invalidation.
  Keep raw typed names distinct from explicit row selections, including Tab,
  Enter, Alt+P and command history. **Check:** duplicate model IDs remain
  separately selectable even when providers reply in reverse order.

- [x] **4. Commit through the existing switch path.** In [console](../src/console.rs),
  keep `change_model` for same-connection choices. For a different connection,
  construct the destination from its own settings, apply the selected model
  before validation and confirmation, and share `/provider`'s consent and
  [session migration](../src/session.rs) logic. Revalidate the selected scope
  before commit, including after a dialog. If it changed, require reselection.
  Recheck program restrictions and resolve Bash permission for the new identity.
  Preserve history conversion, tool pairs, destination limits, effort, pricing,
  cumulative usage and spending caps. Do not reuse old request options or
  assume prompt-cache hits across providers; missing usage remains unknown.
  **Check:** the next request and the first request after restart use the exact
  chosen model, endpoint and credential, not the destination's default model.

## Verification and delivery

- [ ] Pair each step with Lean and Rust evidence. Extend [Discovery](../verification/Coder/Discovery.lean)
  from one scoped list to a collection of independently scoped choices. Prove
  each row belongs to its source and a stale reply cannot authorize selection.
  Connect selection to [Connection](../verification/Coder/Connection.lean) and
  [Preferences](../verification/Coder/Preferences.lean): no unauthorized history
  transfer, cancellation preserves state, and a cross-connection choice leaves
  home defaults alone. Model the resulting resume in the product journey.
- [ ] Extend [terminal setup tests](../tests/cli/setup.rs) with two loopback
  providers and synthetic credentials. Compare observed picker rows, consent,
  destination requests, persisted state and resumed usage against Lean predictions.
  Keep single-connection, hidden-model, gateway, draft and manual-ID regressions.
  Add negative controls: substitute the other connection for a duplicate ID,
  accept a late reply after logout, or switch after declining consent. Require
  each altered observation to fail conformance.
- [ ] Update the human model, session and shortcut guides with the feature.
  Run focused PTY and docs tests, `make check`, `make test`, then
  `make lean-verify-model` and `make lean-verify-implementation-conform-to-model`
  sequentially using the [project workflow](README.md#mbx-first-rust-development).
  Record results separately from this proposal.
