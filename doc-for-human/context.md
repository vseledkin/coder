# Read the context ruler

[All guides](README.md)

The ruler shows input tokens in the latest request. Run `/usage` for cumulative session totals, including generated output.

## Read the markers

The context ruler shows how much of the model's window the last request
used. The used portion of the thin line turns amber at 70% and red at 90%.
A stronger background tint marks the reserve. By default, when input
gets more expensive inside the window, a thin vertical tick marks the price
boundary and the reserve ends there. Compaction starts at the beginning
of that reserve. The reserve label sits below the shaded cells. When the
reserve is close to the left edge, its label appears before the usage
count. A zero reserve hides the label.
After compaction or rewind, Coder estimates usage until the next
request. On small screens the ruler collapses to a percentage.

## Compare input rates

On models with two input rates, a soft green band marks request sizes
with the lower rate and a soft red band marks the higher rate. The filled
line still tracks usage. When space permits, the countdown also shows the
threshold, for example `2× input price >272k`. Crossing that threshold
changes the rate for the whole request. On ChatGPT plans the colors show
estimated API pricing. A flat rate, missing prices or a threshold outside
the full context window leaves the track neutral.

For GPT-6.3 Astra, the Standard API estimate uses the lower rate through
272,000 input tokens. At 272,001 tokens the higher rate applies to all
input in that request. When [Codex discovery](models.md#find-the-context-window-and-price-profile)
reports a 272k default and an 872k maximum, the ruler spans 872k and the
price changes about 31% across. The direct API’s 1.05M window puts the same
boundary at 26%. Both use the same [rate table](pricing.md#astra-rate-estimate).

```text
0▕──────────────────▏───────────────────────────────────────▏872k
                   │└─ 272,000 · price change and end of reserve
                   └── 255,616 · compaction threshold
```

Changing only the reserve moves its start and leaves the divider at 272k.
With an explicit earlier compaction threshold, the tick
marks the start of the reserve. For example, a threshold of 100,000
puts the reserve between 100,000 and 116,384. The color transition
stays at 272k. With early compaction disabled, the reserve ends at
the full window. Compact terminals shorten the price caption to
`2× above 272k` or `2× >272k` before hiding it.

## Why a greeting can use hundreds of tokens

An agent request includes Coder’s instructions, enabled tool schemas and
project context alongside your words. A recorded first turn illustrates
the difference.

| Request component | Tokens |
| --- | ---: |
| Coder instructions | 483 |
| Environment, project instructions and `hey` | 206 |
| Bash tool definition | 118 |
| Other input attributed to the response item | 2 |
| **Input shown on the ruler** | **809** |
| Generated answer | 13 |
| **Total for the call** | **822** |

These counts vary by model, project and settings. The reserve is space
set aside for generation. It does not count as input.

## Edit the transcript

In full-screen mode, `/context` opens the editable transcript and reports
whether it changed. Plain mode prints the transcript path. After an edit,
the ruler updates as soon as Coder loads the change. When a previous token
count is available, `/status` marks estimated context with `~` until the
provider reports usage again. Estimates never add to billed tokens. At 85%
of the context window Coder suggests trimming the transcript.

## Compact older messages

`/compact` asks the current provider for a structured summary of older
messages. **Summary requests consume tokens and can incur cost.** They use
the same credentials, cancellation and cost checks as the main task. They
have no tools and their text stays out of the displayed answer. The meter
counts summary calls separately from conversation turns. A completed
provider reply counts even when the model refuses or the returned content
cannot be used. A confirmed pre-send connection failure adds no model
call. If a summary may have reached the provider but no usage comes back,
Coder records an unknown charge rather than retrying it automatically.
A failed compaction shows the expense of that attempt without a forecast.
Silent summaries use the configured stream idle timeout. A rate-limit
error mentioning context size does not trigger a summary. Reordering
JSON object keys preserves saved usage estimates across clients. A
changed model or changed conversation invalidates the estimate.

## Configure automatic compaction

When the active input rate rises inside the window, Coder automatically
subtracts the reserve from the last lower-rate token count. For Astra,
272,000 − 16,384 = **255,616**. Above that estimate Coder tries to compact
before the next regular request. The ruler shows `256k to compact` in an
empty session. The full window stays visible. See
[all bundled thresholds](pricing.md#what-the-colored-bands-mean).

Without an increase inside the window, Coder uses the window minus the
reserve. Set `enabled` to `false` to use that fallback on any model.
Setting `threshold_tokens` selects a custom trigger unless `enabled` is
explicitly false. Coder caps the trigger at the window minus the reserve.
Add the following to `$CODER_HOME/config.json` before starting a session.

```json
{
  "compaction": {
    "enabled": true,
    "threshold_tokens": 100000,
    "reserve_tokens": 16384,
    "keep_recent_tokens": 20000,
    "model_overrides": {
      "openai-responses/gpt-6.3-astra": { "keep_recent_tokens": 30000 }
    }
  }
}
```

### Check your settings

Coder resolves overrides for the active `provider/model` before checking
the budget. A smaller window can change both the reserve and the trigger.

| Astra settings | Reserve | Compact above | End of reserve |
| --- | ---: | ---: | ---: |
| Direct API window of 1,050,000 tokens | 16,384 | 255,616 | 272,000 |
| Codex maximum of 872,000 tokens | 16,384 | 255,616 | 272,000 |
| `threshold_tokens` of 50,000 | 16,384 | 50,000 | 66,384 |
| `reserve_tokens` of 64,000 | 64,000 | 208,000 | 272,000 |
| `context_window` of 8,192 | 2,048 | 6,144 | 8,192 |
| `enabled` set to false | 16,384 | 1,033,616 | 1,050,000 |

- Set `context_window` to a positive integer or leave it unset for model
  discovery. All token settings must be whole numbers below 2⁵³.
- An active threshold must be positive and within the known window.
- The reserve must leave room for input. By default it is the smaller
  of 16,384 and one quarter of the active ceiling. The ceiling is the
  lower price boundary when automatic pricing applies and the full
  window otherwise.
- `keep_recent_tokens` must be below the effective compaction limit.
  Its default is the smaller of 20,000 and half that limit. Both the
  reserve and retained history can be zero.

If the window is unknown, Coder can still validate an explicit threshold
and retention budget. The ruler needs a known window to draw a scale.
Invalid settings report the field before Coder saves a new prompt.

### Can a request still reach the higher rate?

Yes. Coder uses the last matching provider input count and estimates new
text at four characters per token. With no matching count it estimates the
whole request. Automatic summaries split large histories into smaller
requests to fit the estimated lower rate. Actual tokenization, a large
recent turn, an unsafe cut or a failed summary can still put a request
over the boundary. Manual `/compact` uses the full model window.

## What a summary preserves

Coder preserves recent messages verbatim, keeps tool calls paired with
results and includes any prior summary in the next summary request.
A cut cannot separate parallel calls from their results or split consecutive
assistant output items. If tool IDs are missing or overlap, or a result
has no pending call, Coder skips compaction so you can inspect the history.
A split task can require a second summary. Coder checks the session total
before each part and again before continuing the conversation. If the
limit blocks a later part, Coder retains the original messages and the
charges already incurred. A successful summary archives the original in
`log/outputs/compaction-*.json`. Empty summaries, tool calls, summaries
that do not shorten the conversation and stale summaries after an edit
are discarded. If no safe cut exists outside the recent token budget,
shorten the input or reduce that budget. An overflow gets one recovery
attempt. If the summary fails, Coder keeps the original `context_full`
diagnostic and any recorded usage. A spending limit reached during
recovery still stops the task. A successful compaction saves the new
context estimate with the transcript. Coder validates compaction settings
before saving a prompt and treats `max_output_tokens` of zero as unset.

---

[Token usage and cost estimates](pricing.md) · [Models, gateways and request settings](models.md) · [Inspect a run and edit its transcript](transcripts.md)
