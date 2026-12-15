# Read the context ruler

[All guides](README.md)

The ruler shows input tokens in the latest request. Run `/usage` for cumulative session totals, including generated output.

## Read the markers

The context ruler shows how much of the model's window the last request
used. The filled line turns amber at 70% and red at 90%. The `┊` marker
shows the compaction threshold and `░` marks the reserved tokens. The
center label shows the space left before compaction, including any
earlier threshold you configured. After compaction or rewind, Coder
estimates usage until the next request. On small screens the ruler
collapses to a percentage.

## Compare input rates

On models with two input rates, a soft green band marks request sizes
with the lower rate and a soft red band marks the higher rate. The filled
line still tracks usage. When space permits, the center caption names the
threshold, for example `2× input rate above 272k`. Crossing that threshold
changes the rate for the whole request. On ChatGPT plans the colors show
estimated API pricing. A flat rate, missing prices or a threshold outside
the usable window leaves the track neutral.

For GPT-6.3 Astra, the bundled estimate uses the lower rate through
272,000 input tokens. At 272,001 tokens the higher rate applies to all
input in that request. A 1.05M window puts the change about 26% across
the ruler. See the [rate table](pricing.md#astra-rate-estimate).

```text
0 ├━─────────────┬────────────────────────────────────────┊░┤ 1.05M
  used          272k                               compact ↑ reserve
  lower rate     │ higher rate
```

The divider at 272k illustrates the color transition. The terminal uses
the band itself to show this change. Compact terminals hide the price
caption first and keep the token counts when possible.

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
cannot be used. A failed connection without a reply adds no model call.
Silent summaries use the configured stream idle timeout. A rate-limit
error mentioning context size does not trigger a summary. Reordering
JSON object keys preserves saved usage estimates across clients. A
changed model or changed conversation invalidates the estimate.

## Configure automatic compaction

By default Coder attempts a summary near the model's context limit or
after an overflow. To opt into earlier compaction, add a block like this
to `$CODER_HOME/config.json` before starting a session.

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
