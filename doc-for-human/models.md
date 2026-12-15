# Models, gateways and request settings

[All guides](README.md)

Use `coder models` to list visible models, `/model` to switch, and `/effort` to adjust reasoning. Run `coder status` to see the active connection.

## Set the model and effort

`/model NAME` and `/effort LEVEL` also update the defaults for new sessions
when the current session still belongs to the active connection. Resuming
an older connection leaves the active profile alone. Command-line `--model`
and `--effort` overrides apply only to the session.

## Find the context window and price profile

`coder models` and the terminal picker cache discovered context windows,
display names and input capabilities in `models.json`. A refresh preserves
catalog pricing, reasoning levels and entries for other providers.

The executable embeds [capabilities.json](../src/capabilities.json) for
offline context-window lookup and [models.json](../src/models.json) for
fixed windows and bundled rates. An explicit context window takes priority,
then the exact ID in the local cache, then a fixed model window, then the
offline capability lookup by exact ID or base name. The [cost meter](pricing.md)
selects the price profile used by the ruler.

Catalog sync uses the smallest valid limit reported for an ID across hosts.
An exact capability record takes priority over a short-name alias.

| Source | Purpose |
| --- | --- |
| [`src/capabilities.json`](../src/capabilities.json) | Offline snapshot of context limits, maximum output, reasoning support and input formats. Coder uses its context limits as a fallback. |
| [`src/models.json`](../src/models.json) | Fixed model windows and optional rate tables, including long-context thresholds. |
| [`src/efforts.json`](../src/efforts.json) | Offline reasoning levels for the selected provider and model. |
| `~/.coder/models.json` | Local cache updated by discovery and `coder models --sync`. |

The three files under `src/` are compiled into the executable. Editing
those files requires rebuilding Coder. Discovery can update a window
without knowing a price. Catalog sync imports flat rates, so a synced
price alone cannot supply a long-context threshold.

## Route through a gateway

For a gateway serving several APIs, set `gateway` in `config.json`. For example,

```json
{
  "model": "gw-gpt-6-astra",
  "gateway": {
    "api_base": "http://127.0.0.1:4000/v1",
    "api_key_env": "GATEWAY_KEY",
    "accounts": { "gw-": "team-a" }
  }
}
```

Names containing `claude-` use Anthropic Messages at `anthropic_api_base`
or the gateway base without its trailing `/v1`. Names containing `gemini-`
use Chat Completions. Other names use Responses. The optional `accounts`
map sends `gw-gpt-6-astra` as `gw/gpt-6-astra@team-a`. The UI and usage
records keep the configured name. For a new session, explicit `--provider`
or `--api-base` bypasses gateway routing. The runtime also accepts a top-level `accounts`
map for deployment names on a single provider. A gateway's own `accounts`
map takes priority.

Gateway sessions retain their routing settings on resume. When `/model`
or `-c --model` changes APIs, Coder converts visible messages, inline
images and tool calls with their results, omitting provider-specific
reasoning. Parallel tool results stay together. If a gateway requires
text-only tool output, Coder sends tool images after the last result.
Sessions created before gateway settings were recorded keep
their original endpoint.

## Choose a reasoning level

The `/effort` picker uses the selected provider and model. The synced
catalog takes priority over bundled Freehand effort metadata. Changing
models keeps an available level or selects the closest positive level,
preferring the higher level on ties. Use `/effort off` where supported.
For a simple toggle, `/effort on` selects `high`. The picker uses the same
labels. A model without configurable levels leaves the setting alone.

## Configure Responses requests

Responses requests honor
`service_tier` from session settings. If the provider rejects encrypted
reasoning after a model switch, Coder removes those reasoning items and
retries once, preserving the visible conversation and tool results.
Responses WebSockets can be enabled independently of HTTP streaming and
prompt caching. An unsupported upgrade falls back to HTTP with the same
service tier. Authentication and rate limits apply to the upgrade itself.

## Override settings per model

Set `model_options` in `config.json` to override the connection defaults for
a particular model. Switching models restores the defaults for any fields
the new model leaves unspecified. ChatGPT sign-in skips `max_output_tokens`
because the plan endpoint rejects it. For example, with a Responses API key
you can set

```json
{
  "service_tier": "default",
  "model_options": {
    "gpt-6.3-astra": {
      "service_tier": "priority",
      "reasoning_effort": "high",
      "max_output_tokens": 4096
    }
  }
}
```

You can also set `context_window` and, for Chat Completions, `request_extra`
at either level. Coder reserves `model`, `messages`, `tools`, `tool_choice`,
`functions` and `function_call` so additional request fields cannot change
the selected model, replace history or enable tools. Compaction preserves
settings such as temperature while supplying its own summary input, tool
policy, output limit and format.

## Chat Completions and output limits

For Chat Completions, Coder picks the output limit field by model and
retries once without `stream_options` if a gateway rejects that parameter.
When a gateway supplies multiple choices, Coder takes only index zero.
It ignores other choices even when they arrive first or in separate
packets. A single choice can omit its index. Duplicate primary choices
and ambiguous indexes stop the request before tool execution.
For streamed replies, each unindexed tool call starts a separate entry.
Coder assigns missing call IDs without reusing IDs from the conversation.
Either a finish reason or an explicit `[DONE]` ends a Chat Completions
stream. A dropped connection alone never releases pending tool calls.
Explicit refusals stop the turn with status `stopped_refusal`. Coder
discards tool calls from the refused response and reports `refusal` to ACP.
A Responses stream can signal a refusal in a delta, a content part, an
output item or the final envelope. Later items cannot undo it.

Coder preserves streamed tool signatures and reasoning metadata in the
local transcript by default. Coder groups reasoning fragments by their
declared index and type, keeping the order in which each first appeared.
Provider routing recognizes a trailing dot in a DNS name and applies
model-specific effort settings to tagged IDs such as `MiniMax-M4@pool`.
Set `"keep_reasoning_items": false` to omit
reasoning from new assistant turns on Responses, Chat Completions and
Anthropic. This leaves existing history and separate request traces intact.
The default `"send_reasoning": "auto"` replays reasoning
for compatible providers and models such as DeepSeek, and for histories
with structured reasoning details. Set `send_reasoning` to `true` or `false`
to override automatic replay. Mistral requests use matching nine-character
IDs for tool calls and results. The saved transcript retains the original IDs.

## Anthropic and cross-provider history

Anthropic requests preserve signed thinking across tool calls. Coder omits
unsigned thinking from outgoing messages. If the provider rejects a thinking
signature, Coder removes the prior thinking blocks and retries once. It keeps
tool results. The default output limit is 128,000 tokens for adaptive thinking
models and 64,000 for older Claude models. Set `max_output_tokens` to override
it. Coder requests ephemeral prompt caching and marks up to three previous
request boundaries within the provider's four-breakpoint limit. On adaptive
Claude models, `reasoning_summary` requests summarized thinking.
`"parallel_tool_calls": false` disables parallel tool use on Claude and
Responses.

When sending an edited transcript, Coder converts compatible image blocks
for Responses, Chat Completions and Anthropic. It preserves supported
detail levels between Responses and Chat. It omits local fallback paths
from outgoing image blocks and replaces a local file URI with a note.
Responses file IDs still work. For Anthropic, Coder also reads explicit local
`{"type":"image","path":"shot.png"}` blocks, including images inside tool
results. Relative paths use the session working directory. Files must be
regular PNG, JPEG, GIF or WebP images up to 4 MB. Unavailable files become
explanatory text. These conversions leave the original transcript intact.

---

[Sign in and manage credentials](authentication.md) · [Read the context ruler](context.md) · [Token usage and cost estimates](pricing.md) · [Diagnose connections and inspect traces](diagnostics.md)
