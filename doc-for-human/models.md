# Models, gateways and request settings

[All guides](README.md)

Use `coder models` to list visible models, `/model` to switch, and `/effort` to adjust reasoning. Run `coder status` to see the active connection.

## Check provider compatibility

Most live testing has been with **OpenAI**. Coder aims to work with every
[Freehand provider and model](https://github.com/microsoft/FreeHand#models-and-providers).
Other providers remain untested with live accounts. Check that your account
supports the model, tools and billing settings you plan to use.

1. Run `coder status` to confirm the selected provider and credential source.
2. Run `coder models` if your provider supports model discovery. A catalog
   entry alone doesn't tell you which models your account can use.
3. To test a live request, run `coder -p "Reply with OK"`. For streaming and
   tool checks, see [`coder check`](diagnostics.md#choose-a-diagnostic-command).
   Both can incur charges.

## Inspect the current model

Run `/model-info` in chat. When idle, Coder requests the provider's model
list, then resolves the active model again. This sends no conversation
content. A failed listing keeps the last successful observation and its
timestamp. During a running turn, or with `/model-info --offline`, the
command reads the session snapshot. Use `coder models --metadata` for
machine-readable public fields from a fresh listing.

The report distinguishes provider-supported reasoning levels from the
levels Coder can send. It also shows the selected context window,
compaction trigger, reserve, retained history, available input and output
limits, rates and evidence dates. A missing value is unknown. A model
that appears in a price table may be unavailable to your account.

## Which models appear in the picker?

Type `/model` and press Enter, or use Alt+P. Search by model or connection,
move with ↑/↓ and press Enter to select. The check mark identifies the current
model and connection. When the same model ID appears on two connections,
the description starts with the login method, for example `API key · Google Gemini`
or `Google login · Antigravity`. You can also filter by login method. Esc cancels.
Alt+P keeps your unsent draft.

If the session is busy, its configuration needs repair, or the chat was
removed, Coder cancels the selection. Wait for the other turn to finish,
fix the configuration, or check the new chat. **Press Alt+P and choose the
connection again.** Enter alone can send the draft behind the picker. A
manually typed `/model NAME` can select the same name on the current
connection instead.

![Busy session: reopen /model with Alt+P when the turn ends. The composer is empty.](screenshots/model-busy.png)

*Re-rendered from a test terminal with an empty draft.*

The picker asks the current connection and other configured connections for
model lists in the background. It can also use a saved login or a recognized
environment key for a built-in service with an unambiguous endpoint. Configure
a profile first for regional services or when one key name covers multiple
hosts. Discovery sends no conversation history. One slow or failed service
does not block the others. A listed model can still be restricted by the service.

Selecting a [Google Antigravity](authentication.md#google-antigravity) row
starts Google's agent in the same interface after confirmation. Coder checks the
model against the live agent before using it. Changing Antigravity models keeps
that agent session. Pick a Coder connection to close it and resume the parked
Coder chat. Neither chat's history is sent to the other. Antigravity handles its
own instructions, tools, usage and compaction; use its supported rules for
customization. This integration accepts text, including `/usage` and `/compact`
when advertised by `agy`. Esc interrupts and disconnects; reselect a model to
start a new agent session. Coder cost limits, restricted sessions and Sigil
programs cannot use this agent.

Selecting a different native connection changes **this conversation only**. For an
existing conversation, confirm [what history will be shared](sessions.md#switch-providers-without-starting-over).
To enter an unlisted model on the current connection, type `/model NAME`
directly rather than selecting another connection. `coder models` continues
to list just the requested connection.

With [ChatGPT via Codex](codex-auth.md), reopening the picker checks the
linked account again. Reopen to retry failed or empty lists, or if a profile
or sign-in changed. Bundled prices and cached metadata do not supply models.

Custom gateways can also use an explicit `connections.<id>.models` list
for the matching profile. These entries are configured locally and can
fall out of date. You can still enter a model ID manually for services
that lack a listing endpoint.

## Set the model and effort

`/model NAME` and `/effort LEVEL` also update the defaults for new sessions
when the current session still belongs to the active connection. Resuming
an older connection leaves the active profile alone. Command-line `--model`
and `--effort` overrides apply only to the session.

## Find the context window and price profile

The context ruler, compaction policy and `/model-info` share the same
session profile. Explicit settings select a window within the known
connection maximum. Coder checks each field against applicable evidence.

| Order | Source | What it can establish |
| --- | --- | --- |
| 1 | Provider listing for the endpoint, authentication and model | Visible IDs, reported limits, capabilities and account defaults |
| 2 | [Reviewed OpenAI profiles](../src/catalog/openai.json) | Published API limits and Standard rates, documented Codex limits where available |
| 3 | `coder models --sync` | Provider-specific [models.dev](https://models.dev/) data or a configured catalog |
| 4 | [Bundled table](../src/models.json) and [offline capabilities](../src/capabilities.json) | Reference estimates and compatibility fallbacks |

For each supported field, fresh evidence wins first. Coder considers
provider observations fresh for 24 hours and published or synced data
fresh for 30 days. If every dated source is stale, Coder prefers the
highest-ranked dated value before using offline estimates. Zero and
future timestamps are invalid. The age rules are Coder policy. Running
a check leaves the bundled verification dates unchanged.

For example, [Codex](https://learn.chatgpt.com/docs/models) can advertise
a 272k default and 872k maximum for Astra. The [direct API](https://developers.openai.com/api/docs/models/gpt-6.3-astra)
documents 1.05M total and separate input and output limits. Coder uses
the Codex maximum for the Codex ruler. If the account advertises a usable
percentage or input cap, Coder respects that limit alongside its reserve.
An API-equivalent price band on a ChatGPT plan carries an `≈` label.
See [cost estimates](pricing.md) for the billing distinctions.

The local `~/.coder/models.json` stores scoped provider observations and
separate synchronization dates. An unrelated refresh cannot make a price
look newer. The legacy catalog combines conflicting limits conservatively.
Model selection and capability discovery stay separate. The four bundled
JSON files, including [efforts.json](../src/efforts.json), ship in the executable.
Rebuild Coder after editing them.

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

Run `/model-info` to refresh the model list, then `/effort` to see the
levels for this model and connection. Select a level or type it directly,
for example `/effort ultra`. Use `--effort LEVEL` for a single launch.
`/model-info --offline` checks local information without contacting the provider.

The picker identifies where its choices came from:

- **Provider discovery** uses the list returned for your account and model.
  If Astra reports `ultra` and `persistent` after `max`, both appear. Other
  models, or the same model on a different connection, may offer fewer levels.
  A cached list older than 24 hours is marked **stale**. Use `/model-info`
  to refresh it. A public catalog cannot override this account-specific list.
- **Synced catalog** or **bundled catalog** supplies choices when the
  provider did not report them. These are model presets, not proof of access.
- **Unverified defaults** are manual choices for models with no known list.
  The provider may reject them. An explicitly empty list means the effort
  is not configurable; Coder does not fill it with defaults.

Changing models keeps a level the new model offers. Otherwise Coder picks
the nearest known positive level, preferring the higher level on ties.
Use `/effort off` where supported. For a simple toggle, `/effort on`
selects `high`. A model without configurable levels leaves the setting alone.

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
The reduced request has its own retry allowance. Coder checks the credential
again before resending the conversation. If your selected API key changed or
is missing, Coder stops instead of resending under another key:

```text
Provider credentials changed. Retry with the intended account.
```

Check `coder status` and the [key source](authentication.md#choose-which-credential-to-send)
before submitting again. A new call can select a different key. Stopping a
retry cannot recall a request the gateway already received.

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
