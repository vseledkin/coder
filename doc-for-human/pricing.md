# Token usage and cost estimates

[All guides](README.md)

Use `/usage` for the current session or `coder stats` for a local comparison across sessions. The context ruler tracks only the latest input.

## Read session totals

`/usage` reports calls, input, cache hits, output and estimated cost for the
current session. For ChatGPT plans it also gives the usage dashboard link.
If any call lacks input or output counts, `/status`, `/usage` and session
exports show `total tokens unknown`. A provider quote can still supply the
cost. A reported zero remains visible.

## Read the footer and compaction notices

`Cache-read ratio` is the sum of cache-read tokens divided by the sum of
input tokens, including summary calls. It measures tokens, not requests or
money. Compaction never subtracts past usage. Cache writes count as input,
not hits. `0%` means confirmed misses. `≥` marks a lower bound when only
some calls report reads. Coder hides the ratio without a denominator or
useful evidence. At narrow widths the price takes priority.

`Est. saved` compares completed ordinary calls against sending the same
output with uncached input and restoring the estimated tokens removed by
compaction. The estimate deducts all recorded summary charges, even for
failed attempts. A loss appears as `Est. extra cost`. `/usage` separates the cache effect (including writes)
from the net effect of compaction against uncached rates. These are modeled
API costs, not a discount on a subscription or a provider invoice.

Coder estimates the old and replacement transcripts the same way, so
provider request overhead doesn't count as removed text. The next observed
input can reduce this estimate, never increase it. If restoring those tokens
would change the price tier, Coder uses the cheaper of the two rates for the
hypothetical request. It doesn't claim a price jump based on an estimate.

`Compaction cost $1.085` means the expense of this summary batch, not
money saved or the session total. It is already included in the session
cost. A `≈` before that amount marks an estimate based on missing cache
reads; plan sessions label the equivalent `Compaction API cost`.

The optional next-step forecast makes a **different comparison**. It
reuses the last ordinary request's read count up to the previous context
size, assumes a cold cache after the rewrite, and subtracts the cost of
that summary batch. It compares input only, before any further growth.
The forecast is never added to session savings. If you quit immediately,
only the expense counts. The forecast is omitted without comparable
context, rates or recent cache evidence. Equal costs show `Est. break-even
next step`. Consecutive compactions before a new observation retain the
strictest outstanding limit on the estimated reduction.

When the restored request would exceed the input limit or context window,
Coder stops restoring those tokens in future comparisons. Rewinds, manual
edits, rejected replacements and model switches also invalidate the
projection, not past charges. Missing prices or usage can leave savings
unavailable. Old sessions without a comparable ledger aren't repriced.

## Compare activity across clients

`coder stats` compares active Coder sessions with local Codex and Claude Code
logs in `~/.codex/sessions` and `~/.claude/projects`. It reads these files
locally and prints aggregate usage. `--days` accepts fractions, so `--days 0.5`
selects the last 12 hours. Coder uses journal timestamps. External logs are
selected by file modification time and counted for the whole session.
For Codex, each increase in cumulative usage counts toward the model active
at that snapshot. If counters decrease, Coder keeps the latest totals and
marks them partial and unpriced. For Claude Code, it deduplicates entries by
message and request ID and counts anonymous calls individually. If several
records describe the same message, the latest complete usage wins.
Repeated identical Codex counters count once, including across model switches.
Coder labels partial counts and omits their cache percentage. This includes
saved cache reads and writes that exceed the input total. A recorded charge
remains visible. Coder applies long-context rates to individual calls and
labels API price estimates. New journals record the billing mode per call.
For older events Coder uses the session's last recorded mode. It sums recorded charges and counts unpriced
records separately. It leaves missing historical charges unpriced even
when a rate for the current model is available.

## What the colored bands mean

The [context ruler](context.md#compare-input-rates) compares the price of
ordinary input at different request lengths. Green is the cheaper region
for that model. Red is the more expensive one. The colors compare two
rates for the same model, so green on one model can cost more than red
on another.

The [default compaction threshold](context.md#configure-automatic-compaction)
leaves 16,384 tokens of headroom. Both columns count input tokens.

| Models | Compact above | Higher rate above | Input multiplier |
| --- | ---: | ---: | ---: |
| `claude-haiku-5-5` | 83,616 | 100,000 | 5× |
| `gemini-2.5-pro`, `grok-4.7` | 183,616 | 200,000 | 2× |
| `gpt-6.1-sol`, `gpt-6.1-terra`, `gpt-6.2-astra`, `gpt-6.2-sol`, `gpt-6.3-astra` | 255,616 | 272,000 | 2× |
| `minimax-m3` | 495,616 | 512,000 | 2× |

Six more profiles double the input rate above 272,000 and compact above
255,616 tokens. These are `gpt-5.6-luna`, `gpt-5.6-sol`, `gpt-5.6-terra`,
`gpt-6-astra`, `gpt-6-luna` and `gpt-6-sol`. Their [direct OpenAI API
profiles](../src/catalog/openai.json) have a 1,050,000-token window.
The generic offline table uses a conservative 272,000-token window
for these six, so the higher price band can disappear on other routes.

The [bundled profiles](../src/models.json) support one base rate and
one optional long-context rate. The cutoff is inclusive for the base
rate. A model can have a long-context price above its default window.
In that case the ruler stays neutral unless the active window is larger.
Cache and output rates can change by different factors.

## Resolve a price profile

Explicit `pricing_per_token` settings come first. Switching providers preserves past charges but replaces these rates with the destination’s settings. Without a destination override, Coder considers
[reviewed OpenAI Standard rates](../src/catalog/openai.json) and matched
provider catalog rates using the [source and freshness rules](models.md#find-the-context-window-and-price-profile).
The general fallback uses bundled rates, legacy synced data and available
provider quotes. An unknown price never implies a free request.

Catalog sync reads a single context breakpoint from `cost.tiers`. Invalid
rates or multiple context breakpoints make that price profile unusable.
The rate table remains separate from account access. The [OpenAI model
listing](https://developers.openai.com/api/reference/resources/models/methods/list)
can confirm availability without returning a price.

Gateway prefixes, account suffixes and deployment versions are stripped
for price lookup. The journal records per-call amounts and session totals
round to six decimal places after each call. A provider quote is retained
separately as `provider_cost_usd` in the usage event.

## Account for cached input and missing rates

Rates must be finite and nonnegative. Catalog sync skips an invalid price
table and can still import the model's capabilities. Cache reads and writes
must fit within the total input. A 12-hour write is part of the write count.
Coder adds separate Anthropic cache counters to uncached input first.
When a Chat Completions gateway reports zero cached tokens but supplies
`prompt_cache_hit_tokens`, Coder uses the latter count.

Inconsistent counters make the token totals incomplete. If either the
counters or rates are invalid, Coder can still use a valid provider quote.
A summary quote also takes precedence when the provider omits cache reads.
`/usage` lists attempts, successful compactions and summary calls separately.
If a summary charge is unknown, net savings are unavailable. If missing
read counts could change the expense, Coder can still show the estimated
charge without claiming savings from it.

A failed compaction shows the cost of its own summary requests, including
any completed parts, without predicting a saving. Coder keeps usable billing
evidence even if the summary itself is invalid. A confirmed connection
failure before submission or an explicit rejection without usage adds no
charge. A lost reply, gateway timeout, server error or ambiguous Copilot
SDK failure can still mean the request ran. Without billing evidence,
Coder records an unknown charge, does not automatically replay that
summary, and blocks further capped requests. Coder remembers a hash of each
uncertain prompt across overflow recovery, restarts and forks. Automatic
compaction skips a batch containing that prompt. With no spending cap,
`/compact` can retry explicitly and may incur another charge.

Model charges carry a billing ID and a timestamp. Pending tool results keep
their original model, rates and billing ID. If a charge was saved before
its journal entry, `coder stats` includes the outstanding receipt. Recovery
finishes the entry without charging again. Recovering the same receipt in
a fork and its parent counts once in aggregate statistics, on the original
day rather than the day either session was reopened.

An omitted catalog rate isn't a published zero. Refresh older catalogs if
zero reads or writes priced like ordinary input might be placeholders.
Legacy flat configurations keep their billing defaults, but Coder won't
use an omitted cache rate to claim savings. With an incomplete legacy
catalog, unquoted cache usage is unpriced. Where a provider quote also
exists, the legacy subtotal remains compatible and the limit protects
at least the quoted cost.

## Enforce spending limits

For `--max-cost-usd`, Coder counts a higher provider quote against the limit
and carries amounts smaller than the displayed precision across requests.
The additional amount used by the limit is saved as `cost_limit_extra_usd`
so reopening a session keeps the same protection. If a call cannot be priced,
the session retains its known subtotal and sets `cost_known` to false.
A capped run then stops before the next request.

## ChatGPT plans

For ChatGPT plan sessions, `/usage`, `/status` and exports mark the
API equivalent with `≈` and “at API prices”. The ruler labels the rate
change as an API estimate. Plan charges can differ. For example, the
[Enterprise rate card](https://help.openai.com/en/articles/20001415-chatgpt-rate-card-enterprise-token-based-pricing)
exempts Codex traffic authenticated through ChatGPT from the API long-context
multiplier. Coder keeps its conservative compaction trigger independently.

## Astra rate estimate

GPT-6.3 Astra Standard rates in USD per million tokens, checked December 15,
2026 against the [OpenAI model page](https://developers.openai.com/api/docs/models/gpt-6.3-astra)
and [prompt caching guide](https://developers.openai.com/api/docs/guides/prompt-caching).

| Input tokens in one request | Input | Cached read | 30 min write | 12 h write | Output |
|---|---:|---:|---:|---:|---:|
| Up to 272,000 | $8 | $0.40 | $10 | $20 | $40 |
| Above 272,000 | $16 | $0.80 | $20 | $40 | $60 |

The higher rate applies to the whole request. The meter subtracts cache
reads and writes from ordinary input and counts each write once. Run `/model-info` for the source and date of the selected profile.

---

[Read the context ruler](context.md) · [Models, gateways and request settings](models.md) · [Script a task and set limits](scripting.md)
