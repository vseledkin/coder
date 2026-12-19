# Diagnose connections and inspect traces

[All guides](README.md)

Start with `coder doctor` for offline checks. Use `coder check` only when you are ready to send live requests that can incur charges.

## Start with the symptom

| Symptom | First check |
| --- | --- |
| The shell cannot find `coder` | Check `command -v coder` and the [installation path](getting-started.md). |
| A model request asks for login | Run `coder status` and check the [active credential source](authentication.md). |
| A saved conversation still uses the previous provider | Inspect `/status`. Use `/provider` or [resume with `--switch-provider`](sessions.md#switch-providers-without-starting-over). |
| The context bar has no price colors | Check the [active window and rates](pricing.md#what-the-colored-bands-mean). Flat or unavailable rates keep the bar neutral. |
| Usage seems unexpectedly high | Compare `/usage` with the [context ruler](context.md) and inspect the request locally. |

## Choose a diagnostic command

| Command | Behavior |
|---|---|
| `coder doctor` | Check local tools, authentication, permissions, proxy settings and storage offline. |
| `coder check [SERVICE]` | Contact the provider and test model listing, streaming and a tool round trip. A ChatGPT plan check also makes two requests to test encrypted reasoning reuse. These calls can incur charges. Only the fixed Bash probe can run, in a temporary directory. |
| `coder models --sync` | Refresh pricing, context limits and reasoning options from models.dev. Override the URL with `--catalog-url URL` or `model_catalog_url`. |
| `coder stats --by-model --days 30` | Group recorded usage by the requested model. |
| `coder trace [ID]` | List model requests, outcomes and usage. Defaults to the latest session here. |
| `coder trace [ID] --verify` | Reconstruct requests and check their SHA-256 hashes. |
| `coder trace [ID] --request 2 -o request.json` | Write the second request to a new private file. Omit `-o` to print it. |
| `coder gc --dry-run --days 30` | Preview removal of expired trash, old tool outputs, orphan traces, stale snapshots and rotated logs. Omit `--dry-run` to apply it. Orphan traces and rotated logs have no grace period. |
| `coder update` | Reinstall from the recorded local Cargo checkout, or print source build instructions. Pull source changes separately. |

## Test the provider

`coder check` accepts the model, endpoint, provider, key variable and
effort before or after `check`. An explicit value after the command takes
precedence. A ChatGPT plan check requires a successful model listing.
A custom address needs an explicit key variable to use credentials
from another connection.

Anthropic discovery follows explicit cursors for up to 16 pages of
1,000 models within five seconds. A failed page leaves the previous
cache intact. Exact catalog IDs take precedence over aliases when
selecting prices, display names and context sizes.

## Inspect a request safely

Traces contain **private prompts, images, tool results and model replies**.
Coder records model request JSON before transport framing, excluding HTTP
headers, under `$CODER_HOME/trace/ID`. Each distinct input item is stored
once. Coder and Freehand share `requests.jsonl` and `blobs.jsonl`.
The trace records retries, response usage, refusals and context edits.
Edits appear between the calls they separate, including compaction and
mid-turn changes. Each occurrence of a repeated message counts separately.
Claude cache markers are restored when rebuilding the original request.
The listing shows each request number, turn, item count and number of new
items. Missing token counts appear as unknown. Verification reports every
request that failed its hash check. Coder refuses to export those requests.
An interrupted final JSON record is ignored when reading. The next writer
repairs that tail before appending, preserving a complete record even if
its final newline was missing. Coder
sanitizes provider errors before recording them. `coder trace` also reads
the older Coder `calls.jsonl` format. A rewind leaves earlier trace data intact.

## Clean up saved data

Cleanup stops if `sessions` or `trash` exists but is not a directory.
Cleanup skips busy sessions, trash entries and snapshot repositories.
The preview checks existing locks without creating lock files. A later
cleanup checks again because locks and files can change between runs.
Snapshots stay available when the project folder exists, including names
that end in whitespace.

---

[Sign in and manage credentials](authentication.md) · [Models, gateways and request settings](models.md) · [Inspect a run and edit its transcript](transcripts.md)
