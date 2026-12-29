# Sign in and manage credentials

[All guides](README.md)

Use `/login` in chat or run `coder login` for direct ChatGPT sign-in. For a separate Codex session choose [Continue with ChatGPT (codex)](codex-auth.md). Check the result with `coder status`.

## Choose a sign-in method

| Command | Behavior |
| --- | --- |
| `coder login` | Continue with ChatGPT in the browser. Reuse the issued client ID on later sign-ins with the same issuer. |
| `coder login codex` | Use the active Codex ChatGPT sign-in, reuse a private login or create one. Select this connection for new Coder sessions. |
| `coder login codex --no-browser` | Use Codex device authorization if sign-in is needed. |
| `coder login codex --new-account` | Create or replace Coder's private Codex login without switching the standalone account. |
| `coder login --new-account` | Register another account and make it active. |
| `coder login --no-browser --port 1455` | Print the browser link and listen on IPv4 loopback. A busy port falls back to an available one. |
| `coder login antigravity` | Sign in with Google through the official `agy` CLI. Choose a model in `/model` or Alt+P. |
| `coder logout antigravity` | Remove the picker link only. Sign out of Google in `agy` itself. |
| `coder login openai` | Save an OpenAI key from hidden input or the first line of stdin. |
| `coder login anthropic --default` | Save an Anthropic key and select Anthropic for new tasks. |
| `coder login --key-env GATEWAY_KEY` | Save a key for a named environment variable. |
| `coder status` | Show the active account, key sources and provider, without displaying secrets. |
| `coder models` | Ask the selected provider for its visible models, when supported. |
| `coder logout` | Disconnect the Codex link if that profile is selected. Otherwise perform `coder logout chatgpt`. |
| `coder logout codex` | Remove Coder's link. Leave the Codex session and other credentials intact. |
| `coder logout codex-local` | Delete only Coder's private Codex credential file and disconnect it if active. A shared Codex link stays active. |
| `coder logout chatgpt` | Attempt to revoke Coder's direct ChatGPT token, clear local tokens, and retain the registration. |
| `coder logout openai` | Remove the saved key. An environment key still applies. |

## Find your settings and credentials

Coder stores credentials, settings and sessions in `~/.coder` by default.
It creates that directory even if `~/.freehand` already exists. Existing
Freehand credentials and sessions stay in their original location. Sign in
with `coder login` to set up a separate account in the new home.
To select a specific directory, set `CODER_HOME` before starting Coder.

```sh
export CODER_HOME="$HOME/.coder"
```

Coder accepts `FREEHAND_AUTH_BASE` and `FREEHAND_COPILOT_PYTHON` as fallbacks
for the corresponding `CODER_*` variables. Bash commands receive `CODER_HOME`
and both `CODER_SESSION` and `FREEHAND_SESSION`. Trusted projects can keep
using `.freehand/skills` and `.freehand/commands`. Matching entries in `.coder`
take precedence in the same directory.

The home directory uses mode 0700. The CLI writes `auth.json`
and `host_id` atomically with mode 0600. Credentials are stored in plaintext.
`config.json` holds provider settings and connection profiles.

## Direct ChatGPT and SSH

For direct ChatGPT SSH sign-in, use the port in the forwarding instructions that Coder
prints after opening its listener. This may differ from the requested
port when that port was busy or you specified `--port 0`.

Direct ChatGPT sign-in uses a loopback callback, PKCE, state, and nonce. The CLI checks
ID token claims on the response received directly from the issuer. It refreshes
within five minutes of expiry and retries once after HTTP 401. Refreshes share
an interprocess lock. A terminal grant error clears the tokens. A transient
failure leaves them available for retry. Switching accounts or removing
a saved key during a retry stops the pending request. If the configured
issuer differs from the saved issuer, sign in again. An explicit loss of
the plan scope also stops inference, even if refresh returned a new token.

## Choose which credential to send

In automatic mode a ChatGPT plan grant takes precedence at OpenAI's Responses endpoint unless another available key variable is named.
Environment values override saved keys of the same name. A custom endpoint gets no implicit OpenAI or Anthropic key.
Changing `--api-base` releases any key name or sign-in mode inherited from the previous address. Name the key explicitly with `--api-key-env`.
A named key is required on every attempt, including after resume. If you rotate it during a [Chat retry](models.md#chat-completions-and-output-limits), check `coder status` before resubmitting.
Use `--auth none` for intentionally anonymous access. Forcing
`--auth chatgpt` sends the plan token to the configured Responses endpoint.

```sh
coder --provider openai-chat --api-base http://127.0.0.1:8080/v1 \
  --api-key-env GATEWAY_KEY --model local-model -p "Say hello"
```

## Azure and Bedrock

The [service catalog](../src/services.json) lists the supported key presets,
regional templates and model defaults. For example, use `login azure --resource
my-resource --deployment my-deployment` or `login bedrock --region us-east-1`.
An explicit deployment change updates the selected Azure profile for new
sessions. Rotating just the key keeps its model. The commands `coder check
azure` and `coder check azure-claude` reuse the selected deployment only
when the API, resource and key setting match. Select a key explicitly with
`--api-key-env` after changing the regional endpoint. Coder checks for the
configured service key before sending a prompt to an Azure or Bedrock
preset. Custom endpoints can still accept anonymous requests.
Use `--model` and `--effort` to set the initial session preferences without
changing your home defaults.

## Google Antigravity

Install the official [Antigravity CLI](https://antigravity.google/docs/cli/) and put
`agy` on your PATH. In an interactive terminal, run `coder login antigravity`
or use `/login antigravity` in Coder. Google handles the browser sign-in via
`agy acp --login`. Choose the Google account with your AI Pro subscription.
Google determines which models and quotas are available. This is different from
`/login gemini` (API key) and `/login vertex` (Google Cloud).

Coder asks [the ACP runtime](https://antigravity.google/docs/ide/extensions/acp/)
for model IDs in an empty temporary folder. It stores only those IDs in
`antigravity.json` under the Coder home, not OAuth tokens. Run the login command
again to refresh the list after an account or model change. Signing in does not
change your default provider. Select a model with `/model` or Alt+P and confirm
before granting the agent access to the current folder. Only use a trusted folder:
`agy` can run tools and hooks under its own settings. Coder defaults to **Deny**
for ACP permission requests and offers only one-time approval.

## Google Vertex AI

Vertex AI support is included in the default build. Use
`coder login vertex --project my-project` for Gemini or
`coder login vertex-claude --project my-project` for Claude.
You can also supply the project through `GOOGLE_CLOUD_PROJECT`,
`CLOUDSDK_CORE_PROJECT` or `GCLOUD_PROJECT`. Coder saves the provider
settings and leaves credentials with Google.

To configure local Application Default Credentials, use
`gcloud auth application-default login`. An explicit
`GOOGLE_APPLICATION_CREDENTIALS` file takes precedence over
`CLOUDSDK_CONFIG/application_default_credentials.json` and the
default `~/.config/gcloud/application_default_credentials.json`.
`coder status` checks file availability. The first model request verifies
the credentials. Enter a model ID directly with `--model` or `/model`.
The Vertex routes do not provide model listing here.

## GitHub Copilot

GitHub Copilot uses the separately installed `freehand-ai[copilot]` SDK
adapter. Set `CODER_COPILOT_PYTHON` to that environment's Python executable.
`coder login copilot` asks for permission to store the sign-in under
`copilot-sdk/` before starting device authorization. For noninteractive use,
`--allow-plaintext` supplies that consent. Use the official endpoint and
automatic authentication. Omit `gateway`, `request_extra` and
`max_output_tokens` for this provider.

During a conversation Coder reuses the SDK process across tool calls
and follow-ups. Each call imports the current editable transcript into
a fresh SDK session. Coder streams text and reasoning summaries and
runs permitted tools only after the adapter returns a result. Changing
the saved sign-in, interrupting a call or leaving the process idle for
one minute retires the worker. The next request starts a fresh one.

---

[Codex authentication in Coder](codex-auth.md) · [Models, gateways and request settings](models.md) · [Diagnose connections and inspect traces](diagnostics.md)
