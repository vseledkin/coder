# Codex authentication in Coder

[All guides](README.md)

Choose **Continue with ChatGPT (codex)** or run `coder login codex`.
Coder keeps its own prompt, Responses client, tools, sessions and traces.
The [model picker](models.md#which-models-appear-in-the-picker) and
`coder --auth codex models` use the linked workspace's visible models.
The Codex service filters this list by client version. Coder identifies
itself as `coder` and sends a fixed Codex compatibility version
(`0.177.4`) only when listing models.

## Sign-in

```text
/login codex
  ├─ Shared ChatGPT grant available ─────────────────► SHARED
  ├─ No usable shared grant, private grant available ► PRIVATE
  ├─ Both missing ───────────────────────────────────► SIGNING IN
  └─ Unsupported or invalid credentials ─────────────► Keep previous state

coder login codex --new-account ─────────────────────► SIGNING IN
  ├─ Validated success ──────────────────────────────► PRIVATE
  └─ Failure or cancellation ────────────────────────► Keep previous state
```

A fresh sign-in uses the installed Codex CLI in a temporary home.
Use `--no-browser` for device authorization. An existing Codex API key
is never imported as a ChatGPT login. Use `--new-account` to create
a separate private login while keeping that key.

## Before a request

```text
PRIVATE   ~/.coder/codex/auth.json
  ├─ Shared user AND workspace match ───────────────► SHARED
  ├─ Shared absent, different or unavailable ───────► Stay PRIVATE
  └─ Selected identity missing or changed ───────────► Reconnect

SHARED    $CODEX_HOME/auth.json or keyring
  ├─ Same user and workspace ───────────────────────► Stay SHARED
  └─ Selected identity missing or changed ───────────► Reconnect
```

`CODEX_HOME` defaults to `~/.codex`. A shared login takes over on the next
credential request when its fingerprint matches. Coder retains the private
file. Losing a shared login stops the request until the matching session
returns or you explicitly reconnect. Run `coder login codex` to select
the current shared account, including a different workspace.

On an eligible HTTP 401, Coder rechecks the selected identity and token.
It reuses a rotated token or asks Codex to refresh once. The retry requires
a different token for the same identity.

## Disconnecting and cleanup

| Command | Private link | Shared link | Private file |
| --- | --- | --- | --- |
| `coder logout codex` | Disconnect | Disconnect | Keep |
| `coder logout codex-local` | Disconnect | Keep | Remove |

Neither command signs out standalone Codex. Check the selected source
and private file with `coder status`. A disconnected link stays disconnected
until explicit sign-in.

## Storage and refresh

Coder stores the account and workspace fingerprint and the source in
`~/.coder/auth.json`. It restricts the delegated bearer to the Responses
and model-list routes under `https://chatgpt.com/backend-api/codex`.
An ordinary valid file login can be used without starting Codex. Fresh
sign-in and refresh require the `codex` CLI on `PATH`. For keyring access,
managed authentication settings and token refresh, Coder asks the local
[Codex app server](https://learn.chatgpt.com/docs/app-server) over stdio
using its legacy `getAuthStatus` method. See OpenAI's
[authentication guide](https://learn.chatgpt.com/docs/auth) for storage
options and shared session behavior.

## Verification

The [Lean model](../verification/Coder/Login.lean) covers sign-in outcomes,
source selection and cleanup. The [CLI tests](../tests/cli/codex.rs)
compare 8 sign-in cases and 12 lifecycle cases with Lean. The remote
OAuth service and OS keyring are outside the model.

---

[Sign in and manage credentials](authentication.md) · [Read the context ruler](context.md) · [Diagnose connections and inspect traces](diagnostics.md)
