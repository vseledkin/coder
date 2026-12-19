# Coder security policy

## Report a vulnerability privately

Do not post exploit details, session files, tokens, private keys, shell logs or
personal information in issues, discussions, pull requests or CI artifacts.
Use [GitHub’s private reporting form](https://github.com/vseledkin/coder/security/advisories/new).
If you cannot access it, ask the maintainer to establish a private channel in
a public issue titled “Private security contact requested” with **no technical
details**. Wait for a verified private channel before disclosing the report.

Privately provide the affected version or commit, OS and architecture, impact,
and minimal reproduction with synthetic data. For a suspected compromised
release include the download URL and SHA-256. Stop using it, preserve evidence,
and revoke exposed credentials from a trusted device.

## Distribution and trust

Security fixes target current `master` and the latest stable release when
available. There is no long-term support guarantee for earlier releases.
Use only [official releases](https://github.com/vseledkin/coder/releases) or
build from reviewed source. CI artifacts and drafts are not releases.

With a recent GitHub CLI, set `TAG` and `ARCHIVE` to the published tag and
local download. Verify both **before extracting or running**:

```sh
gh release verify "$TAG" --repo vseledkin/coder
gh release verify-asset "$TAG" "$ARCHIVE" --repo vseledkin/coder
```

For Linux, also check the hosted build provenance against the full release
commit and protected tag:

```sh
gh attestation verify "$ARCHIVE" --repo vseledkin/coder \
  --signer-workflow vseledkin/coder/.github/workflows/release-build.yml \
  --source-ref "refs/tags/$TAG" --source-digest "$COMMIT" --deny-self-hosted-runners
```

On macOS leave quarantine intact. Check the executable's Developer ID against
the published identity and verify Gatekeeper approval. Do not bypass warnings.
A checksum downloaded alongside a binary alone does not authenticate its origin.

## Runtime boundaries

Treat repository instructions, model responses, hooks, extensions and MCP
servers as untrusted input. A shell or MCP server can run with your account's
permissions. Use isolation for unfamiliar code. `--no-bash` is not a sandbox.
Keep session content private; switching providers can send conversation history
to a different service. See [credentials](doc-for-human/authentication.md),
[session handling](doc-for-human/sessions.md) and [Bash access](doc-for-human/agents.md).
