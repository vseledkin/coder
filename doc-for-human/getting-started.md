# Install Coder and send your first message

[All guides](README.md)

Use a recent stable Rust toolchain with Cargo and a native linker on macOS or Linux. Run `make` targets from the repository root. Once installed, `coder` works from any directory.

## Install the release binary

```sh
make install
coder
```

Cargo installs the release build at `~/.cargo/bin/coder` by default.
Coder starts a full-screen chat using `gpt-6.3-astra` with `high` reasoning
on OpenAI Responses unless your settings select another model. The default
home for settings and sessions is `~/.coder`.

On a first launch without credentials, the full-screen chat offers sign-in.
Choose ChatGPT, an API key, another provider or GitHub Copilot. To reuse
a Codex sign-in or create a private one, choose **Continue with ChatGPT (codex)**. Press Esc
to skip setup and use `/login` when ready. Paste keys only into the masked
field. Coder stores saved API keys in `~/.coder/auth.json` with mode `0600`.

## Verify your connection

Run `coder status` to inspect credential sources without sending a request.
Use `coder -p "Say hello"` for a short live test. The request counts toward
your provider usage. If the command is missing, check that `~/.cargo/bin`
is on `PATH`.

## Use a key or ChatGPT from the repository

To use an OpenAI API key from the command line, run these commands from the repository root.
When `make login-openai` asks for the key, paste it and press Enter.
The terminal hides the input.

```sh
make login-openai
make status
make run-openai PROMPT="Hello"
```

For ChatGPT sign-in, use `make login`. Run `make hello` to send a short
prompt with the default credentials, or `make run PROMPT="Your question"`
to supply your own. Run `make help` for all targets.

## Run a development build

You can also use Cargo directly.

```sh
cargo build --locked
./target/debug/coder login
./target/debug/coder status
./target/debug/coder -p "Explain Rust ownership in one paragraph."
```

## Common Make targets

```sh
make chat                      # direct questions
make chat-agent                # enable unsandboxed Bash
make sessions                  # list conversations in this directory
make continue                  # latest local conversation, tools off
make continue-agent            # latest local conversation with Bash
make resume ID=20261213-104215-abc  # substitute a unique prefix from make sessions
make stats                     # usage across sessions for the last seven days
```

---

[Sign in and manage credentials](authentication.md) · [Chat in the terminal](terminal.md) · [Diagnose connections and inspect traces](diagnostics.md)
