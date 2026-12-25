# Install Coder and send your first message

[All guides](README.md)

## Install with Homebrew

Use the repository as a tap. The [formula](../Formula/coder-agent.rb) checks
the SHA-256 of the [prebuilt release](https://github.com/vseledkin/coder/releases)
for your platform. Rust and Cargo are not required.

```sh
brew tap vseledkin/coder https://github.com/vseledkin/coder.git
brew install vseledkin/coder/coder-agent
coder --version
```

The macOS binary is signed and notarized for Apple Silicon. Linux ARM64
and x86-64 require glibc 2.39 or newer (for example, Ubuntu 24.04).

Review the formula before accepting a Homebrew trust prompt. Use the full
formula name: Homebrew's `coder` is an unrelated application with the same
executable name. Don't force an overwrite. Run `type -a coder` to check
whether an older installation takes precedence on `PATH`.

To upgrade, run `brew update` and `brew upgrade vseledkin/coder/coder-agent`.

## Install from a checkout

Use Rust 1.100.1 with Cargo, a native linker, Make and CMake 3.19 or newer
on macOS or Linux. Linux also needs pkg-config and ALSA development headers
(`libasound2-dev` on Debian or `alsa-lib-devel` on Fedora). Run this
from the repository root:

```sh
make install
```

Cargo installs `coder` and `coder-voice` in `~/.cargo/bin/` by default.
If Homebrew also provides `coder`, run `~/.cargo/bin/coder` to use this build.
`make install-voice` installs just the [voice helper](voice.md).

## First launch

Run `coder` from any directory to start a full-screen chat. Coder uses
`gpt-6.3-astra` with `high` reasoning on OpenAI Responses unless your settings
select another model. The default home for settings and sessions is `~/.coder`.

On a first launch without credentials, the full-screen chat offers sign-in.
Choose ChatGPT, an API key, another provider or GitHub Copilot. To reuse
a Codex sign-in or create a private one, choose **Continue with ChatGPT (codex)**. Press Esc
to skip setup and use `/login` when ready. Paste keys only into the masked
field. Coder stores saved API keys in `~/.coder/auth.json` with mode `0600`.

## Verify your connection

Run `coder status` to inspect credential sources without sending a request.
Use `coder -p "Say hello"` for a short live test. The request counts toward
your provider usage. If the command is missing, check that your Homebrew
bin directory or `~/.cargo/bin` is on `PATH`.

## Use a key or ChatGPT from the repository

For development commands, [install MBX](build-acceleration.md) first. To use an OpenAI API key from the command line, run these commands from the repository root.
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

The development Make targets use [MBX](build-acceleration.md) by default.

```sh
make build
./target/mbx/dev/debug/coder login
./target/mbx/dev/debug/coder status
./target/mbx/dev/debug/coder -p "Explain Rust ownership in one paragraph."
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
