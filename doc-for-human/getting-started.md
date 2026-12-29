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

The macOS release targets Apple Silicon. Linux ARM64
and x86-64 require glibc 2.39 or newer (for example, Ubuntu 24.04).

Review the formula before accepting a Homebrew trust prompt. Use the full
formula name: Homebrew's `coder` is an unrelated application with the same
executable name. Don't force an overwrite. Run `type -a coder` to check
whether an older installation takes precedence on `PATH`.

To upgrade, run `brew update` and `brew upgrade vseledkin/coder/coder-agent`.

Starting with 0.1.3 the same package includes [local dictation](voice.md).
Check that `coder --version` and `coder-voice --version` both show 0.1.3
after upgrading. Restart your terminals and run `/voice` to approve model
downloads. The 0.1.2 formula includes only the CLI.
See the [0.1.3 release notes](releases/0.1.3.md).

The experimental [Coder Scope desktop viewer](coder-scope.md) is available
only from source. Neither Homebrew nor the 0.1.3 release archives include it.

## Install from a checkout

Use Rust 1.100.1 with Cargo, a native linker, Make and CMake 3.19 or newer
on macOS or Linux. Linux also needs pkg-config and ALSA development headers
(`libasound2-dev` on Debian or `alsa-lib-devel` on Fedora). Run this
from the repository root:

```sh
make install
```

Cargo installs `coder`, `coder-voice` and `coder-scope` in `~/.cargo/bin/` by default.
If Homebrew also provides `coder`, run `~/.cargo/bin/coder` to use this build.
Use `make install-voice` for just the [voice helper](voice.md) or
`make install-scope` for just the [desktop viewer](coder-scope.md).

## Look up a command

`coder --version` shows which build is running. Use `coder --help` to see
commands and options, or `coder help sessions` to look up one command.
Neither starts a conversation. In chat, type `/help` instead.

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

---

[Sign in and manage credentials](authentication.md) · [Chat in the terminal](terminal.md) · [Diagnose connections and inspect traces](diagnostics.md)
