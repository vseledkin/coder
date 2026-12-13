.PHONY: help build install login login-openai status models logout logout-openai hello run run-openai agent trust untrust test check
.PHONY: chat chat-agent continue continue-agent resume resume-agent sessions stats skills mcp worktrees parity

CARGO ?= cargo
CODER = $(CARGO) run --quiet --locked --

# Pass the prompt as one literal argument, including quotes and dollar signs.
PROMPT ?= Hello
override PROMPT := $(value PROMPT)
export PROMPT
override ID := $(value ID)
export ID

help:
	@printf '%s\n' \
		'Coder' \
		'  make login-openai   Save an OpenAI API key using hidden input' \
		'  make login          Sign in with ChatGPT' \
		'  make status         Show credential sources' \
		'  make models         List available models' \
		'  make hello          Send Hello with the default credentials' \
		'  make run            Send PROMPT with the default credentials' \
		'  make run-openai     Send PROMPT using the OpenAI API key' \
		'  make agent          Send PROMPT with unsandboxed Bash enabled' \
		'  make chat           Start a conversation without tools' \
		'  make chat-agent     Start a conversation with unsandboxed Bash' \
		'  make continue       Continue the latest local conversation' \
		'  make continue-agent Continue with unsandboxed Bash' \
		'  make resume ID=...  Resume a session by ID or prefix' \
		'  make resume-agent ID=...  Resume with unsandboxed Bash' \
		'  make sessions       List conversations here' \
		'  make stats          Show usage for the last seven days' \
		'  make skills         List personal and trusted project skills' \
		'  make mcp            List configured MCP servers' \
		'  make worktrees      List linked Git checkouts' \
		'  make trust          Include project instructions in agent tasks' \
		'  make untrust        Skip project instructions in agent tasks' \
		'  make logout-openai  Remove the saved OpenAI key' \
		'  make logout         Sign out of ChatGPT' \
		'  make build          Build the CLI' \
		'  make install        Install the release binary with Cargo' \
		'  make test           Run the default test suite' \
		'  make check          Check formatting, lint and test all features' \
		'  make parity         Compare a local task with the Python reference' \
		'  make parity-acp     Run upstream ACP process tests against both CLIs' \
		'' \
		'  make run PROMPT="Explain Rust ownership"'

build:
	$(CARGO) build --locked

install:
	$(CARGO) install --path . --locked

login status models logout trust untrust sessions stats skills mcp:
	@$(CODER) $@

login-openai logout-openai:
	@$(CODER) $(@:-openai=) openai

hello run:
	@$(CODER) -p "$$PROMPT"

run-openai:
	@$(CODER) --provider openai-responses --auth api_key -p "$$PROMPT"

agent:
	@$(CODER) --allow-bash -p "$$PROMPT"

chat chat-agent:
	@$(CODER) $(if $(filter %-agent,$@),--allow-bash)

continue continue-agent:
	@$(CODER) -c $(if $(filter %-agent,$@),--allow-bash)

resume resume-agent:
	@test -n "$$ID" || { echo 'Supply ID=<session ID or prefix>' >&2; exit 2; }
	@$(CODER) --resume "$$ID" $(if $(filter %-agent,$@),--allow-bash)

worktrees:
	@$(CODER) worktree list

parity:
	$(CARGO) test --locked --test cli reference_parity -- --ignored

test:
	$(CARGO) test --locked

check:
	$(CARGO) fmt --check
	$(CARGO) clippy --locked --all-targets --all-features -- -D warnings
	$(CARGO) test --locked --all-features

.PHONY: parity-acp
parity-acp: build
	sh tests/parity-acp.sh
