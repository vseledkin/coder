.PHONY: help build install licenses dist login login-openai status models logout logout-openai hello run run-openai agent trust untrust test check
.PHONY: chat chat-agent continue continue-agent resume resume-agent sessions stats skills mcp worktrees parity prove
.PHONY: benchmark lean-verify-model lean-verify-implementation-conform-to-model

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
		'  make licenses       Check license policy and generate dependency notices' \
		'  make dist           Build the native release archive with notices' \
		'  make test           Run the default test suite' \
		'  make benchmark      Run offline Rust context benchmarks and check the repair grader' \
		'  make lean-verify-model  Check the Lean design and its proofs without Cargo' \
		'  make lean-verify-implementation-conform-to-model  Compare Coder with the Lean model' \
		'  make prove          Run the full Lean verification including conformance' \
		'  make check          Run formatting, Clippy, tests and Lean verification' \
		'  make parity         Compare a local task with the Python reference' \
		'  make parity-terminal  Compare full-screen behavior in pseudo-terminals' \
		'  make parity-cli     Run upstream CLI cases against both programs' \
		'  make parity-runtime Compare standalone container task sessions' \
		'  make parity-copilot Compare native SDK calls with a local model' \
		'  make parity-acp     Run upstream ACP process tests against both CLIs' \
		'  make parity-neovim  Run ACP inside headless Neovim with CodeCompanion' \
		'  make parity-neovim-coder  Run the same check without Freehand or Python' \
		'  make test-harbor-adapter  Check the native adapter with a loopback provider' \
		'  make parity-harbor  Run non-root Linux trials with Harbor and Docker' \
		'  make prove-harbor   Run the Harbor trials and check their accounting in Lean' \
		'  make prove-harbor-native  Check the seven Harbor accounting cases locally with Lean' \
		'' \
		'  make run PROMPT="Explain Rust ownership"'

build:
	$(CARGO) build --locked

install:
	$(CARGO) install --path . --locked

licenses:
	CARGO="$(CARGO)" python3 scripts/dist.py

dist:
	CARGO="$(CARGO)" python3 scripts/dist.py --archive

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
	$(CARGO) test --locked reference_parity -- --ignored

test:
	$(CARGO) test --locked

benchmark:
	$(CARGO) build --quiet --locked --bin coder
	$(CARGO) test --quiet --locked --bin coder agent::context_bench::marked_replay -- --exact
	$(CARGO) test --quiet --locked --example cache_replay
	CODER_TRAJECTORY_BINARY="$${CARGO_TARGET_DIR:-target}/debug/coder" $(CARGO) test --quiet --locked --example trajectory -- --include-ignored
	$(CARGO) run --quiet --locked --example usage_repair -- check

check:
	$(CARGO) fmt --check
	$(CARGO) clippy --locked --all-targets --all-features -- -D warnings
	$(MAKE) prove

prove: lean-verify-implementation-conform-to-model

lean-verify-model:
	sh verification/check.sh model

lean-verify-implementation-conform-to-model:
	CARGO="$(CARGO)" sh verification/check.sh implementation

.PHONY: parity-cli parity-acp parity-terminal parity-runtime parity-copilot parity-neovim parity-neovim-coder
parity-neovim:
	CODER_NEOVIM_REFERENCE=1 $(CARGO) test --locked --test neovim -- --include-ignored

parity-neovim-coder:
	$(CARGO) test --locked --test neovim -- --include-ignored

parity-copilot: build
	sh tests/parity-copilot.sh

parity-runtime: build
	sh tests/parity-runtime.sh

parity-terminal: build
	sh tests/parity-terminal.sh

parity-cli: build
	sh tests/parity-cli.sh

parity-acp: build
	sh tests/parity-acp.sh

.PHONY: parity-harbor prove-harbor prove-harbor-native test-harbor-adapter
HARBOR_TEST_ENV = PYTHONDONTWRITEBYTECODE=1 HARBOR_TELEMETRY=0 LITELLM_LOCAL_MODEL_COST_MAP=True \
	CODER_TEST_BINARY="$${CARGO_TARGET_DIR:-target}/debug/coder"

test-harbor-adapter: build
	$(HARBOR_TEST_ENV) python3 tests/harbor_adapter.py -v

prove-harbor-native: test-harbor-adapter
	@set -eu; mkdir -p target/harbor-trials; \
		trials=$$(mktemp -d "$$PWD/target/harbor-trials/native.XXXXXXXX"); \
		echo "Native Harbor trials in $$trials"; \
		$(HARBOR_TEST_ENV) python3 tests/harbor_native.py "$$trials"; \
		sh verification/check-harbor.sh "$$trials/trials.json"

parity-harbor: test-harbor-adapter
	sh tests/parity-harbor.sh

prove-harbor: test-harbor-adapter
	sh tests/parity-harbor.sh --prove
