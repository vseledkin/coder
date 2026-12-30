.PHONY: help build install licenses dist login login-openai status models logout logout-openai hello run run-openai agent trust untrust test check
.PHONY: chat chat-agent continue continue-agent resume resume-agent sessions stats skills mcp worktrees parity prove check-serial check-system check-lint proof-index coverage-matrix check-docs
.PHONY: benchmark benchmark-sigil-full benchmark-sigil-overhead lean-verify-model lean-verify-implementation-conform-to-model

.PHONY: mbx-doctor mbx-stats mbx-benchmark
.PHONY: check-voice check-voice-metal check-voice-cuda check-voice-vulkan

# Development always uses the adapter, including shells without the Cargo shim.
# Do not export the adapter as CARGO: MBX needs to resolve the actual toolchain.
MBX_CARGO := ./scripts/mbx-cargo
CODER = $(MBX_CARGO) run --quiet --locked --
DEV_GOALS = scope scope-live benchmark-scope build test benchmark benchmark-sigil-full benchmark-sigil-overhead check check-lint check-docs check-guides mbx-benchmark parity parity-neovim parity-neovim-coder \
	check-voice check-voice-metal check-voice-cuda check-voice-vulkan \
	parity-copilot parity-runtime parity-terminal parity-cli parity-acp parity-harbor \
	test-harbor-adapter prove-harbor-native prove-harbor login status models logout trust \
	untrust sessions stats skills mcp login-openai logout-openai hello run run-openai \
	agent chat chat-agent continue continue-agent resume resume-agent worktrees
$(DEV_GOALS): export CARGO_TARGET_DIR ?= $(CURDIR)/target/mbx/dev

# Packaging and installation must not consume the shared development cache.
CARGO ?= cargo
install install-voice install-scope licenses dist: export MBX_DISABLE := 1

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
		'  make install-scope  Install just the Coder Scope desktop viewer' \
		'  make scope-live     Watch two tool-free interpreter fixtures in Scope' \
		'  make scope          Open the native offline Sigil viewer' \
		'  make build          Build the CLI with MBX' \
		'  make install        Install coder, coder-voice and coder-scope with Cargo' \
		'  make install-voice  Install just the speech helper (Metal on macOS)' \
		'  make licenses       Check license policy and generate dependency notices' \
		'  make dist           Build the native release archive with notices' \
		'  make test           Run the default test suite' \
		'  make benchmark-scope  Measure in-memory observation and CPU rendering' \
		'  make benchmark-sigil-full  Compare PROGRAM against pinned master and current Full offline' \
		'  make benchmark-sigil-overhead  Measure matched Full and scripted graph work offline' \
		'  make benchmark      Run offline Rust context benchmarks and check the repair grader' \
		'  make mbx-doctor     Check local Rust build acceleration' \
		'  make mbx-stats      Inspect the shared local compiler cache' \
		'  make mbx-benchmark  Compare fresh, cold, warm and parallel Rust builds' \
		'  make lean-verify-model  Check the Lean design and its proofs without Cargo' \
		'  make lean-verify-implementation-conform-to-model  Compare Coder with the Lean model' \
		'  make prove          Run the full Lean verification including conformance' \
		'  make check          Run formatting, Clippy, tests and Lean verification' \
		'  make coverage-matrix  Check coverage rows, owners and reviewed gaps' \
		'  make proof-index    Index Lean declarations by scope and source' \
		'  make -j2 check-docs  Check guide coverage, proof links and screenshots' \
		'  make -j2 check-system  Run Lean and Rust lint in parallel before conformance' \
		'  make check-serial   Serialize evidence producers and mutations' \
		'  make check-voice    Lint voice on CPU and, on macOS, Metal' \
		'  make check-voice-{metal,cuda,vulkan}  Lint one GPU backend with its SDK' \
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
	$(MBX_CARGO) build --locked

.PHONY: install-scope
install-scope:
	$(CARGO) install --path crates/coder-scope --locked

# Cargo installs one package per path, not the other workspace binaries.
.PHONY: install-voice
# Cargo does not track changes to the CMake project include of whisper-rs-sys.
# Keep old native archives out of installs, including upgrades on a warm tree.
install-voice:
	@set -eu; key=$$(cksum < voice/native/whisper.cmake | cut -d' ' -f1); \
	$(CARGO) install --path voice --target-dir "$${CARGO_TARGET_DIR:-target}/voice-$$key" --locked $(if $(filter Darwin,$(shell uname -s)),--features metal)

install: install-voice install-scope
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
	$(MBX_CARGO) test --locked reference_parity -- --ignored

test:
	$(MBX_CARGO) test --locked

# Keep historical replay opt-in: shallow clones need not contain the old commit.
PROGRAM ?= benchmarks/sigil/coder.sgl
benchmark-sigil-full benchmark-sigil-overhead: export SIGIL_PROGRAM := $(value PROGRAM)
benchmark-sigil-full: build
	@set -eu; master=$$(sh benchmarks/sigil/build-master.sh); \
	$(MBX_CARGO) run --quiet --locked --example sigil_full -- --coder "$$CARGO_TARGET_DIR/debug/coder" --master "$$master" --program "$$SIGIL_PROGRAM"

benchmark-sigil-overhead: build
	@set -eu; report=$$(mktemp "$$CARGO_TARGET_DIR/sigil-overhead.XXXXXXXX"); \
	$(MBX_CARGO) run --quiet --locked --example sigil_full -- --coder "$$CARGO_TARGET_DIR/debug/coder" --program "$$SIGIL_PROGRAM" --overhead-report "$$report"; \
	printf 'Full overhead report: %s\n' "$$report"

benchmark:
	$(MBX_CARGO) build --quiet --locked --bin coder
	$(MBX_CARGO) run --quiet --locked --example sigil_full -- --coder "$$CARGO_TARGET_DIR/debug/coder" --program benchmarks/sigil/coder.sgl
	$(MBX_CARGO) run --quiet --locked --example sigil_replay -- "$$CARGO_TARGET_DIR/debug/coder"
	$(MBX_CARGO) run --quiet --locked --example work_planner -- "$$CARGO_TARGET_DIR/debug/coder"
	$(MBX_CARGO) test --quiet --locked --bin coder agent::context_bench::marked_replay -- --exact
	$(MBX_CARGO) test --quiet --locked --example cache_replay
	$(MBX_CARGO) test --quiet --locked --example build_reuse
	CODER_TRAJECTORY_BINARY="$${CARGO_TARGET_DIR:-target}/debug/coder" $(MBX_CARGO) test --quiet --locked --example trajectory -- --include-ignored
	$(MBX_CARGO) run --quiet --locked --example trajectory -- tasks validate

.PHONY: scope scope-live benchmark-scope
benchmark-scope:
	$(MBX_CARGO) run --quiet --locked -p coder-observe --example scope_pressure
	$(MBX_CARGO) test --locked -p coder-scope --lib pressure::measure_frames -- --ignored --nocapture

scope-live:
	$(MBX_CARGO) run --locked -p coder-scope --example scope_live

scope:
	$(MBX_CARGO) run --locked -p coder-scope --example scope_examples

# Whisper's GPU features require different native SDKs. Check the CPU build
# separately, then the backend used by install-voice on this host.
VOICE_CLIPPY = $(MBX_CARGO) clippy --locked -p coder-voice --all-targets
check-voice:
	$(VOICE_CLIPPY) -- -D warnings
ifeq ($(shell uname -s),Darwin)
	$(MAKE) check-voice-metal
endif

check-voice-metal check-voice-cuda check-voice-vulkan:
	$(VOICE_CLIPPY) --features $(@:check-voice-%=%) -- -D warnings

check-lint:
	$(MBX_CARGO) fmt --all --check
	$(MBX_CARGO) clippy --workspace --exclude coder-voice --locked --all-targets --all-features -- -D warnings
	$(MAKE) check-voice

# Only the lint and model phases are independent. Never overlap writers
# to the Lake build tree or replay before collecting fresh observations.
check-system: lean-verify-model
check check-system: check-lint
	$(MAKE) prove

check-serial: export CODER_EVIDENCE_SERIAL := 1
check-serial: export CODER_VERIFY_JOBS := 1
check-serial: check

prove: lean-verify-implementation-conform-to-model

proof-index:
	@mkdir -p target/verification
	cd verification && lake build && CODER_PROOF_INDEX=../target/verification/proof-index.tsv lake env lean -DwarningAsError=true ProofIndex.lean
	python3 -B verification/coverage/attribution.py

coverage-matrix: proof-index
	python3 -B verification/coverage/matrix.py > target/verification/coverage.tsv
	python3 -B verification/coverage/probe.py
	python3 -B verification/coverage/identity.py --probe
	python3 -B verification/coverage/check_profiles.py --probe
	python3 -B verification/coverage/boundaries.py
	python3 -B verification/coverage/external.py --probe
	python3 -B verification/coverage/check_supplement.py --matrix target/verification/coverage.tsv --probe

.PHONY: check-guides
check-docs: proof-index check-guides
check-guides:
	$(MBX_CARGO) test --locked --bin coder --test cli -- terminal::tests::guides:: docs::

lean-verify-model:
	sh verification/check.sh model

lean-verify-implementation-conform-to-model:
	sh verification/check.sh implementation

.PHONY: parity-cli parity-acp parity-terminal parity-runtime parity-copilot parity-neovim parity-neovim-coder
parity-neovim:
	CODER_NEOVIM_REFERENCE=1 $(MBX_CARGO) test --locked --test neovim -- --include-ignored

parity-neovim-coder:
	$(MBX_CARGO) test --locked --test neovim -- --include-ignored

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

mbx-doctor:
	@./scripts/mbx-cargo doctor

mbx-stats:
	@./scripts/mbx-cargo stats
	@./scripts/mbx-cargo cache stats

mbx-benchmark:
	@$(MBX_CARGO) build --quiet --locked --example build_reuse
	@"$$CARGO_TARGET_DIR/debug/examples/build_reuse"
