#!/bin/sh
# Run the upstream stdio tests against both binaries without importing from external/.
set -eu
work=$(mktemp -d "${TMPDIR:-/tmp}/coder-acp.XXXXXX")
trap 'rm -rf "$work"' EXIT
mkdir "$work/home"
cp -R external/FreeHand-main/src "$work/"
cp -R external/FreeHand-main/tests "$work/"
cp tests/parity_home.py tests/mcp_interop.py tests/acp_client.py tests/acp_http.py "$work/tests/"
sed -e 's/sys.executable, "-m", "freehand", "acp"/os.environ["CODER_BIN"], "acp", "--allow-bash"/g' \
    -e 's/sys.executable, "-m", "freehand", "mcp"/os.environ["CODER_BIN"], "mcp"/g' \
    -e 's/session.own_command()/os.environ["CODER_BIN"]/g' \
    "$work/tests/test_acp.py" > "$work/tests/test_coder.py"
binary=$(cd "${CARGO_TARGET_DIR:-target}/debug" && pwd)/coder
cd "$work"
export UV_CACHE_DIR="${UV_CACHE_DIR:-$work/cache}"
uv venv --python 3.13 venv
uv pip install --python venv/bin/python pytest rich prompt_toolkit agent-client-protocol==1.1.0
# Exclude tests of Python internals. Only the process entry points differ.
env -i HOME="$work/home" TMPDIR="$work" PATH="$work/venv/bin:/opt/homebrew/bin:/usr/local/bin:/usr/bin:/bin" \
    CODER_BIN="$binary" PYTHONPATH="$work/src:$work/tests" PYTHONDONTWRITEBYTECODE=1 \
    venv/bin/python -m pytest -p parity_home --tb=short -v tests/test_acp.py tests/test_coder.py tests/acp_client.py tests/acp_http.py \
    -k 'not a_prompt_another and not a_sender_waiting and not retry_notice'

# The reference ships a second smoke test pinned to the older client API.
# Keep it isolated so both generations must load, interrupt and resume.
uv venv -q --python 3.13 legacy
uv pip install -q --python legacy/bin/python rich prompt_toolkit agent-client-protocol==0.8.1
sed -e 's/sys.executable, "-m", "freehand", "acp"/os.environ["CODER_BIN"], "acp", "--allow-bash"/g' \
    -e 's/env=env/env=dict(env, CODER_HOME=str(session.settings_path().parent))/g' \
    tests/acp_sdk_smoke.py > tests/coder_sdk_smoke.py
for smoke in acp_sdk_smoke coder_sdk_smoke; do
    echo "Running $smoke"
    env -i HOME="$work/home" TMPDIR="$work" PATH="$work/legacy/bin:/opt/homebrew/bin:/usr/local/bin:/usr/bin:/bin" \
        CODER_BIN="$binary" PYTHONPATH="$work/src:$work/tests" PYTHONDONTWRITEBYTECODE=1 \
        legacy/bin/python "tests/$smoke.py"
done
