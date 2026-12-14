#!/bin/sh
# The native SDK bundle is pinned by the SDK, with its own checksum verification.
set -eu
work=$(mktemp -d /tmp/coder-copilot.XXXXXX)
trap 'rm -rf "$work"' EXIT
mkdir "$work/home"
cp -R external/FreeHand-main/src external/FreeHand-main/tests "$work/"
cp tests/copilot_native.py "$work/tests/"
binary=${CODER_BIN:-"$(cd "${CARGO_TARGET_DIR:-target}/debug" && pwd)/coder"}
test -x "$binary"
export UV_CACHE_DIR="$PWD/target/uv-cache"
runtime="$PWD/target/copilot-contract-runtime"
cd "$work"
uv venv -q --python 3.13 venv
uv pip install -q --python venv/bin/python pytest rich prompt_toolkit microsoft-copilot-sdk==2.0.6
COPILOT_CLI_EXTRACT_DIR="$runtime" venv/bin/python -I -c '
from copilot._cli_download import get_cached_cli_path, download_cli
print(get_cached_cli_path() or download_cli())'
env -i HOME="$work/home" TMPDIR="$work" PATH="$work/venv/bin:/opt/homebrew/bin:/usr/local/bin:/usr/bin:/bin" \
    FREEHAND_TEST_COPILOT_RUNTIME="$runtime" CODER_BIN="$binary" \
    PYTHONPATH="$work/src:$work/tests" PYTHONDONTWRITEBYTECODE=1 \
    venv/bin/python -m pytest --tb=short -v tests/test_copilot_sdk_contract.py tests/copilot_native.py
