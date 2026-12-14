#!/bin/sh
# Run one pinned, headless editor with neither the user's plugins nor their credentials.
set -eu
work=$(mktemp -d /tmp/coder-neovim.XXXXXX)
trap 'rm -rf "$work"' EXIT
mkdir "$work/home"
cp -R external/FreeHand-main/src external/FreeHand-main/tests "$work/"
cp tests/acp_neovim.lua tests/acp_neovim.py tests/mcp_interop.py "$work/tests/"
binary=${CODER_BIN:-"$(cd "${CARGO_TARGET_DIR:-target}/debug" && pwd)/coder"}
test -x "$binary"
export UV_CACHE_DIR="${UV_CACHE_DIR:-$PWD/target/uv-cache}"
cd "$work"
uv venv -q --python 3.13 venv
uv pip install -q --python venv/bin/python pytest rich prompt_toolkit

# SHA-256 digests from the Neovim v0.12.1 release.
if [ -z "${NVIM_BIN:-}" ]; then
    case $(uname -s)-$(uname -m) in
        Darwin-arm64) platform=macos-arm64; digest=b77e01c5421ac1bac593eed5c2ea1b950439306dd4c32371ac2473792da9a9d5 ;;
        Darwin-x86_64) platform=macos-x86_64; digest=e59a5eafcdf824e2bf6a738e75f8f62ba4ff1b7f1c7daaec2d134aa46737907c ;;
        Linux-aarch64) platform=linux-arm64; digest=a3f8aa5590fd2ac930bcc5c9070b9ac1ec33461d262b6428874c5fc640f3f13c ;;
        Linux-x86_64) platform=linux-x86_64; digest=ab757a1fd9ad307d53d2df4045698906a7ca3993d92260dd8fe49108712d57d0 ;;
        *) echo 'Set NVIM_BIN to an absolute path to Neovim 0.12 or later.' >&2; exit 1 ;;
    esac
    curl -fsSL --retry 2 --max-time 120 -o editor.tar.gz \
        "https://github.com/neovim/neovim/releases/download/v0.12.1/nvim-$platform.tar.gz"
    venv/bin/python -I -c 'import hashlib,sys
with open("editor.tar.gz", "rb") as f:
    if hashlib.file_digest(f, "sha256").hexdigest() != sys.argv[1]:
        sys.exit("Neovim checksum mismatch")' "$digest"
    tar xzf editor.tar.gz
    NVIM_BIN="$work/nvim-$platform/bin/nvim"
fi

fetch_plugin() {
    git init -q "$1"
    git -C "$1" fetch -q --depth 1 "https://github.com/$2.git" "$3"
    git -C "$1" checkout -q --detach "$3"
}
fetch_plugin codecompanion olimorris/codecompanion.nvim bebdb352dff7d0f220c15fde45d02d51ecdf7f47
fetch_plugin plenary nvim-lua/plenary.nvim 74b06c6c75e4eeb3108ec01852001636d85a932b

env -i HOME="$work/home" TMPDIR="$work" PATH="$work/venv/bin:/opt/homebrew/bin:/usr/local/bin:/usr/bin:/bin" \
    NVIM_BIN="$NVIM_BIN" CODECOMPANION="$work/codecompanion" PLENARY="$work/plenary" \
    CODER_BIN="$binary" PYTHONPATH="$work/src:$work/tests" PYTHONDONTWRITEBYTECODE=1 \
    venv/bin/python -m pytest --tb=short -v tests/acp_neovim.py
