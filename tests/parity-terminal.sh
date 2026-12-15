#!/bin/sh
# Both executables run in real pseudo-terminals with temporary homes.
set -eu
work=$(mktemp -d "${TMPDIR:-/tmp}/coder-terminal.XXXXXX")
trap 'rm -rf "$work"' EXIT
mkdir "$work/home"
cp -R external/FreeHand-main/src "$work/"
cp -R external/FreeHand-main/tests "$work/"
cp tests/terminal_editing.py "$work/tests/test_editing.py"
cp tests/terminal_queue.py "$work/tests/test_queue.py"
cp tests/terminal_notifications.py "$work/tests/test_notifications.py"
cp tests/linux_image_paths.py "$work/tests/"
binary=$(cd "${CARGO_TARGET_DIR:-target}/debug" && pwd)/coder
test -x "$binary"
export UV_CACHE_DIR="$PWD/target/uv-cache"
cd "$work"
uv venv -q --python 3.13 venv
uv pip install -q --python venv/bin/python pytest rich prompt_toolkit
if [ "$(uname -s)" = Linux ]; then
    CODER_BIN="$binary" PYTHONDONTWRITEBYTECODE=1 venv/bin/python tests/linux_image_paths.py
fi
sed -e 's/sys.executable, "-m", "freehand", \*args/os.environ["CODER_BIN"], "--allow-bash", *args/' \
    -e '/^def environment(/,$d' tests/pty_driver.py >tests/pty_coder.py
cat >>tests/pty_coder.py <<'PY'
def environment(home, state, **extra):
    import pty_driver
    return pty_driver.environment(home, state, CODER_HOME=str(state), **extra)
PY
sed -e 's/from pty_driver import/from pty_coder import/' -e 's/Set up Freehand/Set up Coder/' \
    tests/test_fullscreen.py >tests/test_coder_fullscreen.py
sed 's/from pty_driver import/from pty_coder import/' \
    tests/test_terminal_theme.py >tests/test_coder_terminal_theme.py
sed "s/from pty_driver import/from pty_coder import/" tests/test_editing.py >tests/test_coder_editing.py
sed "s/from pty_driver import/from pty_coder import/" tests/test_queue.py >tests/test_coder_queue.py
for prefix in '' coder_; do
    env -i HOME="$work/home" TMPDIR="$work" PATH="$work/venv/bin:/opt/homebrew/bin:/usr/local/bin:/usr/bin:/bin" \
        CODER_BIN="$binary" PYTHONPATH="$work/src:$work/tests" PYTHONDONTWRITEBYTECODE=1 \
        venv/bin/python -m pytest --tb=short -q "tests/test_${prefix}fullscreen.py" \
        "tests/test_${prefix}editing.py" \
        "tests/test_${prefix}queue.py" \
        "tests/test_${prefix}terminal_theme.py::test_fullscreen_cli_follows_or_rechecks_background_and_restores_terminal" \
        "tests/test_${prefix}terminal_theme.py::test_explicit_theme_at_startup_never_subscribes" \
        -k 'not the_first_word_that_is_no_command'
done
env -i HOME="$work/home" TMPDIR="$work" PATH="$work/venv/bin:/opt/homebrew/bin:/usr/local/bin:/usr/bin:/bin" \
    CODER_BIN="$binary" PYTHONPATH="$work/src:$work/tests" PYTHONDONTWRITEBYTECODE=1 \
    venv/bin/python -m pytest --tb=short -q tests/test_notifications.py
