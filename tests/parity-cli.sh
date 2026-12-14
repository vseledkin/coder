#!/bin/sh
# Run the same assertions against both CLIs, using upstream's fake services.
set -eu
work=$(mktemp -d /tmp/coder-cli.XXXXXX)
trap 'rm -rf "$work"' EXIT
mkdir "$work/home"
cp -R external/FreeHand-main/src "$work/"
cp -R external/FreeHand-main/tests "$work/"
cp tests/mcp_interop.py tests/export_interop.py tests/summary_interop.py tests/launch_interop.py "$work/tests/"
binary=$(cd "${CARGO_TARGET_DIR:-target}/debug" && pwd)/coder
test -x "$binary"
export UV_CACHE_DIR="$PWD/target/uv-cache"
cd "$work"
uv venv -q --python 3.13 venv
uv pip install -q --python venv/bin/python pytest rich prompt_toolkit markdown-it-py 'anthropic>=1.13,<2'
# Keep both implementations on home-local Unix sockets. The default pytest
# case name alone can exceed the platform's byte limit for a socket path.
sed -e '1i\
from pathlib import Path
' -e 's|home = tmp_path / "freehand-home"|home = Path(os.environ["TMPDIR"]) / hashlib.sha256(os.fsencode(tmp_path)).hexdigest()[:16]|' \
    tests/conftest.py > tests/short-home.py
mv tests/short-home.py tests/conftest.py
cat >tests/cli_bridge.py <<'PY'
import io, os, subprocess, sys

def export_markdown(saved):
    return subprocess.check_output(
        [os.environ["CODER_BIN"], "sessions", "export", saved.name],
        env=dict(os.environ, CODER_HOME=os.environ["FREEHAND_HOME"]), text=True, timeout=10)

def main(args):
    stdin = sys.stdin.read() if isinstance(sys.stdin, io.StringIO) else ""
    command = [os.environ["CODER_BIN"]]
    if "-p" in args:
        command += ["--allow-bash"]
    result = subprocess.run(command + args, capture_output=True, text=True, input=stdin,
                            timeout=20, env=dict(os.environ, CODER_HOME=os.environ["FREEHAND_HOME"]))
    sys.stdout.write(result.stdout)
    sys.stderr.write(result.stderr)
    if result.returncode == 2 and "Usage:" in result.stderr:
        raise SystemExit(result.returncode)
    return result.returncode
PY
for suite in azure bedrock setup trust mcp failures calltrace hardening ux_matrix interactive model_efforts mcp_persistent_crash providers interrupted_markdown_export; do
    # Keep all assertions. Adapt just the Python entry point and executable name.
    sed -e 's/cli\.main(/__import__("cli_bridge").main(/g' -e 's/freehand login/coder login/g' \
        -e 's/"Freehand" in doc_out/"Coder" in doc_out/g' \
        -e 's/session.export_markdown(saved)/__import__("cli_bridge").export_markdown(saved)/g' \
        "tests/test_$suite.py" > "tests/test_coder_$suite.py"
done
# Freehand's fixture prepares saved credentials and calculates the expected
# diagnostic. Replace just the subprocess launched by its command() helper.
sed 's/\[sys.executable, "-m", "freehand", "models"\]/[os.environ["CODER_BIN"], "models"]/' \
    tests/test_model_discovery.py > tests/test_coder_model_discovery.py
grep -Fq 'subprocess.run([os.environ["CODER_BIN"], "models"]' tests/test_coder_model_discovery.py
for prefix in '' coder_; do
    env -i HOME="$work/home" TMPDIR="$work" PATH="$work/venv/bin:/opt/homebrew/bin:/usr/local/bin:/usr/bin:/bin" \
        CODER_BIN="$binary" PYTHONPATH="$work/src:$work/tests" PYTHONDONTWRITEBYTECODE=1 \
        venv/bin/python -m pytest --tb=short -q "tests/test_${prefix}azure.py" "tests/test_${prefix}bedrock.py" \
        "tests/test_${prefix}setup.py" "tests/test_${prefix}trust.py" \
        "tests/test_${prefix}mcp.py" "tests/test_${prefix}failures.py" "tests/test_${prefix}calltrace.py" \
        "tests/test_${prefix}hardening.py" "tests/test_${prefix}ux_matrix.py" \
        "tests/test_${prefix}interactive.py" "tests/test_${prefix}model_efforts.py" \
        "tests/test_${prefix}mcp_persistent_crash.py" \
        "tests/test_${prefix}model_discovery.py" \
        "tests/test_${prefix}providers.py" "tests/test_${prefix}interrupted_markdown_export.py" \
        -k "api_and_cli_use_settings_safe_errors or cli_times_out_without_retrying_a_silent_service or \
            login_azure_names or claude_in_foundry_offers or login_bedrock_saves or the_region_comes_from or \
            no_key_is_saved_without_a_resource_name or markdown_export_closes_a_command or \
            models_catalog_sync_updates or service_presets_configure_chat_sessions or \
            skills_are_named_with_their_description or the_sandbox_flags_are_gone or \
            (gc_retention_starts and not web) or mcp_sanitizes_mime_extension or \
            persistent_server_timeout_and_closed_stdout or persistent_server_restarts_after_crashing or \
            normal_tool_error_keeps or persistent_server_restarts_after_child_exits or \
            mistral_medium_35_cli_rejects or undecided_folder_does_not_load or doctor_and_gc_run or doctor_redacts or \
            doctor_shows_a_malformed or gc_keeps_a_recent or trace_finds_headless or \
            print_mode_writes_the_summary or the_command_line_refuses_an_effort or settings_that_are_not_valid_json or settings_must_be_a_json_object or print_mode_without_credentials or \
            a_saved_api_key_signs or the_only_credential_decides or a_key_for_another_service or \
            print_mode_expands or print_mode_uses or print_mode_continues or print_mode_resume or \
            print_mode_reads or the_json_stream_opens or print_mode_in_an_undecided or \
            print_mode_in_a_folder or a_server_is_added or tools_are_listed_and_called or \
            a_server_that_does_not_start or headless_errors_go_to_stderr or \
            the_trace_command_lists or removing_a_session_removes"
done
env -i HOME="$work/home" TMPDIR="$work" PATH="$work/venv/bin:/opt/homebrew/bin:/usr/local/bin:/usr/bin:/bin" \
    CODER_BIN="$binary" PYTHONPATH="$work/src:$work/tests" PYTHONDONTWRITEBYTECODE=1 \
    venv/bin/python -m pytest --tb=short -q tests/mcp_interop.py tests/export_interop.py tests/summary_interop.py tests/launch_interop.py
