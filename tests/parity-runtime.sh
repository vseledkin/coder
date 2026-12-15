#!/bin/sh
# Compare standalone task directories, with the same provider fixtures and assertions.
set -eu
work=$(mktemp -d /tmp/coder-runtime.XXXXXX)
trap 'rm -rf "$work"' EXIT
mkdir "$work/home"
cp -R external/FreeHand-main/src external/FreeHand-main/tests "$work/"
cp tests/parity_home.py tests/task_bridge.py tests/private_images.py "$work/tests/"
cp tests/retry_interop.py "$work/tests/test_retry_interop.py"
cp tests/shell_interop.py "$work/tests/test_shell_interop.py"
binary=$(cd "${CARGO_TARGET_DIR:-target}/debug" && pwd)/coder
test -x "$binary"
export UV_CACHE_DIR="$PWD/target/uv-cache"
cd "$work"
uv venv -q --python 3.13 venv
uv pip install -q --python venv/bin/python pytest rich prompt_toolkit 'anthropic[vertex]>=1.13,<2'
suites="calltrace transport runtime providers azure bedrock empty_replies context_window chat_images anthropic_images upstream_faults stream_stall service_tier trust failures vertex image_recovery provider_http hardening retry_interop shell_interop"
for suite in $suites; do
    if [ "$suite" = provider_http ]; then
        # Keep the gateway and its header assertions intact. Use Coder's
        # running version and replace both Python entry points.
        sed -E -e '/result = subprocess.run\(\[sys.executable, "-I", str\(h/,/timeout=20\)/c\
            result = __import__("task_bridge").run_runner(h)
' -e 's/runtime.Agent\(h\)/__import__("task_bridge").Agent(h)/g' \
            -e 's/f"freehand\/\{__version__\}"/"coder\/" + __import__("task_bridge").VERSION/g' \
            "tests/test_provider_http.py" > "tests/test_coder_provider_http.py"
        continue
    fi
    if [ "$suite" = hardening ]; then
        # Python owns the competing session lock. Coder must respect it.
        sed -e '/^def test_pre_and_post_bash_hooks_block_and_record/,/^def test_a_pre_bash_hook/s/runtime.Agent(h)/__import__("task_bridge").Agent(h)/' \
            -e 's/runtime.main()/__import__("task_bridge").run_runner(h).returncode/g' \
            -e 's/"JSONDecodeError" in/"is not valid JSON" in/' \
            tests/test_hardening.py > tests/test_coder_hardening.py
        continue
    fi
    if [ "$suite" = vertex ]; then
        sed -E -e 's/rt[.]Agent[(]h[)]/__import__("task_bridge").Agent(h)/g' \
            -e 's/return cli[.]main[(].*$/return __import__("task_bridge").login(*args)/' \
            -e '/^def test_(gemini|claude)_on_vertex/s/tmp_path, monkeypatch/tmp_path, monkeypatch, request/' \
            -e 's/run_with_tokens[(]rt, monkeypatch, \[/__import__("task_bridge").vertex_fixture(tmp_path, monkeypatch, request, srv, [/' \
            "tests/test_vertex.py" > "tests/test_coder_vertex.py"
        continue
    fi
    # The interrupted-call fixture monkeypatches the first Python worker
    # to crash. Only the second worker, which recovers the task, is Coder.
    sed -E -e '/^def test_a_tool_call_left_without_a_result_is_repaired_on_resume/,/^def / {
            /agent = mod\.Agent\(h\)/b
        }' \
        -e 's/(load_runtime\(h2?\)|mod|fast\(h\)|quick\(load_runtime\(h\)\))\.Agent\(/__import__("task_bridge").Agent(/g' \
        -e 's/monkeypatch.setattr\(mod\._auth\.Store, "access_token", lambda self, force=False: "fixture-plan-token"\)/__import__("task_bridge").plan_fixture()/g' \
        -e '/^def test_unhandled_runtime_error_is_recorded_as_stopped/,/^def / {
            s/run_runner\(h, timeout=10\)/run_runner(h)/
            s/"TypeError" in/"Invalid max_turns" in/
        }' \
        -e 's/load_runtime\(task\)\.Agent\(task\)/__import__("task_bridge").Agent(task)/g' \
        -e 's/run_runner\(h\)/__import__("task_bridge").run_runner(h)/g' \
        -e 's/freehand login/coder login/g' \
        -e 's/freehand\.__version__/__import__("task_bridge").VERSION/g' \
        "tests/test_$suite.py" > "tests/test_coder_$suite.py"
done
# The original fixture requires sending file:///tmp/diagnostic-image.png.
# Run that contract unchanged against Freehand. Both implementations also
# face the same rejection with an HTTPS URL and every original assertion.
# Check Coder's local-file behavior independently in private_images.py.
for prefix in '' coder_; do
    source="tests/test_${prefix}image_recovery.py"
    grep -Fq 'bad_url = "file:///tmp/diagnostic-image.png"' "$source"
    sed 's|bad_url = "file:///tmp/diagnostic-image.png"|bad_url = "https://example.invalid/diagnostic-image.png"|' \
        "$source" > "tests/test_${prefix}remote_recovery.py"
done
for prefix in '' coder_; do
    set --
    if [ -n "$prefix" ]; then
        set -- -p task_bridge tests/private_images.py
    else
        set -- tests/test_image_recovery.py
    fi
    for suite in $suites; do
        if [ "$suite" = image_recovery ]; then suite=remote_recovery; fi
        set -- "$@" "tests/test_${prefix}$suite.py"
    done
    env -i HOME="$work/home" TMPDIR="$work" PATH="$work/venv/bin:/opt/homebrew/bin:/usr/local/bin:/usr/bin:/bin" \
        CODER_BIN="$binary" PYTHONPATH="$work/src:$work/tests" PYTHONDONTWRITEBYTECODE=1 \
        venv/bin/python -m pytest -p parity_home --tb=short -q "$@" \
        -k "shell_interop or reply_retry_decisions or unhandled_runtime_error_is_recorded or requests_are_rebuilt_exactly or private_image_uri or streamed_image_rejection or provider_http_user_agent_passes or pre_and_post_bash_hooks_block or \
            main_leaves_a_busy_session or main_does_not_truncate or \
            login_vertex or gemini_on_vertex or claude_on_vertex or \
            tier_reaches_the_wire or rejected_tier_does_not_retry or a_websocket_that_only_pings or \
            commands_run_with_the_persons_permissions or without_a_wait_budget_http_errors or \
            strict_gateway_accepts or rejected_image_data or 422_content_schema or 422_missing_tool_call or \
            422_recovery or schema_error_naming or image_rejection_is_stripped or recovery_does_not_loop or \
            context_suffix_edit or invalid_transcript_json or api_rejected_transcript_edit or \
            max_turns_resets_for_each or a_tool_that_raises or image_rejected_by_the_api or \
            a_tool_call_left_without_a_result_is_repaired_on_resume or \
            anthropic_session_stuck or anthropic_result_added or a_refusal_ends or anthropic_without_a_key or \
            the_model_sees_the_window or benchmark_sessions_without_a_window or an_overflow_ends or apple_fm_overflow or \
            empty_reply_after_a_tool or three_empty_replies or another_tool_resets or explicit_refusals or \
            a_claude_stream_cut or responses_200_bodies or chat_json_replies_that_are_not or \
            azure_openai_gets or claude_in_foundry_gets or claude_on_bedrock_gets or gpt_oss_on_bedrock_gets or \
            chatgpt_sign_in_forces or api_key_is_used_when_auto or 401_refreshes or signed_out_run_stops or \
            a_stream_of_only_keepalives or a_slow_reply_between_keepalives or \
            loop_runs_bash or max_turns_limits_each or prompt_names_the_real or gateway_model_names_get or \
            accounts_pin_the_gateway or api_key_is_sent_only or unknown_model_shows or bash_timeout_kills or \
            the_model_views_an_image or a_reply_without_a_tool or a_reply_cut_off or view_image_is_no_longer or \
            anthropic_loop_sends or rejected_effort_preserves or a_rejected_thinking or overloaded_and_rate_limited or \
            a_tool_call_cut_off or a_refusal_stops or anthropic_parallel_tool_results or chat_loop_streams or \
            chat_service_that_ignores or fills_missing_field or gemini_thought_signature or openrouter_reasoning_details or \
            requests_stream_and_share or stream_off_and_cache or usage_limit_stops or failure_inside_the_stream or \
            a_stream_that_ends_early or a_stream_without_content_type or an_unreadable_response"
done
