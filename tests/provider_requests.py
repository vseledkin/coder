"""Generate requests and decode replies with the copied Freehand runtime. No network calls."""

import json
from pathlib import Path
import shutil
import sys
import tempfile
from types import SimpleNamespace


def cases(providers):
    tools = [{"type": "function", "name": "bash", "description": "run",
              "parameters": {"type": "object", "properties": {"command": {"type": "string"}},
                             "required": ["command"]}}]
    prompt = "You are a test agent."
    sid = "00000000000040008000000000000001"
    variants = [
        (providers.CHAT, host, model)
        for host, model in [
            ("openrouter.ai", "anthropic/claude-opus-5-5"),
            ("api.deepseek.com", "deepseek-v4-pro"),
            ("api.moonshot.ai", "kimi-k3.1-pro"),
            ("api.moonshot.cn", "kimi-k2.5"),
            ("api.kimi.com", "kimi-k2.7"),
            ("api.z.ai", "glm-5.3"),
            ("open.bigmodel.cn", "glm-5.2"),
            ("dashscope.aliyuncs.com", "qwen3.8-max"),
            ("api.mistral.ai", "mistral-large-4"),
            ("api.mistral.ai", "mistral-medium-3"),
            ("api.mistral.ai", "deepseek-v4-1-flash-1017"),
            ("api.groq.com", "gpt-oss-120b"),
            ("generativelanguage.googleapis.com", "gemini-4-carbon"),
            ("generativelanguage.googleapis.com", "gemini-4-neon"),
            ("gateway.invalid", "gpt-6-astra"),
            ("gateway.invalid", "gemini-3-pro"),
            ("gateway.invalid", "deepseek-v4-1-flash-1017"),
            ("openrouter.ai", "minimax/minimax-m4"),
            ("proxy.invalid", "MiniMax-M4"),
            ("proxy.invalid", "MiniMax-M4.1"),
            ("proxy.invalid", "qwen5-max"),
            ("proxy.invalid", "glm-6"),
            ("proxy.invalid", "kimi-k4"),
            ("proxy.invalid", "deepseek-v5-pro"),
        ] + [(host, model) for host in ("api.minimax.io", "api.minimax.cn", "api.minimaxi.com")
             for model in ("MiniMax-M4", "MiniMax-M3.1-Flash", "MiniMax-M3")]
    ]
    variants += [(providers.RESPONSES, "api.openai.com", model)
                 for model in ("gpt-5.6-sol", "gpt-6-astra", "gw-gpt-6-astra", "gpt-7-astra")]
    variants += [(providers.ANTHROPIC, "api.anthropic.com", model)
                 for model in ("claude-opus-5-5", "claude-sonnet-5-5", "claude-fable-5-2",
                               "gw-claude-opus-5-5", "claude-haiku-4-5", "claude-opus-6")]
    for provider, host, model in variants:
        for effort in ("none", "off", "low", "medium", "high", "xhigh", "max"):
            for advanced in (False, True):
                cfg = dict(model=model, api_base="https://" + host + "/v1", provider=provider,
                           stream=not advanced, reasoning_effort=effort, send_reasoning="auto",
                           parallel_tool_calls=not advanced, prompt_cache_key=not advanced)
                if advanced:
                    cfg.update(max_output_tokens=321, service_tier="priority", accounts={"gw-": "team-a"},
                               reasoning_summary="auto", request_extra={"custom_field": "fixture"})
                history = [{"role": "user", "content": "start"}]
                if provider == providers.CHAT:
                    history.extend([
                        {"role": "assistant", "content": None, "reasoning_content": "previous",
                         "tool_calls": [{"id": "call-123456789", "type": "function",
                                         "function": {"name": "bash", "arguments": "{}"}}]},
                        {"role": "tool", "tool_call_id": "call-123456789", "content": "result"},
                        {"role": "user", "content": "next"},
                    ])
                    if advanced:
                        history[0]["content"] = [{"type": "input_text", "text": "start"},
                                                 {"type": "input_image", "image_url": "https://image.invalid/example.png", "detail": "low"}]
                        history[2]["content"] = [{"type": "text", "text": "result"}]
                elif provider == providers.RESPONSES:
                    history.extend([{"type": "reasoning", "id": "drop"},
                                    {"type": "reasoning", "id": "old", "encrypted_content": "encrypted"},
                                    {"type": "message", "id": "old", "role": "assistant", "content": "done"}])
                else:
                    history.extend([{"role": "system", "content": "constraint"},
                                    {"role": "assistant", "content": [{"type": "text", "text": "done"}]},
                                    {"role": "user", "content": "next"}])
                for active_tools in (tools, []):
                    agent = SimpleNamespace(cfg=cfg, prompt=prompt, items=history, tools=active_tools,
                                            meta={"session_id": sid})
                    for plan in ((False, True) if provider == providers.RESPONSES else (False,)):
                        if provider == providers.RESPONSES:
                            expected = providers.Responses().body(agent, plan)
                        elif provider == providers.CHAT:
                            expected = providers.Chat().body(agent)
                        else:
                            expected = providers.Anthropic().params(agent)
                            # The Python SDK supplies this field at the HTTP boundary.
                            expected["stream"] = cfg["stream"]
                        print(json.dumps(dict(cfg=cfg, prompt=prompt, items=history, tools=active_tools, id=sid,
                                              plan=plan, expected=expected)))


def replies(providers):
    args = {"command": "printf reply"}
    function = {"name": "bash", "arguments": json.dumps(args)}
    text = {"type": "text", "text": "Hello"}
    marker = {"type": "annotation", "text": "metadata"}
    partial = {"reason": "max_output_tokens"}
    response = {"type": "message", "content": [text, marker], "phase": "final_answer", "status": "completed"}
    encrypted = {"type": "reasoning", "id": "r", "encrypted_content": "secret", "summary": [], "extra": True}
    for index, items in enumerate([
        [response],
        [{"type": "reasoning", "summary": []}, encrypted, response],
        [{"type": "message", "role": "user", "id": "steer", "content": "please continue"}, response],
        [{"type": "function_call", "id": "f", "call_id": "x", **function, "extra": 42}],
        [{"type": "web_search_call", "id": "s", "status": "completed"}, response],
        [{"type": "message", "id": "m", "role": "assistant", "content": "a fragment"}],
    ]):
        data = dict(output=items, status="completed")
        if index == 5:
            data.update(status="incomplete", incomplete_details=partial)
        compare(providers.RESPONSES, providers.Responses(), index, data, data)

    call = {"id": "c", "type": "function", "function": function, "extra_content": {"google": {"thought_signature": "v"}}}
    for index, msg in enumerate([
        {"content": "simple"},
        {"role": "assistant", "content": [text, marker], "annotations": []},
        {"content": None, "tool_calls": [call], "reasoning": "old"},
        {"content": "answer", "reasoning": "old", "reasoning_content": "new",
         "reasoning_details": [{"type": "reasoning.encrypted", "data": "xyz"}]},
        {"content": "partial", "tool_calls": [], "refusal": None, "reasoning_details": None},
    ]):
        reason = "length" if index == 4 else ("tool_calls" if msg.get("tool_calls") else "stop")
        data = {"choices": [{"finish_reason": reason, "message": msg}]}
        api = providers.Chat()
        compare(providers.CHAT, api, index, data, api.from_json(data))

    tool = {"type": "tool_use", "name": "bash", "id": "one", "input": args}
    thought = {"type": "thinking", "thinking": "draft", "signature": "signed"}
    for index, (blocks, stop) in enumerate([
        ([text, marker], "end_turn"),
        ([thought, {"type": "redacted_thinking", "data": "opaque"}, {**text, "citations": None}], "end_turn"),
        ([thought, tool], "tool_use"),
        ([thought], "max_tokens"),
        ([tool], "max_tokens"),
        ([], "model_context_window_exceeded"),
    ]):
        data = dict(content=blocks, stop_reason=stop)
        decoded = dict(output=blocks, stop_reason=stop)
        if stop in ("max_tokens", "model_context_window_exceeded"):
            decoded["incomplete_details"] = {"reason": stop}
        compare(providers.ANTHROPIC, providers.Anthropic(), index, data, decoded)


def compare(provider, api, index, wire, decoded):
    for keep in (True, False):
        items, calls, text = api.digest(decoded, keep)
        parsed = [dict(id=c["call_id"], name=c["name"], args=json.loads(c["arguments"]),
                       incomplete=bool(c.get("invalid"))) for c in calls]
        expected = dict(items=items, text=text, calls=parsed, cutoff=decoded.get("incomplete_details"))
        print(json.dumps(dict(provider=provider, index=index, keep=keep, wire=wire, expected=expected)))


with tempfile.TemporaryDirectory() as temp:
    runtime = Path(temp) / "runtime"
    shutil.copytree("external/FreeHand-main/src/freehand/runtime", runtime,
                    ignore=shutil.ignore_patterns("__pycache__", "*.pyc"))
    sys.path.insert(0, str(runtime))
    import providers
    if sys.argv[1:] == ["replies"]:
        replies(providers)
    else:
        cases(providers)
