"""Compare requests, replies and prices with the copied runtime, entirely offline."""

import json
import os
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
            ("api.deepseek.com", "deepseek-v4-1-flash-1017"),
            ("openrouter.ai", "deepseek-v4-1-flash-1017"),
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
             for model in ("MiniMax-M4", "vendor/MiniMax-M4@pool", "MiniMax-M3.1-Flash", "MiniMax-M3")]
    ]
    variants += [(providers.RESPONSES, "api.openai.com", model)
                 for model in ("gpt-5.6-sol", "gpt-6-astra", "gw-gpt-6-astra", "gpt-7-astra")]
    variants += [(providers.ANTHROPIC, "api.anthropic.com", model)
                 for model in ("claude-opus-5-5", "claude-sonnet-5-5", "claude-fable-5-2",
                               "gw-claude-opus-5-5", "claude-haiku-4-5", "claude-opus-6")]
    # In addition to the ordinary and advanced bodies, compare the explicit
    # effort overrides in Freehand's provider conformance cases.
    overrides = {
        ("api.minimax.io", "MiniMax-M4"): "low",
        ("api.mistral.ai", "deepseek-v4-1-flash-1017"): "high",
        ("dashscope.aliyuncs.com", "qwen3.8-max"): "low",
    }
    for provider, host, model in variants:
        efforts = ["none", "off", "low", "medium", "high", "xhigh", "max"]
        if provider == providers.CHAT:
            efforts.append(None)
        profiles = [(False, None), (True, None)]
        if (host, model) in overrides:
            profiles.append((False, overrides[host, model]))
        for effort in efforts:
            for advanced, override in profiles:
                cfg = dict(model=model, api_base="https://" + host + "/v1", provider=provider,
                           stream=not advanced, reasoning_effort=effort, send_reasoning="auto",
                           parallel_tool_calls=not advanced, prompt_cache_key=not advanced)
                if advanced:
                    cfg.update(max_output_tokens=321, service_tier="priority", accounts={"gw-": "team-a"},
                               reasoning_summary="auto", request_extra={"custom_field": "fixture"})
                if override:
                    cfg["request_extra"] = {"reasoning_effort": override}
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


def pricing(agent, root):
    """Calculate expected totals and individual journal amounts in the real runtime."""
    cache = {"models": {
        "gpt-6-astra": {"pricing": {"input": 4.0, "output": 9.0}},
        "unlisted": {"pricing": {"input": 0.0005, "output": 0.0008}},
        "claude-custom": {"pricing": {"input": 0.0004, "output": 0.0001}},
    }}
    (agent._auth.home() / "models.json").write_text(json.dumps(cache))

    def compare_steps(name, inputs, rates=None, quote=None, chat=False):
        instance = agent.Agent(root / "session")
        instance.cfg.update(model=name, pricing_per_token=rates)
        entries = []
        instance.journal = lambda kind, **fields: entries.append(fields)
        steps = []
        for count in inputs:
            usage = {"input_tokens": count, "output_tokens": 19,
                     "input_tokens_details": {"cached_tokens": 61, "cache_write_tokens": 11}}
            if quote is not None:
                usage["cost_usd"] = quote
            if chat:
                usage = {"prompt_tokens": 10, "completion_tokens": 1, "prompt_cache_hit_tokens": 5,
                         "prompt_tokens_details": {"cached_tokens": count}}
            instance.account({"usage": providers.Chat.usage(usage) if chat else usage})
            steps.append(dict(usage=usage, charge=entries[-1]["cost_usd"], total=instance.meta["cost_usd"],
                              known=instance.meta["cost_known"]))
        print(json.dumps(dict(model=name, pricing_per_token=rates, steps=steps, cache=cache)))

    for name, rate in agent.PRICING.items():
        threshold = rate.get("long_above", agent.LONG_CONTEXT_ABOVE)
        compare_steps(name, [100, threshold, threshold + 1])
        compare_steps("gateway/team-" + name + ":latest@pool", [3456], quote=1.45)
    compare_steps("gpt-6-astra", [3821], rates={"input": 0.004, "output": 0.001}, quote=1.1)
    compare_steps("org/Unlisted:trial@pool", [123], quote=0.67)
    compare_steps("global.anthropic.claude-custom:0", [234], quote=0.67)
    compare_steps("unknown", [123], quote=0.01234567)
    compare_steps("unknown", [123])
    compare_steps("gateway", [0, 3], rates={"input": 0.01, "cached_input": 0.001, "output": 0.01}, chat=True)


with tempfile.TemporaryDirectory() as temp:
    os.environ["FREEHAND_HOME"] = str(Path(temp) / "home")
    runtime = Path(temp) / "runtime"
    shutil.copytree("external/FreeHand-main/src/freehand/runtime", runtime,
                    ignore=shutil.ignore_patterns("__pycache__", "*.pyc"))
    sys.path.insert(0, str(runtime))
    import providers
    if sys.argv[1:] == ["catalog"]:
        # The session API resolves built-in overrides before its offline snapshot.
        package = Path(temp) / "freehand"
        package.mkdir()
        for name in ("__init__.py", "modelmetadata.py", "model-metadata.json", "session.py"):
            shutil.copyfile(Path("external/FreeHand-main/src/freehand") / name, package / name)
        shutil.copytree(runtime, package / "runtime")
        sys.path.insert(0, temp)
        from freehand import modelmetadata, session

        windows = {}
        for model in set(modelmetadata.bundled()) | set(session.CONTEXT_WINDOWS):
            windows[model] = session.context_window(model, cache={})
        for model in ("vendor/gpt-4o", "team/o3@pool", "openai/gpt-5@team",
                      "vendor/gpt-6-astra", "gw-claude-opus-5-5", "unlisted/unknown"):
            windows[model] = session.context_window(model, cache={})
        efforts = modelmetadata.bundled_efforts()
        routes = [[f"https://{host}", model,
                   modelmetadata.efforts([efforts], f"https://{host}", model)]
                  for host, models in efforts.items() for model in models]
        print(json.dumps(dict(models=modelmetadata.bundled(), windows=windows,
                              efforts=efforts, routes=routes), sort_keys=True))
    elif sys.argv[1:] == ["pricing"]:
        import agent
        pricing(agent, Path(temp))
    elif sys.argv[1:] == ["replies"]:
        replies(providers)
    else:
        cases(providers)
