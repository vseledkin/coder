//! Capture native projected text, including incomplete and unprofitable histories.

// Rust guideline compliant 2026-08-12

use super::{ANTHROPIC, CHAT, RESPONSES, project, slot};
use serde_json::{Value, json};

fn pair(provider: &str, id: &str, command: &str, body: &str) -> [Value; 2] {
    let args = json!({"command":command});
    match provider {
        RESPONSES => [
            json!({"type":"function_call","name":"bash","call_id":id,"arguments":args.to_string()}),
            json!({"type":"function_call_output","call_id":id,"output":body}),
        ],
        CHAT => [
            json!({"role":"assistant","tool_calls":[{"id":id,"type":"function","function":{"name":"bash","arguments":args.to_string()}}]}),
            json!({"role":"tool","tool_call_id":id,"content":body}),
        ],
        ANTHROPIC => [
            json!({"role":"assistant","content":[{"type":"tool_use","name":"bash","id":id,"input":args}]}),
            json!({"role":"user","content":[{"type":"tool_result","tool_use_id":id,"content":body}]}),
        ],
        _ => unreachable!("Test requires a native provider"),
    }
}

fn observed(provider: &str, history: &[Value]) -> u8 {
    let (view, report) = project(provider, history);
    assert_eq!(view.len(), history.len());
    assert!(report.projected_tokens <= report.original_tokens);
    let path = slot(provider);
    let mut restored = view.clone();
    *restored[1].pointer_mut(path).unwrap() = history[1].pointer(path).unwrap().clone();
    assert_eq!(restored, history);
    let before = history[1].pointer(path).unwrap().as_str().unwrap();
    let after = view[1].pointer(path).unwrap().as_str().unwrap();
    assert_eq!(before.lines().last(), after.lines().last());
    if before == after {
        0
    } else if after.contains("[Core: duplicate") {
        1
    } else if after.contains("[Core: superseded") {
        2
    } else if after.contains("[Core: earlier failure") {
        3
    } else {
        assert!(
            after.contains("Cargo progress lines omitted")
                && after.contains("warning: retained")
                && !after.contains("Compiling")
        );
        4
    }
}

#[test]
fn native_results() {
    let success = format!(
        "{}warning: retained\n[exit 0, 1.2s]",
        "   Compiling example v1\n".repeat(20)
    );
    let failed = format!(
        "{}\n[exit 101, 0.4s]",
        "error: unresolved requirement\n".repeat(12)
    );
    let tiny = "ok\n[exit 0, 0.1s]";
    let mut rows = Vec::new();
    for provider in [RESPONSES, CHAT, ANTHROPIC] {
        let first = |s| pair(provider, "first", "cargo test", s);
        let done = json!({"role":"assistant","content":"finished"});
        let single = |s| {
            let mut items = first(s).to_vec();
            items.push(done.clone());
            observed(provider, &items)
        };
        let two = |s, command, t| {
            observed(
                provider,
                &[first(s), pair(provider, "next", command, t)].concat(),
            )
        };
        let mut pending = [
            first(&success),
            pair(provider, "next", "cargo test", &success),
        ]
        .concat();
        pending.pop();
        assert!(project(provider, &pending).1.fallback);
        rows.push([
            single(&success),
            single(&failed),
            two(&failed, "cargo test", &success),
            observed(provider, &first(&success)),
            two(tiny, "cargo test", tiny),
            observed(provider, &pending),
            two(&failed, "cargo check", &success),
            two(&success, "cargo test", &success),
        ]);
        for unclear in [
            "[killed after 10s timeout]",
            "missing trailer",
            "…[123 chars truncated]…\n[exit 0, 0.1s]",
        ] {
            assert_eq!(two(&failed, "cargo test", unclear), 0);
        }
        let reused = [first(&success), first(&success)].concat();
        assert_eq!(project(provider, &reused).0, reused);
        let unknown = [
            pair(provider, "a", "cat foo | sort", &success),
            pair(provider, "b", "cat foo | sort", tiny),
        ]
        .concat();
        assert_eq!(project(provider, &unknown).0, unknown);
    }
    assert_eq!(rows, [[4, 0, 3, 0, 0, 0, 0, 1]; 3]);
    crate::receipts::observe("coreEdges.json", &rows);
}
