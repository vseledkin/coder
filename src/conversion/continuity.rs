//! Check portable history before committing a provider migration.

// Rust guideline compliant 2026-08-12

use super::{ANTHROPIC, RESPONSES, Value, field, normalized_id, text};

#[derive(Default)]
struct Context<'a> {
    prompts: Vec<&'a str>,
    answers: Vec<&'a str>,
    results: Vec<&'a str>,
    slots: Vec<(bool, String)>,
}

fn fragments<'a>(content: &'a Value, out: &mut Vec<&'a str>) {
    if let Some(s) = content.as_str() {
        out.push(s);
    } else if let Some(blocks) = content.as_array() {
        out.extend(blocks.iter().filter_map(text));
    }
}

// Read the native slots independently of the converter. A provider can group
// messages differently, but calls and results must retain their order and IDs.
fn context<'a>(items: &'a [Value], protocol: &str, normalize: bool) -> Option<Context<'a>> {
    let mut out = Context::default();
    for item in items {
        let ids = crate::compaction::ids(protocol, item);
        for (call, slots) in [(true, ids.calls), (false, ids.results)] {
            for id in slots {
                let id = id?;
                out.slots.push((
                    call,
                    if normalize {
                        normalized_id(id)
                    } else {
                        id.to_owned()
                    },
                ));
            }
        }
        if protocol == RESPONSES {
            match field(item, "type") {
                Some("function_call_output") => fragments(&item["output"], &mut out.results),
                Some("message") | None => (),
                _ => continue, // Never project opaque records or private reasoning.
            }
        }
        let body = &item["content"];
        match field(item, "role") {
            Some("user" | "developer" | "system") => fragments(body, &mut out.prompts),
            Some("assistant") => fragments(body, &mut out.answers),
            Some("tool") => fragments(body, &mut out.results),
            _ => (),
        }
        if protocol == ANTHROPIC
            && let Some(blocks) = body.as_array()
        {
            for block in blocks.iter().filter(|b| b["type"] == "tool_result") {
                fragments(&block["content"], &mut out.results);
            }
        }
    }
    Some(out)
}

// A conversion can join adjacent blocks or insert image omission notes. Check
// each exact text fragment once, in order, within its own kind of content.
fn carries(before: &[&str], after: &[&str]) -> bool {
    let body = after.concat();
    before
        .iter()
        .try_fold(body.as_str(), |rest, text| {
            rest.split_once(*text).map(|(_, tail)| tail)
        })
        .is_some()
}

/// Require the destination to retain visible text, including summaries, and tool slots.
pub(crate) fn preserved(before: &[Value], src: &str, after: &[Value], dst: &str) -> bool {
    if !before.is_empty() && after.is_empty() {
        return false;
    }
    let (Some(old), Some(new)) = (
        context(before, src, dst == ANTHROPIC),
        context(after, dst, false),
    ) else {
        return false;
    };
    old.slots == new.slots
        && carries(&old.prompts, &new.prompts)
        && carries(&old.answers, &new.answers)
        && carries(&old.results, &new.results)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::config::CHAT;
    use serde_json::json;

    #[test]
    fn a_summary_and_tool_history_must_survive_switching_and_returning() {
        let original = vec![
            crate::session::message(
                RESPONSES,
                "user",
                "<summary>Keep the existing database.</summary>",
            ),
            crate::session::message(RESPONSES, "user", "inspect the schema"),
            json!({"type":"message","role":"assistant","content":[{"type":"output_text","text":"checking"}]}),
            json!({"type":"function_call","call_id":"tool:1","name":"bash","arguments":"{}"}),
            json!({"type":"function_call_output","call_id":"tool:1","output":"two tables"}),
        ];
        let mut rows = Vec::new();
        for protocol in [ANTHROPIC, CHAT, RESPONSES] {
            let result = super::super::convert(&original, RESPONSES, protocol, &mut []);
            let back = super::super::convert(&result, protocol, RESPONSES, &mut []);
            assert!(preserved(&result, protocol, &back, RESPONSES));
            assert!(back[0].to_string().contains("Keep the existing database."));
            let mut row = vec![u8::from(preserved(&original, RESPONSES, &result, protocol))];
            for skip in 0..back.len() {
                let mut damaged = back.clone();
                damaged.remove(skip);
                row.push(u8::from(preserved(&result, protocol, &damaged, RESPONSES)));
            }
            let mut mismatched = back.clone();
            mismatched.last_mut().unwrap()["call_id"] = json!("wrong");
            row.push(u8::from(preserved(
                &result,
                protocol,
                &mismatched,
                RESPONSES,
            )));
            let mut empty = back;
            empty.last_mut().unwrap()["output"] = json!("");
            row.push(u8::from(preserved(&result, protocol, &empty, RESPONSES)));
            assert_eq!(row, [1, 0, 0, 0, 0, 0, 0, 0]);
            rows.push(row);
        }
        crate::receipts::observe("historyGuard.json", &rows);
    }
}
