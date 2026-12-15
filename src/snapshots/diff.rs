//! Compare the live worktree with the checkpoint for a message.

// Rust guideline compliant 2026-08-12

use super::{Change, INDEX, Store, capture, run, session_json, shadow, validate};
use crate::terminal::clean;
use anyhow::{Context, Result, ensure};
use std::{collections::HashMap, fmt::Write};

const LIMIT: usize = 400;

fn scope(base: &Change, all: bool, multiple: bool) -> String {
    let Some(label) = base.fields.get("label").and_then(|v| v.as_str()) else {
        return "since the checkpoint".into();
    };
    let which = if all && multiple { "first" } else { "last" };
    let label = clean(label)
        .split_whitespace()
        .collect::<Vec<_>>()
        .join(" ");
    let title = if label.chars().count() > 50 {
        format!("{}…", label.chars().take(49).collect::<String>())
    } else {
        label
    };
    let mut range = format!("since your {which} message, “{title}”");
    if !all && multiple {
        range.push_str(" (use /diff all for the whole session)");
    }
    range
}

fn details(text: &str, names: &[(String, bool)], summary: &mut String) -> Result<()> {
    let mut names = names.iter();
    let mut continuation = false;
    let mut hunk = false;
    let mut shown = 0;
    for line in text.lines() {
        if line.starts_with("diff --git ") {
            // A type change has one numstat row and two patches (delete + add).
            if continuation {
                continuation = false;
            } else {
                let (name, type_change) = names.next().context("Missing diff filename")?;
                writeln!(summary, "\n{name}")?;
                continuation = *type_change;
            }
            hunk = false;
            continue;
        }
        if line.starts_with("@@ ") || line.starts_with("Binary files ") {
            hunk = true;
        }
        if !hunk {
            continue;
        }
        if shown == LIMIT {
            writeln!(
                summary,
                "… More lines omitted · /diff PATH shows one file or folder"
            )?;
            break;
        }
        writeln!(summary, "{}", clean(line))?;
        shown += 1;
    }
    Ok(())
}

pub(crate) fn diff(dir: &Store, filter: &str) -> Result<()> {
    let changes: Vec<Change> = session_json(dir, INDEX, vec![])?;
    if changes.is_empty() {
        ui_println!("Nothing to compare with yet. Send a message to record a checkpoint.");
        return Ok(());
    }
    let (all, path) = match filter {
        "all" => (true, ""),
        s if s.starts_with("all ") => (true, s[4..].trim()),
        _ => (false, filter),
    };
    let base = if all {
        &changes[0]
    } else {
        &changes[changes.len() - 1]
    };
    let range = scope(base, all, changes.len() > 1);
    validate(&base.before)?;
    let now = capture(dir)?.context("Cannot compare files in this directory")?;
    let compare = |opts: &[&str]| {
        let mut cmd = shadow(dir)?;
        cmd.args([
            "diff",
            "--no-ext-diff",
            "--no-textconv",
            "--no-renames",
            "--no-color",
        ])
        .args(opts)
        .args([&base.before, &now])
        .arg("--");
        if !path.is_empty() {
            cmd.arg(format!(":(literal){path}"));
        }
        cmd.arg(":(exclude)external");
        run(&mut cmd)
    };
    let status = compare(&["--name-status", "-z"])?;
    if status.is_empty() {
        let scope = if path.is_empty() {
            String::new()
        } else {
            format!(" in {}", clean(path))
        };
        ui_println!("No file changes {range}{scope}.");
        return Ok(());
    }
    let mut fields = status.split(|b| *b == 0);
    let mut marks = HashMap::new();
    while let Some(status) = fields.next().filter(|s| !s.is_empty()) {
        marks.insert(
            fields.next().context("Missing filename")?,
            std::str::from_utf8(status)?,
        );
    }
    let mut names = vec![];
    let mut summary = String::new();
    let (mut plus, mut minus) = (0_u64, 0_u64);
    for row in compare(&["--numstat", "-z"])?
        .split(|b| *b == 0)
        .filter(|s| !s.is_empty())
    {
        let mut cols = row.splitn(3, |b| *b == b'\t');
        let (Some(added), Some(deleted), Some(name)) = (cols.next(), cols.next(), cols.next())
        else {
            anyhow::bail!("Invalid snapshot diff");
        };
        let mark = marks.get(name).context("Missing snapshot status")?;
        let name = clean(&String::from_utf8_lossy(name))
            .replace('\n', "\\n")
            .replace('\t', "\\t");
        write!(summary, "{mark}  {name}")?;
        if added == b"-" {
            summary.push_str("  binary");
        } else {
            let a = std::str::from_utf8(added)?.parse::<u64>()?;
            let d = std::str::from_utf8(deleted)?.parse::<u64>()?;
            plus += a;
            minus += d;
            if a > 0 {
                write!(summary, "  +{a}")?;
            }
            if d > 0 {
                write!(summary, "  −{d}")?;
            }
        }
        summary.push('\n');
        names.push((name, *mark == "T"));
    }
    ensure!(names.len() == marks.len(), "Incomplete diff");
    let n = names.len();
    let files = if n == 1 { "file" } else { "files" };
    let body = compare(&["--unified=3"])?;
    details(&String::from_utf8_lossy(&body), &names, &mut summary)?;
    ui_println!("{n} {files} changed {range} · +{plus} −{minus}\n{summary}");
    Ok(())
}
