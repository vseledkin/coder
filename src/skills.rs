//! Discover personal and trusted project skills and expand Markdown commands.

// Rust guideline compliant 2026-08-12

use crate::{auth::Store, project::Project};
use anyhow::Result;
use serde_json::Value;
use std::{collections::BTreeMap, fs, path::PathBuf};

struct Skill {
    path: PathBuf,
    description: String,
    hidden: bool,
}

fn split(text: &str) -> (&str, &str) {
    if let Some(rest) = text.strip_prefix("---\n")
        && let Some((meta, body)) = rest.split_once("\n---\n")
    {
        return (meta, body);
    }
    ("", text)
}

fn roots(store: &Store, settings: &Value, kind: &str, p: &Project) -> Result<Vec<PathBuf>> {
    let mut roots = vec![store.0.canonicalize()?.join(kind)];
    if p.trusted(settings) {
        let mut bases = vec![&p.root, &p.cwd];
        bases.dedup();
        for base in bases {
            if kind == "skills" {
                roots.push(base.join(".agents/skills"));
            }
            roots.push(base.join(".freehand").join(kind));
            roots.push(base.join(".coder").join(kind));
        }
    }
    Ok(roots)
}

fn discover(store: &Store, settings: &Value, project: &Project) -> Result<BTreeMap<String, Skill>> {
    let mut found = BTreeMap::new();
    for root in roots(store, settings, "skills", project)? {
        if !root.is_dir() {
            continue;
        }
        let mut dirs = fs::read_dir(root)?.collect::<std::io::Result<Vec<_>>>()?;
        dirs.sort_by_key(|entry| entry.file_name());
        for dir in dirs {
            let path = dir.path().join("SKILL.md");
            let Ok(text) = fs::read_to_string(&path) else {
                continue;
            };
            let text = text.replace("\r\n", "\n");
            let (front, _) = split(&text);
            let meta: Value = serde_yaml::from_str(front).unwrap_or_default();
            let name = meta["name"]
                .as_str()
                .map(str::to_owned)
                .unwrap_or_else(|| dir.file_name().to_string_lossy().into_owned());
            let description = meta["description"]
                .as_str()
                .unwrap_or_default()
                .split_whitespace()
                .collect::<Vec<_>>()
                .join(" ")
                .chars()
                .take(500)
                .collect();
            let flag = &meta["disable-model-invocation"];
            let hidden = flag == true
                || flag == 1
                || matches!(
                    flag.as_str().unwrap_or_default().to_lowercase().as_str(),
                    "true" | "yes" | "1"
                );
            found.insert(
                name,
                Skill {
                    path,
                    description,
                    hidden,
                },
            );
        }
    }
    Ok(found)
}

pub fn list(store: &Store, settings: &Value) -> Result<()> {
    let found = discover(store, settings, &Project::current()?)?;
    if found.is_empty() {
        ui_println!("No skills found.");
    }
    for (name, s) in found {
        ui_println!(
            "/{name}  {}  {}{}",
            s.description,
            s.path.display(),
            if s.hidden { " (manual only)" } else { "" }
        );
    }
    Ok(())
}

pub fn context(store: &Store, settings: &Value, project: &Project) -> Result<String> {
    let mut text = String::new();
    for (name, s) in discover(store, settings, project)? {
        if !s.hidden {
            text.push_str(&format!(
                "- {name}: {} ({})\n",
                s.description,
                s.path.display()
            ));
        }
    }
    if text.is_empty() {
        return Ok(text);
    }
    Ok(format!(
        "<skills>\nRead a skill file when the task matches its description.\n{text}</skills>\n"
    ))
}

pub fn expand(store: &Store, settings: &Value, line: &str) -> Result<Option<String>> {
    let Some(raw) = line.strip_prefix('/') else {
        return Ok(None);
    };
    let (name, args) = raw.split_once(' ').unwrap_or((raw, ""));
    if name.is_empty()
        || !name
            .bytes()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, b'-' | b'_'))
    {
        return Ok(None);
    }
    let mut body = match name {
        "init" => Some(
            "Inspect this repository and create or improve AGENTS.md with build, test, layout and project conventions.".to_owned()
        ),
        "review" => Some(
            "Review uncommitted changes, staged changes and new files. Report bugs in severity order with file and line numbers. Do not edit files.".to_owned()
        ),
        _ => None,
    };
    if let Some(skill) = discover(store, settings, &Project::current()?)?.get(name) {
        body = Some(format!(
            "Use the {name} skill. Read {} first and follow it.",
            skill.path.display()
        ));
    }
    for root in roots(store, settings, "commands", &Project::current()?)? {
        let path = root.join(format!("{name}.md"));
        if path.is_file() {
            let text = fs::read_to_string(path)?.replace("\r\n", "\n");
            body = Some(split(&text).1.trim().to_owned());
        }
    }
    Ok(body.map(|s| {
        if s.contains("$ARGUMENTS") {
            s.replace("$ARGUMENTS", args)
        } else {
            format!("{s}\n\n{args}").trim().into()
        }
    }))
}
pub fn names(store: &Store, settings: &Value) -> Result<Vec<String>> {
    let mut names: Vec<_> = discover(store, settings, &Project::current()?)?
        .into_keys()
        .collect();
    for root in roots(store, settings, "commands", &Project::current()?)? {
        for entry in fs::read_dir(root).into_iter().flatten().flatten() {
            if let Some(s) = entry
                .file_name()
                .to_str()
                .and_then(|v| v.strip_suffix(".md"))
            {
                names.push(s.to_owned());
            }
        }
    }
    names.sort();
    names.dedup();
    Ok(names)
}
