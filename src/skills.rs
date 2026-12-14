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

fn roots(store: &Store, kind: &str, project: Option<&Project>) -> Result<Vec<PathBuf>> {
    let mut roots = vec![store.0.canonicalize()?.join(kind)];
    if let Some(p) = project {
        let mut bases = vec![&p.root, &p.cwd];
        bases.dedup();
        let home = std::env::home_dir().and_then(|p| p.canonicalize().ok());
        for base in bases {
            if kind == "skills" {
                roots.push(base.join(".agents/skills"));
            }
            // In the home directory these are personal stores. Only the
            // selected store should contribute user skills and commands.
            if home.as_ref() != Some(base) {
                roots.push(base.join(".freehand").join(kind));
                roots.push(base.join(".coder").join(kind));
            }
        }
    }
    Ok(roots)
}

fn discover(store: &Store, project: Option<&Project>) -> Result<BTreeMap<String, Skill>> {
    let mut found = BTreeMap::new();
    for root in roots(store, "skills", project)? {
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

pub(crate) fn count(store: &Store, project: Option<&Project>) -> Result<usize> {
    Ok(discover(store, project)?.len())
}

pub fn list(store: &Store, project: Option<&Project>) -> Result<()> {
    let found = discover(store, project)?;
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

pub fn context(store: &Store, project: Option<&Project>) -> Result<String> {
    let mut text = String::new();
    for (name, s) in discover(store, project)? {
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

pub(crate) type Menu = BTreeMap<String, String>;

enum Command {
    Builtin(&'static str),
    Skill(Skill),
    Markdown(PathBuf),
}

fn name(raw: &str) -> Option<String> {
    let valid = (1..=40).contains(&raw.len())
        && raw.as_bytes()[0].is_ascii_alphanumeric()
        && raw
            .bytes()
            .all(|c| c.is_ascii_alphanumeric() || matches!(c, b'-' | b'_'));
    if !valid {
        return None;
    }
    let key = raw.to_ascii_lowercase();
    (!crate::terminal::reserved(&key)).then_some(key)
}

// Use one precedence order for discovery and invocation. Keep filenames in
// their original case, including on case-sensitive volumes.
fn commands(store: &Store, project: Option<&Project>) -> Result<BTreeMap<String, Command>> {
    let mut found = BTreeMap::from([
        (
            "init".into(),
            Command::Builtin(concat!(
                "Look through this repository and write an AGENTS.md at its root for coding agents that work here: ",
                "how to set it up, build, lint and run the tests (the exact commands), how the code is laid out, and ",
                "the conventions and rules that matter here. Keep it short and specific to this repository. If there ",
                "is an AGENTS.md already, improve it rather than starting over.\n\n$ARGUMENTS"
            )),
        ),
        (
            "review".into(),
            Command::Builtin(concat!(
                "Review my uncommitted changes (`git diff` and `git diff --staged`, and new files) as a careful ",
                "reviewer would: bugs, missed cases, and anything that does not do what it seems to mean, most ",
                "important first, each with the file and line. Do not change any file.\n\n$ARGUMENTS"
            )),
        ),
    ]);
    for (key, skill) in discover(store, project)? {
        if let Some(key) = name(&key) {
            found.insert(key, Command::Skill(skill));
        }
    }
    for root in roots(store, "commands", project)? {
        let mut paths = fs::read_dir(root)
            .into_iter()
            .flatten()
            .flatten()
            .map(|entry| entry.path())
            .collect::<Vec<_>>();
        paths.sort();
        for path in paths {
            if path.extension().is_some_and(|s| s == "md")
                && path.is_file()
                && let Some(key) = path.file_stem().and_then(|s| s.to_str()).and_then(name)
            {
                found.insert(key, Command::Markdown(path));
            }
        }
    }
    Ok(found)
}

fn description(path: &std::path::Path) -> Option<String> {
    use std::io::Read;
    let mut bytes = vec![];
    fs::File::open(path)
        .ok()?
        .take(80_000)
        .read_to_end(&mut bytes)
        .ok()?;
    let text = String::from_utf8_lossy(&bytes).replace("\r\n", "\n");
    let (front, body) = split(&text);
    let meta: Value = serde_yaml::from_str(front).unwrap_or_default();
    let about = meta["description"]
        .as_str()
        .filter(|s| !s.trim().is_empty())
        .unwrap_or_else(|| {
            body.lines()
                .map(str::trim)
                .find(|line| !line.is_empty())
                .unwrap_or_default()
                .trim_start_matches('#')
        });
    Some(about.split_whitespace().collect::<Vec<_>>().join(" "))
}

pub(crate) fn menu(store: &Store, project: Option<&Project>) -> Result<Menu> {
    let mut menu = Menu::new();
    for (key, command) in commands(store, project)? {
        let about = match command {
            Command::Builtin(_) => continue, // Already included in the static menu.
            Command::Skill(s) if s.description.is_empty() => "a skill".into(),
            Command::Skill(s) => s.description,
            Command::Markdown(path) => match description(&path) {
                Some(about) => about,
                None => continue,
            },
        };
        menu.insert(
            key,
            crate::terminal::clean(&about).chars().take(200).collect(),
        );
    }
    Ok(menu)
}

pub fn expand(store: &Store, project: Option<&Project>, line: &str) -> Result<Option<String>> {
    let Some(raw) = line.strip_prefix('/') else {
        return Ok(None);
    };
    let (key, args) = raw.split_once(' ').unwrap_or((raw, ""));
    let args = args.trim();
    let Some(key) = name(key) else {
        return Ok(None);
    };
    let body = match commands(store, project)?.remove(&key) {
        Some(Command::Builtin(prompt)) => prompt.to_owned(),
        Some(Command::Skill(skill)) => format!(
            "Use the `{key}` skill: read {} first and follow it.\n\n$ARGUMENTS",
            skill.path.display()
        ),
        Some(Command::Markdown(path)) => {
            let bytes = fs::read(path)?;
            let text = String::from_utf8_lossy(&bytes).replace("\r\n", "\n");
            split(&text).1.to_owned()
        }
        None => return Ok(None),
    };
    let expanded = if body.contains("$ARGUMENTS") {
        body.replace("$ARGUMENTS", args)
    } else {
        format!("{}\n\n{args}", body.trim_end())
    };
    Ok(Some(expanded.trim().into()))
}
