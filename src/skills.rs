//! Discover personal and trusted project skills and expand Markdown commands.

// Rust guideline compliant 2026-08-12

use crate::{
    auth::Store,
    project::{Project, markdown},
};
use anyhow::Result;
use serde::Deserialize;
use std::{collections::BTreeMap, fs, path::PathBuf};

struct Skill {
    name: String,
    path: PathBuf,
    description: String,
    hidden: bool,
}

fn block_scalar(raw: &str) -> bool {
    let Some(header) = raw.split_whitespace().next() else {
        return false;
    };
    header.starts_with(['|', '>'])
        && header[1..]
            .bytes()
            .all(|ch| matches!(ch, b'1'..=b'9' | b'-' | b'+'))
}

fn split(text: &str) -> (&str, &str) {
    let Some((first, rest)) = text.split_once('\n') else {
        return ("", text);
    };
    if first.trim() != "---" {
        return ("", text);
    }
    let mut end = 0;
    let mut scalar = None;
    for line in rest.split_inclusive('\n') {
        // An indented divider inside a YAML block is part of the value.
        // Stopping there would miss a later manual-only flag.
        let indent = line.len() - line.trim_start().len();
        if indent < line.len() && scalar.is_none_or(|level| indent <= level) {
            if line.trim() == "---" {
                return (&rest[..end], &rest[end + line.len()..]);
            }
            scalar = line
                .split_once(':')
                .filter(|(_, value)| block_scalar(value))
                .map(|_| indent);
        }
        end += line.len();
    }
    // An unfinished header can still mark a skill manual. Keep the original
    // command body intact until the closing fence is present.
    (rest, text)
}

#[derive(Default, Deserialize)]
#[serde(default, rename_all = "kebab-case")]
struct Metadata {
    name: String,
    description: String,
    disable_model_invocation: String,
}

fn manual(flag: &str) -> bool {
    matches!(
        flag.trim().to_ascii_lowercase().as_str(),
        "true" | "yes" | "1"
    )
}

fn metadata(front: &str) -> Metadata {
    if let Ok(parsed) = serde_yaml::from_str(front) {
        return parsed;
    }
    // Freehand also accepts plain key-value lines, including descriptions
    // containing an unquoted colon. A bad description must not erase a
    // separate manual-only flag.
    let mut meta = Metadata::default();
    let mut lines = front.lines().peekable();
    while let Some(line) = lines.next() {
        let Some((key, raw)) = line.split_once(':') else {
            continue;
        };
        let field = match key.trim() {
            "name" => &mut meta.name,
            "description" => &mut meta.description,
            "disable-model-invocation" if !manual(&meta.disable_model_invocation) => {
                &mut meta.disable_model_invocation
            }
            _ => continue,
        };
        let raw = raw.trim();
        if block_scalar(raw) {
            // Keep indented scalars even when a different field prevented
            // YAML decoding, in particular a folded manual-only flag.
            let mut value = String::new();
            while let Some(line) =
                lines.next_if(|s| s.trim().is_empty() || s.starts_with([' ', '\t']))
            {
                if !value.is_empty() {
                    value.push(' ');
                }
                value.push_str(line.trim());
            }
            *field = value;
        } else {
            *field = serde_yaml::from_str(raw)
                .unwrap_or_else(|_| raw.trim_matches(['\'', '"']).to_owned());
        }
    }
    meta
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

/// Check for skipped project skills without reading their contents.
pub(crate) fn has_project_skills(store: &Store, project: &Project) -> Result<bool> {
    let roots = roots(store, "skills", Some(project))?;
    // The first path is always the personal skill directory.
    Ok(roots.iter().skip(1).any(|dir| {
        fs::read_dir(dir)
            .into_iter()
            .flatten()
            .flatten()
            .any(|entry| entry.path().join("SKILL.md").is_file())
    }))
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
            if !path.is_file() {
                continue;
            }
            let Ok(bytes) = fs::read(&path) else {
                continue;
            };
            let text = markdown(&bytes);
            let (front, _) = split(&text);
            let meta = metadata(front);
            let name = if meta.name.trim().is_empty() {
                dir.file_name().to_string_lossy().into_owned()
            } else {
                meta.name.trim().to_owned()
            };
            let description = meta
                .description
                .split_whitespace()
                .collect::<Vec<_>>()
                .join(" ")
                .chars()
                .take(500)
                .collect();
            let hidden = manual(&meta.disable_model_invocation);
            // Slash commands ignore ASCII case. Resolve collisions here,
            // in source order, before sorting the menu and model context.
            found.insert(
                name.to_ascii_lowercase(),
                Skill {
                    name,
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
    show(store, project)?;
    if project.is_none() {
        ui_println!("This folder is not trusted, so its own skills are left out.");
    }
    Ok(())
}

pub(crate) fn show(store: &Store, project: Option<&Project>) -> Result<()> {
    let found = discover(store, project)?;
    if found.is_empty() {
        ui_println!("No skills found. Add NAME/SKILL.md under one of these directories.");
        for dir in roots(store, "skills", project)? {
            ui_println!("  {}", crate::history::single_line(&dir.to_string_lossy()));
        }
    }
    for s in found.values() {
        ui_println!(
            "/{}  {}  {}{}",
            crate::history::single_line(&s.name),
            crate::history::single_line(&s.description),
            crate::history::single_line(&s.path.to_string_lossy()),
            if s.hidden { " (manual only)" } else { "" }
        );
    }
    Ok(())
}

pub fn context(store: &Store, project: Option<&Project>) -> Result<String> {
    let mut text = String::new();
    for s in discover(store, project)?.values() {
        if !s.hidden {
            text.push_str(&format!(
                "- {}: {} ({})\n",
                s.name,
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
    let text = markdown(&bytes);
    let (front, body) = split(&text);
    let meta = metadata(front);
    let about = if meta.description.trim().is_empty() {
        body.lines()
            .map(str::trim)
            .find(|line| !line.is_empty())
            .unwrap_or_default()
            .trim_start_matches('#')
    } else {
        &meta.description
    };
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
    let Some(raw) = line.trim().strip_prefix('/') else {
        return Ok(None);
    };
    let (key, args) = raw.split_once(char::is_whitespace).unwrap_or((raw, ""));
    let args = args.trim();
    let Some(key) = name(key) else {
        return Ok(None);
    };
    let body = match commands(store, project)?.remove(&key) {
        Some(Command::Builtin(prompt)) => prompt.to_owned(),
        Some(Command::Skill(skill)) => {
            // A filename is literal, even when it contains $ARGUMENTS.
            let prompt = format!(
                "Use the `{key}` skill: read {} first and follow it.",
                skill.path.display()
            );
            return Ok(Some(if args.is_empty() {
                prompt
            } else {
                format!("{prompt}\n\n{args}")
            }));
        }
        Some(Command::Markdown(path)) => {
            let bytes = fs::read(path)?;
            let text = markdown(&bytes);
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
