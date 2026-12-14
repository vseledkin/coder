//! Initial agent context and per-project trust decisions in Coder settings.

// Rust guideline compliant 2026-08-12

use crate::{auth::Store, config};
use anyhow::{Context, Result};
use serde_json::{Value, json};
use std::{
    env, fs,
    io::Read,
    path::{Path, PathBuf},
};

pub struct Project {
    pub cwd: PathBuf,
    pub root: PathBuf,
}

impl Project {
    pub fn current() -> Result<Self> {
        Self::at(&env::current_dir()?)
    }

    pub fn at(cwd: &Path) -> Result<Self> {
        let cwd = cwd.canonicalize()?;
        // Worktrees use a .git file. Never execute a repository program for discovery.
        let root = cwd
            .ancestors()
            .find(|p| p.join(".git").exists())
            .unwrap_or(&cwd)
            .to_owned();
        Ok(Self { cwd, root })
    }

    pub fn trusted(&self, settings: &Value) -> bool {
        self.root
            .to_str()
            .is_some_and(|key| settings["projects"][key] == "trusted")
    }

    /// A saved opt-out applies to the entire conversation. Recheck the
    /// folder as well so revoking trust takes effect before another load.
    pub(crate) fn permitted(store: &Store, enabled: bool) -> Result<Option<Self>> {
        if !enabled {
            return Ok(None);
        }
        let project = Self::current()?;
        Ok(project
            .trusted(&config::settings(store)?)
            .then_some(project))
    }

    fn instructions(&self) -> Vec<PathBuf> {
        let mut files = Vec::new();
        for dir in self.cwd.ancestors() {
            if let Some(path) = ["AGENTS.md", "CLAUDE.md"]
                .map(|name| dir.join(name))
                .into_iter()
                .find(|path| path.is_file())
            {
                files.push(path);
            }
            if dir == self.root {
                break;
            }
        }
        files.reverse();
        files
    }
}

pub fn set_trust(store: &Store, trusted: bool) -> Result<()> {
    let project = Project::current()?;
    let key = project
        .root
        .to_str()
        .context("Project path must be UTF-8")?;
    let _lock = store.lock("config.lock")?;
    let mut settings = config::settings(store)?;
    if settings["projects"].is_null() {
        settings["projects"] = json!({});
    }
    let projects = settings["projects"]
        .as_object_mut()
        .context("Expected a projects object in config.json")?;
    let level = if trusted { "trusted" } else { "untrusted" };
    projects.insert(key.to_owned(), json!(level));
    store.write("config.json", &serde_json::to_vec_pretty(&settings)?)?;
    ui_println!("Project {key} is now {level}.");
    Ok(())
}

fn append(text: &mut String, path: &Path, tag: &str) -> Result<()> {
    // Match Freehand's per-file character limit, bounding reads even for oversized files.
    const LIMIT: usize = 40_000;
    let mut bytes = Vec::new();
    fs::File::open(path)?
        .take((4 * LIMIT + 1) as u64)
        .read_to_end(&mut bytes)?;
    let raw = String::from_utf8_lossy(&bytes);
    let mut content: String = raw.chars().take(LIMIT).collect();
    if raw.len() > content.len() {
        content.push_str(&format!("\n…[truncated; full file: {}]", path.display()));
    }
    text.push_str(&format!(
        "<{tag} path=\"{}\">\n{}\n</{tag}>\n",
        path.display(),
        content.trim()
    ));
    Ok(())
}

pub fn task(
    store: &Store,
    settings: &Value,
    cwd: &Path,
    enabled: bool,
    prompt: &str,
) -> Result<String> {
    let project = Project::at(cwd)?;
    let shell = env::var("SHELL").unwrap_or_else(|_| "sh".into());
    let mut text = format!(
        "<context>\n<environment>\ncwd: {}\nos: {} ({})\nshell: {} (commands run in bash -lc)\ndate: {}\n",
        project.cwd.display(),
        env::consts::OS,
        env::consts::ARCH,
        shell.rsplit('/').next().unwrap_or("sh"),
        chrono::Local::now().format("%Y-%m-%d")
    );
    if project.root.join(".git").exists() {
        text.push_str(&format!("git repository: {}\n", project.root.display()));
    }
    text.push_str("</environment>\n");
    let own = store.0.join("AGENTS.md");
    if own.is_file() {
        append(&mut text, &own, "user_instructions")?;
    }
    let files = project.instructions();
    let key = project
        .root
        .to_str()
        .context("Project path must be UTF-8")?;
    let trusted = project.trusted(&config::settings(store)?);
    if enabled && trusted {
        for file in files {
            if file != own {
                append(&mut text, &file, "project_instructions")?;
            }
        }
    } else if !files.is_empty() && trusted {
        ui_eprintln!("This session excludes project instructions and skills in {key}.");
    } else if !files.is_empty() {
        ui_eprintln!(
            "Skipped project instructions in {key}. Until you trust this folder, its AGENTS.md and project skills are left out. Run coder trust to include them."
        );
    }
    text.push_str(&crate::skills::context(
        store,
        (enabled && trusted).then_some(&project),
    )?);
    text.push_str(&crate::mcp::context(settings)?);
    text.push_str("</context>\n\n");
    text.push_str(prompt);
    Ok(text)
}
