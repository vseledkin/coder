//! Rank file paths and refresh provider model names off the UI thread.

// Rust guideline compliant 2026-08-12

use crate::{auth::Store, config::Route, oauth::OpenAi};
use sha2::{Digest, Sha256};
use std::{
    collections::BTreeSet,
    fs,
    os::unix::fs::MetadataExt,
    path::{Path, PathBuf},
    process::Command,
    sync::mpsc,
    time::{Duration, Instant, SystemTime},
};

const MAX_FILES: usize = 50_000;
fn skip(name: &str) -> bool {
    matches!(
        name,
        "node_modules"
            | "__pycache__"
            | ".pytest_cache"
            | ".mypy_cache"
            | ".ruff_cache"
            | ".DS_Store"
    ) || name.ends_with(".pyc")
        || name.ends_with(".pyo")
}
fn scan(root: &Path, dir: &Path, out: &mut Vec<String>) {
    for e in fs::read_dir(dir).into_iter().flatten().flatten() {
        if out.len() >= MAX_FILES {
            break;
        }
        let Ok(name) = e.file_name().into_string() else {
            continue;
        };
        if skip(&name) {
            continue;
        }
        let path = e.path();
        if e.file_type().is_ok_and(|t| t.is_dir()) {
            if !name.starts_with('.')
                && !matches!(name.as_str(), "target" | "build" | "dist" | "venv")
            {
                scan(root, &path, out)
            }
        } else if let Some(file) = path.strip_prefix(root).ok().and_then(Path::to_str) {
            out.push(file.into());
        }
    }
}
pub(super) fn files(root: &Path) -> Vec<String> {
    let mut files = vec![];
    if let Ok(out) = crate::snapshots::timed(
        Command::new("git").current_dir(root).args([
            "-c",
            "core.fsmonitor=false",
            "ls-files",
            "-z",
            "--cached",
            "--others",
            "--exclude-standard",
            "--",
            ".",
        ]),
        Duration::from_secs(5),
    ) && out.status.success()
    {
        // A replacement character could silently select a different file.
        files.extend(
            out.stdout
                .split(|b| *b == 0)
                .filter_map(|raw| std::str::from_utf8(raw).ok())
                .filter(|p| !p.is_empty() && !p.split('/').any(skip))
                .take(MAX_FILES)
                .map(str::to_owned),
        );
    } else {
        scan(root, root, &mut files)
    }
    let mut paths = BTreeSet::new();
    for path in files {
        if path
            .chars()
            .any(|c| c.is_control() && !matches!(c, '\t' | '\n'))
        {
            continue;
        }
        for (i, _) in path.match_indices('/') {
            paths.insert(path[..=i].to_string());
        }
        paths.insert(path);
    }
    paths.into_iter().collect()
}
pub(super) fn matches(paths: &[String], part: &str) -> Vec<String> {
    let q = part.to_lowercase();
    let mut ranked = vec![];
    for path in paths {
        let p = path.trim_end_matches('/').to_lowercase();
        let base = p.rsplit('/').next().unwrap_or_default();
        let mut chars = p.chars();
        let score = if p.starts_with(&q) {
            0
        } else if base.starts_with(&q) {
            1
        } else if base.contains(&q) {
            2
        } else if p.contains(&q) {
            3
        } else if q.chars().all(|c| chars.any(|other| other == c)) {
            4
        } else {
            continue;
        };
        ranked.push((score, path.chars().count(), path))
    }
    ranked.sort_unstable();
    ranked
        .into_iter()
        .take(30)
        .map(|(_, _, s)| format!("@{s}"))
        .collect()
}

pub(super) struct Source {
    pub home: PathBuf,
    pub route: Route,
    connection: Option<String>,
    revision: Option<(u64, SystemTime)>,
    saved: Option<Vec<String>>,
}

impl Source {
    pub(super) fn new(store: &Store, route: &Route, connection: &serde_json::Value) -> Self {
        Self {
            home: store.0.clone(),
            route: route.clone(),
            connection: connection.as_str().map(str::to_owned),
            revision: None,
            saved: None,
        }
    }

    // A profile can change while the composer is idle. Check both atomic
    // replacement and in-place edits without parsing settings on every key.
    fn saved_models(&mut self) -> Option<&[String]> {
        let meta = fs::metadata(self.home.join("config.json")).ok()?;
        let revision = (meta.ino(), meta.modified().ok()?);
        if self.revision != Some(revision) {
            let settings = crate::config::settings(&Store(self.home.clone())).ok()?;
            // Legacy profiles without an active ID store the current route
            // under "current". Never borrow another active profile on resume.
            let id = self
                .connection
                .as_deref()
                .or_else(|| settings["active_connection"].is_null().then_some("current"))?;
            let profile = &settings["connections"][id];
            let config = &profile["config"];
            self.saved = profile["models"]
                .as_array()
                .filter(|names| {
                    !names.is_empty() && config.is_object() && self.route.matches_connection(config)
                })
                .and_then(|names| {
                    names
                        .iter()
                        .map(|name| {
                            name.as_str()
                                .filter(|s| !s.is_empty() && !s.chars().any(char::is_control))
                                .map(str::to_owned)
                        })
                        .collect()
                });
            self.revision = Some(revision);
        }
        self.saved.as_deref()
    }
}

#[derive(Default)]
pub(super) struct Models {
    listed: bool,
    pub(super) waiting: Option<mpsc::Sender<Option<Vec<String>>>>,
    names: Vec<String>,
    key: String,
    last: Option<Instant>,
    pub(super) error: Option<String>,
    rx: Option<mpsc::Receiver<Result<Vec<String>, String>>>,
}
impl Models {
    pub(super) fn request(
        &mut self,
        source: Option<&mut Source>,
        reply: mpsc::Sender<Option<Vec<String>>>,
    ) {
        self.list(source);
        self.waiting = Some(reply);
        self.answer();
    }
    fn answer(&mut self) {
        if self.rx.is_none()
            && let Some(reply) = self.waiting.take()
        {
            let _ = reply.send(Some(if self.listed {
                self.names.clone()
            } else {
                Vec::new()
            }));
        }
    }
    pub(super) fn poll(&mut self) -> bool {
        if let Some(rx) = &self.rx {
            match rx.try_recv() {
                Ok(result) => {
                    match result {
                        Ok(names) if !names.is_empty() => {
                            self.names = names;
                            self.listed = true;
                        }
                        Ok(_) => {}
                        Err(error) => self.error = Some(error),
                    }
                    self.rx = None;
                    self.answer();
                    return true;
                }
                Err(mpsc::TryRecvError::Disconnected) => {
                    self.rx = None;
                    self.answer();
                    return true;
                }
                _ => (),
            }
        }
        false
    }
    pub(super) fn list(&mut self, source: Option<&mut Source>) -> &[String] {
        let Some(source) = source else {
            return &self.names;
        };
        if let Some(names) = source.saved_models() {
            if self.names != names || self.key != "profile" {
                *self = Self {
                    names: names.to_vec(),
                    key: "profile".into(),
                    listed: true,
                    ..Default::default()
                };
            }
            return &self.names;
        }
        let route = &source.route;
        let key = if route.gateway.is_object() {
            format!("gateway:{}:{}", route.mode, route.gateway)
        } else {
            format!(
                "{}:{}:{:?}:{}:{}",
                route.provider, route.base, route.key, route.mode, route.gateway
            )
        };
        if self.key != key {
            *self = Self {
                key,
                ..Default::default()
            };
            let bundled: serde_json::Value =
                serde_json::from_str(include_str!("../models.json")).unwrap_or_default();
            self.names = bundled
                .as_object()
                .into_iter()
                .flat_map(|m| m.keys().cloned())
                .collect();
            if !self.names.contains(&route.model) {
                self.names.insert(0, route.model.clone());
            }
        }
        if self.rx.is_none()
            && self
                .last
                .is_none_or(|t| t.elapsed() > Duration::from_secs(600))
        {
            let cache = format!(
                "model-list-{}.json",
                crate::session::hex(&Sha256::digest(&self.key))
            );
            let store = Store(source.home.clone());
            if let Ok(names) = store.read::<Vec<String>>(&cache, vec![])
                && !names.is_empty()
            {
                self.names = names;
                self.listed = true;
            }
            let route = route.clone();
            let (tx, rx) = mpsc::channel();
            self.rx = Some(rx);
            self.last = Some(Instant::now());
            std::thread::spawn(move || {
                let Ok(client) = reqwest::blocking::Client::builder()
                    .redirect(reqwest::redirect::Policy::none())
                    .timeout(Duration::from_secs(60))
                    .build()
                else {
                    return;
                };
                let result = crate::agent::discover_models(&store, &route, &OpenAi::new(&client));
                let names = result
                    .map(|models| {
                        let names: Vec<_> = models.into_iter().map(|(id, _)| id).collect();
                        if !names.is_empty()
                            && let Ok(data) = serde_json::to_vec(&names)
                        {
                            let _ = store.write(&cache, &data);
                        }
                        names
                    })
                    .map_err(|e| e.to_string());
                let _ = tx.send(names);
            });
        }
        &self.names
    }
}

#[derive(Default)]
pub(super) struct Sessions {
    pub(super) entries: Vec<(String, String, Option<String>)>,
    pub(super) active: bool,
    pub(super) edit: Option<(String, bool)>,
    pub(super) all: bool,
    pub(super) current: String,
    pub(super) home: PathBuf,
}
impl Sessions {
    pub(super) fn new(store: &Store, current: &str) -> anyhow::Result<Self> {
        let cwd = std::env::current_dir()?.canonicalize()?;
        let entries = crate::history::entries(store, true)?
            .into_iter()
            .filter(|r| r.id != current && !r.id.chars().any(char::is_whitespace))
            .map(|r| {
                let away = (!r.interactive() || (r.cwd != cwd && r.project != cwd))
                    .then(|| r.cwd.display().to_string());
                let title = r.display_title().to_owned();
                (r.id, title, away)
            })
            .collect();
        Ok(Self {
            entries,
            active: true,
            current: current.into(),
            home: store.0.clone(),
            ..Default::default()
        })
    }
}

impl super::Screen {
    pub(super) fn refresh_sessions(&mut self) {
        self.sessions = self
            .session_picker
            .entries
            .iter()
            .filter(|(id, _, away)| {
                (self.session_picker.all || away.is_none()) && !id.chars().any(char::is_control)
            })
            .map(|(id, title, away)| {
                (
                    id.clone(),
                    super::clean(
                        &away
                            .as_ref()
                            .map_or_else(|| title.clone(), |dir| format!("{title} · {dir}")),
                    ),
                )
            })
            .collect();
        self.selected = 0;
    }
    pub(super) fn session_key(
        &mut self,
        k: crossterm::event::KeyEvent,
        tx: &mpsc::Sender<super::Input>,
    ) -> bool {
        use crossterm::event::{KeyCode as K, KeyModifiers as M};
        let ctrl = k.modifiers.contains(M::CONTROL);
        let cancel = k.code == K::Esc || (ctrl && k.code == K::Char('c'));
        if let Some((id, delete)) = &self.session_picker.edit {
            let confirm = if *delete {
                k.code == K::Char('y') && k.modifiers.is_empty()
            } else {
                k.code == K::Enter
            };
            if confirm {
                let store = Store(self.session_picker.home.clone());
                let result =
                    crate::history::manage(&store, id, (!delete).then_some(self.input.as_str()));
                match result {
                    Ok(()) if *delete => self.session_picker.entries.retain(|e| e.0 != *id),
                    Ok(()) => {
                        if let Some(row) =
                            self.session_picker.entries.iter_mut().find(|e| e.0 == *id)
                        {
                            row.1 = self.input.trim().into();
                        }
                    }
                    Err(e) => self.log.push(super::Entry::Note(e.to_string(), true)),
                }
                self.refresh_sessions();
            } else if !cancel && !delete {
                return ctrl && matches!(k.code, K::Char('d' | 'f' | 'r' | 'v'))
                    || k.code == K::Tab;
            }
            self.session_picker.edit = None;
            self.set_input("/resume ".into());
            return true;
        }
        if !self.session_picker.active {
            return false;
        }
        if cancel {
            self.session_picker.active = false;
            self.set_input(String::new());
            if self.session_picker.current.is_empty() {
                let _ = tx.send(super::Input::default());
            }
            return true;
        }
        if !self.input.starts_with("/resume ") {
            self.session_picker.active = false;
            return false;
        }
        if ctrl && k.code == K::Char('a') {
            self.session_picker.all = !self.session_picker.all;
            self.refresh_sessions();
            return true;
        }
        if ctrl && matches!(k.code, K::Char('r' | 'd')) {
            if let Some(id) = self
                .choices()
                .get(self.selected)
                .and_then(|s| s.strip_prefix("/resume "))
                && let Some((_, title, _)) = self.session_picker.entries.iter().find(|e| e.0 == id)
            {
                let delete = k.code == K::Char('d');
                self.session_picker.edit = Some((id.into(), delete));
                self.set_input(super::clean(title));
            }
            return true;
        }
        false
    }
}
