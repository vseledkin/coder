//! Combine independent model listings without losing the selected connection.

// Rust guideline compliant 2026-08-12

use super::{Models, Scope, Source, Store};
use crate::setup::models::{self, Choice, Target};
use std::sync::{Arc, mpsc};

// Leave a slot for the current connection, whose list also validates typed IDs.
const BACKGROUND_LISTS: usize = 3;

type Listings = (Vec<Arc<Target>>, Vec<String>);

struct Other {
    target: Arc<Target>,
    source: Source,
    list: Models,
}

#[derive(Default)]
pub(in crate::terminal) struct Menu {
    scope: Option<(Scope, models::Revision)>,
    resolving: Option<mpsc::Receiver<Listings>>,
    antigravity: Vec<String>,
    primary: Option<Arc<Target>>,
    others: Vec<Other>,
    query: String,
    rows: Vec<Choice>,
    pub(in crate::terminal) pending: Option<Choice>,
    pub(in crate::terminal) navigated: bool,
}

impl Menu {
    pub(in crate::terminal) fn close(&mut self) {
        self.rows.clear();
        self.navigated = false;
        for other in &mut self.others {
            other.list.closed();
        }
    }

    pub(in crate::terminal) fn poll(&mut self) -> bool {
        let mut changed = false;
        if let Some(rx) = &self.resolving {
            match rx.try_recv() {
                Ok((targets, agy)) => {
                    self.resolving = None;
                    if let Some((scope, stamp)) = &self.scope
                        && *stamp == models::revision(&scope.home)
                    {
                        self.antigravity = agy;
                        let store = Store(scope.home.clone());
                        let mut targets = targets.into_iter();
                        self.primary = targets.next();
                        self.others = targets
                            .map(|target| Other {
                                source: Source::new(&store, &target.route, target.connection()),
                                target,
                                list: Models::default(),
                            })
                            .collect();
                    }
                    changed = true;
                }
                Err(mpsc::TryRecvError::Disconnected) => {
                    self.resolving = None;
                    changed = true;
                }
                Err(mpsc::TryRecvError::Empty) => (),
            }
        }
        for other in &mut self.others {
            changed |= other.list.poll(Some(&other.source));
        }
        changed
    }

    pub(in crate::terminal) fn status(&self) -> Option<String> {
        if self.others.iter().any(|o| o.list.rx.is_some()) {
            return Some("Loading other connections…".into());
        }
        let other = self
            .others
            .iter()
            .find(|other| other.list.error.is_some())?;
        let hint = if other.source.route.mode == "google" {
            "use /provider and enter a model ID"
        } else {
            "could not list models; reopen to retry"
        };
        Some(format!("{}: {hint}", other.target.label))
    }

    pub(in crate::terminal) fn description(
        &self,
        index: usize,
        model: &str,
        agent: Option<&str>,
    ) -> String {
        let Some(row) = self.rows.get(index) else {
            return String::new();
        };
        // Only visible rows ask for a description. Put the login first for
        // collisions so even a wide profile name cannot hide it.
        let duplicate = self
            .rows
            .iter()
            .enumerate()
            .any(|(i, other)| i != index && row.model() == other.model());
        let label = match row {
            Choice::Native { target, .. } if duplicate => &target.login_label,
            Choice::Antigravity { .. } if duplicate => "Google login · Antigravity",
            Choice::Native { target, .. } => &target.label,
            Choice::Antigravity { .. } => crate::antigravity::LABEL,
        };
        if row.current(agent) && row.model() == agent.unwrap_or(model) {
            format!("✓ {label}")
        } else {
            label.to_owned()
        }
    }

    pub(in crate::terminal) fn choice(&self, index: usize) -> Option<Choice> {
        self.rows.get(index).cloned()
    }

    pub(in crate::terminal) fn same_target(&self, index: usize, shown: &Choice) -> bool {
        self.rows.get(index).is_some_and(|row| row.same(shown))
    }

    fn refresh(&mut self, source: &Source) {
        // Profile edits change the menu, but a preference-only save does not
        // invalidate the current gateway's credential-scoped discovery result.
        let scope = (source.scope(), models::revision(&source.home));
        if self.scope.as_ref() == Some(&scope) {
            return;
        }
        // SDK availability can involve a subprocess. Never block the editor on it.
        let store = Store(source.home.clone());
        let route = source.route.clone();
        let connection = source.connection.clone();
        let revision = scope.1.clone();
        let (tx, rx) = mpsc::channel();
        std::thread::spawn(move || {
            let targets = models::targets(&store, &route, connection.as_deref(), &revision);
            let _ = tx.send((targets, crate::antigravity::models(&store)));
        });
        self.antigravity.clear();
        self.resolving = Some(rx);
        self.primary = None;
        self.others.clear();
        self.scope = Some(scope);
        self.rows.clear();
        self.navigated = false;
    }

    pub(in crate::terminal) fn choices(
        &mut self,
        source: Option<&mut Source>,
        primary: &mut Models,
        prefix: &str,
        selected: &mut usize,
    ) -> Vec<String> {
        let Some(source) = source else { return vec![] };
        self.refresh(source);
        let names = primary.list(Some(source));
        let mut active = self.others.iter().filter(|o| o.list.rx.is_some()).count();
        for other in &mut self.others {
            if active >= BACKGROUND_LISTS {
                break;
            }
            if other.list.rx.is_none() {
                other.list.list(Some(&mut other.source));
                active += usize::from(other.list.rx.is_some());
            }
        }
        let query = prefix.to_lowercase();
        let previous = if self.query == query {
            self.choice(*selected)
        } else {
            self.navigated = false;
            None
        };
        self.rows.clear();
        let primary = self.primary.iter().map(|target| (target, names));
        let others = self
            .others
            .iter()
            .map(|o| (&o.target, o.list.names.as_slice()));
        for (target, names) in primary.chain(others) {
            let matches = target.label.to_lowercase().contains(&query)
                || target.login_label.to_lowercase().contains(&query);
            for name in names {
                if name.trim() != name
                    || name.is_empty()
                    || (!matches && !name.to_lowercase().contains(&query))
                {
                    continue;
                }
                self.rows.push(Choice::Native {
                    target: target.clone(),
                    model: name.clone(),
                });
            }
        }
        if let Some((_, stamp)) = &self.scope {
            for model in &self.antigravity {
                if crate::antigravity::LABEL.to_lowercase().contains(&query)
                    || model.to_lowercase().contains(&query)
                {
                    self.rows.push(Choice::Antigravity {
                        revision: stamp.clone(),
                        model: model.clone(),
                    });
                }
            }
        }
        self.query = query;
        // A late response can insert an entire group above the highlighted row.
        if let Some(old) = previous {
            *selected = self.rows.iter().position(|row| row.same(&old)).unwrap_or(0);
        }
        self.rows
            .iter()
            .map(|row| format!("/model {}", row.model()))
            .collect()
    }
}
