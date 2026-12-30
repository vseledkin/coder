//! Reconcile editor-owned server names across session metadata and the live socket marker.

// Rust guideline compliant 2026-08-12

use crate::auth::Store;
use anyhow::{Context, Result, ensure};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};
use std::{
    collections::BTreeSet,
    io::{BufReader, ErrorKind},
    os::unix::fs::MetadataExt,
};

const MARKER: &str = ".state/acp-mcp.json";
pub(crate) const UNREADABLE: &str =
    "The session MCP binding is unreadable. Please reconnect the ACP client.";

#[derive(Clone, Default, PartialEq, Serialize, Deserialize)]
pub(crate) struct Binding {
    names: BTreeSet<String>,
    socket: String,
    #[serde(default)]
    removed: BTreeSet<String>,
}

impl Binding {
    pub(crate) fn same_names(&self, other: &Self) -> bool {
        self.names == other.names && self.removed == other.removed
    }

    // Compare with what this lease published, not a second snapshot of a
    // potentially replaced marker. Check empty and removed bindings too.
    pub(crate) fn verify(&self, path: &std::path::Path) -> Result<()> {
        let dir = Store(path.to_owned());
        let actual = Self::load(&dir, &json!({}), false)?;
        ensure!(actual.as_ref() == Some(self), UNREADABLE);
        Ok(())
    }

    fn load(dir: &Store, info: &Value, reconnect: bool) -> Result<Option<Self>> {
        ensure!(info.is_object(), UNREADABLE);
        let historic = info.get("acp_mcp_names");
        // A link could select a different editor's live broker, and a
        // named pipe could stall every session on the ACP connection.
        let mut binding: Self = match crate::history::files::reader(dir, MARKER) {
            Ok(file) => {
                ensure!(file.metadata().is_ok_and(|m| m.nlink() == 1), UNREADABLE);
                serde_json::from_reader(BufReader::new(file))
                    .map_err(|_| anyhow::anyhow!(UNREADABLE))?
            }
            Err(e) if e.kind() == ErrorKind::NotFound => {
                if historic.is_none() {
                    return Ok(None);
                }
                ensure!(reconnect, UNREADABLE);
                Self::default()
            }
            Err(_) => anyhow::bail!(UNREADABLE),
        };
        if let Some(history) = historic {
            let names: Vec<String> =
                serde_json::from_value(history.clone()).map_err(|_| anyhow::anyhow!(UNREADABLE))?;
            binding.removed.extend(names);
        }
        ensure!(
            binding
                .names
                .iter()
                .chain(&binding.removed)
                .all(|name| super::valid_name(name))
                && (binding.names.is_empty() || !binding.socket.is_empty()),
            UNREADABLE
        );
        binding.removed.retain(|name| !binding.names.contains(name));
        Ok(Some(binding))
    }

    fn apply(&self, cfg: &mut Value, include_removed: bool) -> Result<()> {
        if cfg["mcp_servers"].is_null() {
            cfg["mcp_servers"] = json!({});
        }
        let servers = cfg["mcp_servers"]
            .as_object_mut()
            .context("Invalid configuration")?;
        for name in &self.removed {
            if include_removed {
                servers.insert(
                    name.clone(),
                    json!({"command":"editor","_editor":"","_removed":true}),
                );
            } else {
                servers.remove(name);
            }
        }
        for name in &self.names {
            servers.insert(
                name.clone(),
                json!({"command":"editor","_editor":self.socket}),
            );
        }
        Ok(())
    }
}

// Called under the ACP lease. Reconnecting may repair a missing marker, but
// never discards the names that only an older client's marker remembers.
pub(crate) fn reserve(dir: &Store, info: &mut Value, servers: &Value) -> Result<()> {
    let previous = Binding::load(dir, info, true)?.unwrap_or_default();
    let mut names = previous.removed;
    names.extend(previous.names);
    names.extend(
        servers
            .as_object()
            .context("Invalid servers")?
            .keys()
            .cloned(),
    );
    info["acp_mcp_names"] = json!(names);
    Ok(())
}

pub(super) fn publish(
    dir: &Store,
    info: &Value,
    cfg: &mut Value,
    names: BTreeSet<String>,
    socket: String,
) -> Result<Binding> {
    let mut removed: BTreeSet<String> = serde_json::from_value(info["acp_mcp_names"].clone())?;
    removed.retain(|name| !names.contains(name));
    let binding = Binding {
        names,
        socket,
        removed,
    };
    binding.apply(cfg, false)?;
    dir.write(MARKER, &serde_json::to_vec(&binding)?)?;
    Ok(binding)
}

pub(crate) fn bind(cfg: &mut Value) -> Result<()> {
    if let Some(path) = crate::app_env("SESSION") {
        let dir = Store(path.into());
        let info = crate::history::session_json(&dir, "session.json", json!({}))
            .map_err(|_| anyhow::anyhow!(UNREADABLE))?;
        if let Some(binding) = Binding::load(&dir, &info, false)? {
            binding.apply(cfg, true)?;
        }
    }
    Ok(())
}
