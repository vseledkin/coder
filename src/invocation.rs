//! Keep task selection separate from subcommands before opening the user's home.

// Rust guideline compliant 2026-08-12

use super::{Action, Cli};

pub(super) struct Decision {
    pub conflict: bool,
    pub json_task: bool,
}

pub(super) fn decide(cli: &Cli) -> Decision {
    let print = cli.prompt.is_some();
    let session = cli.cont
        || cli.resume.is_some()
        || cli.fork
        || cli.worktree.is_some()
        || cli.base.is_some()
        || cli.no_bash
        || cli.switch_provider;
    let command = cli.command.is_some();
    let task = match &cli.command {
        Some(Action::RunSession { json, .. }) => Some(*json),
        _ => None,
    };
    Decision {
        conflict: command && (print || session),
        json_task: (cli.json && (print || task.is_some())) || task == Some(true),
    }
}
