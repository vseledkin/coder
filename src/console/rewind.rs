//! Choose a conversation boundary and preview the matching file restore.

// Rust guideline compliant 2026-08-12

use super::Console;
use crate::{
    session::Session,
    skills, snapshots,
    terminal::{self, dialog},
};
use anyhow::{Context, Result, ensure};

fn label(text: &str) -> String {
    terminal::clean(text.trim().lines().next().unwrap_or_default())
        .chars()
        .take(80)
        .collect()
}

fn age(time: Option<f64>) -> String {
    let Some(time) = time else {
        return String::new();
    };
    let seconds = (crate::auth::now() - time).max(0.) as u64;
    match seconds {
        0..60 => "just now".into(),
        60..3600 => format!("{}m ago", seconds / 60),
        3600..86400 => format!("{}h ago", seconds / 3600),
        _ => format!("{}d ago", seconds / 86400),
    }
}

fn overwrite(plan: &snapshots::Plan) -> bool {
    let Some(message) = &plan.conflicts else {
        return false;
    };
    terminal::enabled()
        && dialog::select(
            "Overwrite those changes too?",
            &format!("{message}. Use /undo right after to put them back."),
            vec![
                ("keep".into(), "No, keep my changes".into()),
                ("overwrite".into(), "Yes, overwrite them".into()),
            ],
            false,
        )
        .as_deref()
            == Some("overwrite")
}

pub(super) fn undo(session: &mut Session, args: &str) -> Result<()> {
    ensure!(matches!(args, "" | "--yes"), "Use /undo [--yes]");
    let plan = snapshots::undo(&session.dir)?;
    let screen = terminal::enabled();
    let _questions = screen.then_some(dialog::Questions);
    let put_back = plan.put_back;
    let count = plan.paths().len();
    if count == 0 {
        return plan.commit(&session.dir, false);
    }
    if args.is_empty() {
        if !screen {
            if plan.conflicts.is_some() {
                ui_println!("Files unchanged. Open full-screen chat to review conflicts.");
            } else {
                ui_println!("Files unchanged. Confirm with /undo --yes");
            }
            return Ok(());
        }
        let (title, yes) = if put_back {
            (
                "Put back your changes that the restore replaced?",
                "Yes, put them back",
            )
        } else {
            ("Undo these changes?", "Yes, restore these files")
        };
        if dialog::select(
            title,
            &plan.summary,
            vec![
                ("keep".into(), "No, keep them".into()),
                ("restore".into(), yes.into()),
            ],
            false,
        )
        .as_deref()
            != Some("restore")
        {
            return Ok(());
        }
    }
    let approved = overwrite(&plan);
    if screen && plan.conflicts.is_some() && !approved {
        return Ok(());
    }
    let names: Vec<_> = plan
        .paths()
        .iter()
        .take(20)
        .map(|p| terminal::clean(&p.to_string_lossy()))
        .collect();
    plan.commit(&session.dir, approved)?;
    session.extra["restored_paths"] = serde_json::json!(names);
    let unit = if count == 1 { "file" } else { "files" };
    if put_back {
        ui_println!("Put back {count} {unit}.");
        session.extra["rewind_notice"] = serde_json::json!("put_back");
    } else {
        ui_println!("Undone · {count} {unit} restored.");
        session.extra["rewind_notice"] = serde_json::json!("undo");
    }
    session.save_meta("idle")
}

impl Console<'_> {
    pub(super) fn rewind(&self, session: &mut Session, args: &str) -> Result<()> {
        let points = session.rewind_points()?;
        if points.is_empty() {
            ui_println!("Nothing to rewind yet.");
            return Ok(());
        }
        let screen = terminal::enabled();
        let _questions = screen.then_some(dialog::Questions);
        let (number, mode) = args.split_once(' ').unwrap_or((args, ""));
        ensure!(
            matches!(mode, "" | "chat" | "files" | "files --yes"),
            "Use /rewind NUMBER [chat|files]"
        );
        let index = if number.is_empty() {
            if !screen {
                for (i, point) in points.iter().enumerate() {
                    ui_println!("{}  {}", i + 1, label(&point.text));
                }
                ui_println!(
                    "Use /rewind NUMBER to choose what to restore. /rewind NUMBER chat keeps files."
                );
                return Ok(());
            }
            let rows = points
                .iter()
                .enumerate()
                .map(|(i, p)| {
                    (
                        i.to_string(),
                        format!("{}  {}  {}", i + 1, label(&p.text), age(p.time)),
                    )
                })
                .collect();
            let Some(selected) = dialog::select_at(
                "Rewind",
                "Go back to before one of your messages. Choose the conversation, files or both.",
                rows,
                true,
                points.len() - 1,
            ) else {
                return Ok(());
            };
            selected.parse::<usize>()?
        } else {
            number
                .parse::<usize>()?
                .checked_sub(1)
                .context("Message numbers start at 1")?
        };
        let point = points.get(index).context("No such message")?;
        let first = label(&point.text);
        let number = index + 1;
        let target = session.rewind_target(&points, index);
        let mut chat = true;
        let mut files = false;
        let mut plan = None;
        let mut problem = String::new();
        if !screen {
            ui_println!("Rewind to before {first}");
        }
        if mode != "chat" && (screen || mode.starts_with("files")) {
            // Earlier imports may have conversation history but no checkpoint
            // for this turn. Do not substitute a more recent checkpoint.
            if let Some(record) = point.record {
                match snapshots::rewind(&session.dir, record) {
                    Ok(checked) => plan = checked,
                    Err(e) if screen && mode != "files --yes" => {
                        problem = format!("Files unavailable. {e}")
                    }
                    Err(e) => {
                        ui_println!("{e}. Use /rewind {number} chat to keep files.");
                        return Ok(());
                    }
                }
            }
            if screen && mode != "files --yes" {
                let mut choices = vec![("cancel".into(), "Never mind".into())];
                if plan.is_some() && target.is_ok() {
                    choices.push(("both".into(), "Restore code and conversation".into()));
                }
                if target.is_ok() {
                    choices.push((
                        "chat".into(),
                        "Restore conversation · keep the files".into(),
                    ));
                }
                if plan.is_some() {
                    choices.push(("code".into(), "Restore code · keep the conversation".into()));
                }
                let mut hint = plan.as_ref().map_or_else(
                    || {
                        if problem.is_empty() {
                            "No matching file changes.".into()
                        } else {
                            problem.clone()
                        }
                    },
                    |p| p.summary.clone(),
                );
                if let Err(error) = &target {
                    hint = format!("{error}. {hint}");
                }
                match dialog::select(
                    &format!("Rewind to before “{first}”"),
                    &hint,
                    choices,
                    false,
                )
                .as_deref()
                {
                    Some("both") => files = true,
                    Some("code") => {
                        files = true;
                        chat = false;
                    }
                    Some("chat") => (),
                    _ => return Ok(()),
                }
            } else if plan.is_some() {
                if mode != "files --yes" {
                    if plan.as_ref().is_some_and(|p| p.conflicts.is_some()) {
                        ui_println!("Files unchanged. Open full-screen chat to review conflicts.");
                    } else {
                        ui_println!("Confirm with /rewind {number} files --yes");
                    }
                    return Ok(());
                }
                files = true;
            } else {
                ui_println!(
                    "No matching file changes. Use /rewind {number} chat to rewind only the conversation."
                );
                return Ok(());
            }
        }
        let at = if chat { Some(target?) } else { None };
        let approved = files && plan.as_ref().is_some_and(overwrite);
        if screen && files && plan.as_ref().is_some_and(|p| p.conflicts.is_some()) && !approved {
            return Ok(());
        }
        if chat {
            session.check_rewind()?;
        }
        let files_kept = !files && (plan.is_some() || !problem.is_empty());
        if files {
            plan.take()
                .context("No matching changes")?
                .commit(&session.dir, approved)?;
        }
        if let Some(at) = at {
            session.rewind(index, point, at, files_kept)?;
            if screen {
                terminal::replay(
                    session,
                    skills::menu(self.store, session.project_sources(self.store)?.as_ref())?,
                    crate::config::settings(self.store)?["show_thinking"] == "full",
                );
                terminal::input(point.draft.clone());
                let outcome = if files {
                    "conversation and files restored"
                } else {
                    "files kept"
                };
                ui_println!("Rewound to before “{first}” · {outcome}");
            } else {
                ui_println!("{}", point.text);
            }
        } else {
            if let Some(extra) = session.extra.as_object_mut() {
                extra.remove("restored_paths");
            }
            session.extra["rewind_notice"] = serde_json::json!("files");
            session.save_meta("idle")?;
            ui_println!("Restored files to before “{first}” · conversation kept");
        }
        Ok(())
    }
}
