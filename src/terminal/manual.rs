//! Run a user's shell alongside an active turn, with independent cancellation and output.

// Rust guideline compliant 2026-08-12

use super::{Entry, Input, Origin, Screen, UPDATES, Update};
use std::{
    sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
        mpsc,
    },
    thread,
};

pub(super) struct Job {
    cancel: Arc<AtomicBool>,
    updates: mpsc::Receiver<Update>,
    worker: Option<thread::JoinHandle<Option<String>>>,
    session: String,
}

impl Job {
    pub(super) fn cancel(&self) {
        self.cancel.store(true, Ordering::Relaxed);
    }
}

impl Drop for Job {
    fn drop(&mut self) {
        if let Some(worker) = self.worker.take() {
            self.cancel();
            let _ = worker.join();
        }
    }
}

impl Screen {
    pub(super) fn start_manual(&mut self, text: String) {
        let (Some(settings), Some(dir), Some(session)) = (
            self.shell.clone(),
            self.status.shell_dir.clone(),
            self.session_id.clone(),
        ) else {
            self.log.push(Entry::Note(
                "Start with --allow-bash to run commands.".into(),
                true,
            ));
            return;
        };
        let cancel = Arc::new(AtomicBool::new(false));
        let flag = Arc::clone(&cancel);
        let (tx, updates) = mpsc::channel();
        let worker = thread::spawn(move || {
            UPDATES.replace(Some(tx));
            crate::shell::manual(&text, Some(&dir), &settings.start(flag))
        });
        self.foreground = Some(Job {
            cancel,
            updates,
            worker: Some(worker),
            session,
        });
    }

    pub(super) fn poll_manual(&mut self, tx: &mpsc::Sender<Input>) -> bool {
        let Some(mut job) = self.foreground.take() else {
            return false;
        };
        // Check for completion before draining so the last output cannot be lost.
        let done = job.worker.as_ref().is_some_and(|w| w.is_finished());
        let mut dirty = false;
        for update in job.updates.try_iter() {
            dirty = true;
            match update {
                Update::Tool(step) => self.log.foreground(step),
                Update::ToolProgress(s) => self.log.update_foreground(s, false),
                Update::ToolEnd(s) => self.log.update_foreground(s, true),
                other => {
                    self.update(other);
                }
            }
        }
        if !done {
            self.foreground = Some(job);
            return dirty;
        }
        let result = job.worker.take().expect("active shell worker").join();
        match result {
            Err(_) => {
                self.log.update_foreground("[stopped]".into(), true);
                self.log
                    .push(Entry::Note("Manual command failed".into(), true));
            }
            Ok(Some(text)) if !job.cancel.load(Ordering::Relaxed) => {
                if self.busy.is_some() {
                    self.queued.lines().push_back(Input {
                        origin: Origin::Shell,
                        ..text.into()
                    });
                    self.log.push(Entry::Note("The model will see this output at its next step (!! runs without sharing).".into(), true));
                } else {
                    // The provider finished first. Reclaim the session lock on
                    // the main thread before writing any idle context.
                    let _ = tx.send(Input {
                        origin: Origin::Context(job.session.clone()),
                        ..text.into()
                    });
                }
            }
            _ => (),
        }
        true
    }
}
