//! Keep session identity and turn receipts independent of the transport lifetime.

// Rust guideline compliant 2026-08-12

use super::directory::{Browser, Folder};
use anyhow::{Context, Result, ensure};
use rusqlite::{Connection, OpenFlags, OptionalExtension, Row, params};
use serde_json::{Value, json};
use std::path::Path;
use uuid::Uuid;

// One host thread owns the ledger; never hold a transaction while running an agent.
pub(super) struct Ledger(Connection);

pub(super) struct Session {
    pub(super) id: String,
    pub(super) workspace: String,
    pub(super) folder: Folder,
    pub(super) title: String,
}

impl Session {
    fn read(row: &Row<'_>) -> rusqlite::Result<Self> {
        Ok(Self {
            id: row.get("session")?,
            workspace: row.get("workspace")?,
            folder: Folder {
                path: row.get::<_, String>("path")?.into(),
                dev: row.get::<_, i64>("dev")? as u64,
                ino: row.get::<_, i64>("ino")? as u64,
            },
            title: row.get("title")?,
        })
    }

    pub(super) fn summary(&self) -> Value {
        json!({"session":self.id,"workspace":self.workspace,"path":self.folder.path,"title":self.title})
    }
}

pub(super) struct Job {
    pub(super) id: String,
    pub(super) session: Session,
    pub(super) text: String,
    pub(super) bash: bool,
    pub(super) state: String,
    seq: i64,
    answer: String,
    activity: String,
    status: String,
    tools: Value,
}

impl Job {
    fn read(row: &Row<'_>) -> rusqlite::Result<Self> {
        Ok(Self {
            session: Session::read(row)?,
            id: row.get("id")?,
            text: row.get("text")?,
            bash: row.get("bash")?,
            state: row.get("state")?,
            seq: row.get("seq")?,
            answer: row.get("answer")?,
            activity: row.get("activity")?,
            status: row.get("status")?,
            tools: serde_json::from_str(&row.get::<_, String>("tools")?)
                .map_err(|_| rusqlite::Error::InvalidQuery)?,
        })
    }

    pub(super) fn snapshot(&self) -> Value {
        json!({"v":2,"type":self.state,"id":self.id,"workspace":self.session.workspace,
            "session":self.session.id,"seq":self.seq,
            "body":{"text":self.text,"answer":self.answer,"activity":self.activity,"status":self.status,"tools":self.tools}})
    }
}

const JOIN: &str = "SELECT * FROM jobs JOIN sessions USING(session)";

impl Ledger {
    pub(super) fn open(path: &Path, home: &super::Store) -> Result<Self> {
        let db = Connection::open_with_flags(
            path,
            OpenFlags::default() | OpenFlags::SQLITE_OPEN_NOFOLLOW,
        )?;
        let version: i64 = db.pragma_query_value(None, "user_version", |r| r.get(0))?;
        ensure!(
            matches!(version, 0..=2),
            "Unsupported phone database version"
        );
        db.execute_batch(
            "PRAGMA foreign_keys=ON; PRAGMA synchronous=FULL;
            BEGIN IMMEDIATE;
            CREATE TABLE IF NOT EXISTS sessions(
                session TEXT PRIMARY KEY, workspace TEXT NOT NULL, path TEXT NOT NULL,
                dev INTEGER NOT NULL, ino INTEGER NOT NULL, title TEXT NOT NULL DEFAULT '',
                request TEXT NOT NULL UNIQUE, handle TEXT NOT NULL);
            CREATE TABLE IF NOT EXISTS jobs(
                id TEXT PRIMARY KEY, session TEXT NOT NULL REFERENCES sessions,
                text TEXT NOT NULL, bash INTEGER NOT NULL, state TEXT NOT NULL DEFAULT 'accepted',
                seq INTEGER NOT NULL DEFAULT 1, answer TEXT NOT NULL DEFAULT '',
                activity TEXT NOT NULL DEFAULT 'Queued', seen INTEGER NOT NULL DEFAULT 0);
            CREATE INDEX IF NOT EXISTS history ON jobs(session);
            CREATE INDEX IF NOT EXISTS pending ON jobs(state);
            ",
        )?;
        if version < 2 {
            db.execute_batch(
                "ALTER TABLE jobs ADD COLUMN status TEXT NOT NULL DEFAULT '';
                ALTER TABLE jobs ADD COLUMN tools TEXT NOT NULL DEFAULT '[]';
                PRAGMA user_version=2;",
            )?;
        }
        db.execute_batch("COMMIT;")?;
        let ledger = Self(db);
        let uncertain = ledger
            .0
            .prepare("SELECT id FROM jobs WHERE state='progress'")?
            .query_map([], |r| r.get::<_, String>(0))?
            .collect::<rusqlite::Result<Vec<_>>>()?;
        for id in uncertain {
            ledger.recover(home, &id)?;
        }
        Ok(ledger)
    }

    pub(super) fn recover(&self, home: &super::Store, id: &str) -> Result<Value> {
        let job = self.job(id)?;
        match super::recovery::completed(home, &job) {
            Some((state, answer)) => self.update(
                id,
                state,
                &super::worker::display_answer(&answer),
                "Recovered from the Mac journal",
            ),
            None => self.update(
                id,
                "interrupted",
                &job.answer,
                "Interrupted; check for partial changes",
            ),
        }
    }

    pub(super) fn revoke(&self) -> Result<()> {
        self.0.execute("UPDATE jobs SET state='stopped',activity='Phone access revoked',seq=seq+1 WHERE state='accepted'",[])?;
        Ok(())
    }

    pub(super) fn create(&self, browser: &Browser, request: &str, handle: &str) -> Result<Session> {
        // Replay the original result even if the ephemeral browser has been recreated.
        if let Some((session, saved)) = self
            .0
            .query_row("SELECT * FROM sessions WHERE request=?", [request], |r| {
                Ok((Session::read(r)?, r.get::<_, String>("handle")?))
            })
            .optional()?
        {
            ensure!(saved == handle, "Conflicting creation request");
            return Ok(session);
        }
        let folder = browser.select(handle)?;
        let path = folder.path.to_str().context("Unsupported path")?;
        let dev = folder.dev as i64;
        let ino = folder.ino as i64;
        let workspace = self
            .0
            .query_row(
                "SELECT workspace FROM sessions WHERE path=? AND dev=? AND ino=? LIMIT 1",
                params![path, dev, ino],
                |r| r.get::<_, String>(0),
            )
            .optional()?
            .unwrap_or_else(|| Uuid::new_v4().to_string());
        let id = Uuid::new_v4().to_string();
        self.0.execute("INSERT INTO sessions(session,workspace,path,dev,ino,request,handle) VALUES(?,?,?,?,?,?,?)",
            params![id,workspace,path,dev,ino,request,handle])?;
        Ok(Session {
            id,
            workspace,
            folder,
            title: String::new(),
        })
    }

    pub(super) fn rename(
        &mut self,
        home: &crate::auth::Store,
        mut session: Session,
        title: &str,
    ) -> Result<Session> {
        let tx = self.0.transaction()?;
        tx.execute(
            "UPDATE sessions SET title=? WHERE session=?",
            params![title, session.id],
        )?;
        // A new conversation is only a reservation until the first turn.
        // Once materialized, update its native picker title under the same lock as the CLI.
        if home
            .0
            .join("phone-bindings")
            .join(&session.id)
            .try_exists()?
        {
            let dir = crate::auth::Store(home.sessions()?.join(&session.id));
            let _lock = crate::history::lock(&dir)?;
            let record = crate::history::Record::archive(&dir)?;
            ensure!(
                record.id == session.id && record.cwd == session.folder.path,
                "Session changed"
            );
            crate::history::rename(&dir, title, None)?;
        }
        tx.commit()?;
        session.title = title.to_owned();
        Ok(session)
    }

    pub(super) fn session(&self, workspace: &str, id: &str) -> Result<Session> {
        Ok(self.0.query_row(
            "SELECT * FROM sessions WHERE workspace=? AND session=?",
            [workspace, id],
            Session::read,
        )?)
    }

    pub(super) fn page(&self, session: Option<&Session>, offset: i64) -> Result<Value> {
        let mut entries = Vec::new();
        let mut next = None;
        let mut used = 0;
        let sql = match session {
            Some(_) => format!("{JOIN} WHERE session=?1 ORDER BY jobs.rowid LIMIT 65 OFFSET ?2"),
            None => "SELECT * FROM sessions ORDER BY rowid LIMIT 65 OFFSET ?2".to_owned(),
        };
        let mut query = self.0.prepare(&sql)?;
        let mut rows = query.query(params![session.map(|s| &s.id), offset])?;
        while let Some(row) = rows.next()? {
            let value = if session.is_some() {
                Job::read(row)?.snapshot()
            } else {
                Session::read(row)?.summary()
            };
            used += serde_json::to_vec(&value)?.len() + 1;
            // Leave room for the page envelope and route.
            if entries.len() == 64 || used > super::FRAME - 1024 {
                ensure!(!entries.is_empty(), "Oversized history entry");
                next = Some(offset + entries.len() as i64);
                break;
            }
            entries.push(value);
        }
        Ok(json!({"entries":entries,"next":next}))
    }

    pub(super) fn job(&self, id: &str) -> Result<Job> {
        Ok(self
            .0
            .query_row(&format!("{JOIN} WHERE id=?"), [id], Job::read)?)
    }

    pub(super) fn submit(
        &mut self,
        session: &Session,
        id: &str,
        text: &str,
        bash: bool,
    ) -> Result<Job> {
        ensure!(
            !text.trim().is_empty() && text.len() <= 8192 && !text.contains('\0'),
            "Invalid message"
        );
        let tx = self.0.transaction()?;
        let added = tx.execute(
            "INSERT INTO jobs(id,session,text,bash) VALUES(?,?,?,?) ON CONFLICT(id) DO NOTHING",
            params![id, session.id, text, bash],
        )?;
        if added != 0 {
            let pending: i64 = tx.query_row(
                "SELECT count(*) FROM jobs WHERE state='accepted'",
                [],
                |r| r.get(0),
            )?;
            ensure!(pending <= 256, "Phone queue full");
            tx.execute(
                "UPDATE sessions SET title=? WHERE session=? AND title=''",
                params![
                    crate::history::clip_title(&crate::hints::public_text(text)),
                    session.id
                ],
            )?;
        }
        tx.commit()?;
        let job = self.job(id)?;
        ensure!(
            job.session.id == session.id && job.text == text,
            "Conflicting turn ID"
        );
        Ok(job)
    }

    pub(super) fn resolve(&self, session: &Session, id: &str) -> Result<Value> {
        let job = self.job(id)?;
        ensure!(
            job.session.id == session.id
                && matches!(job.state.as_str(), "interrupted" | "resolved"),
            "Invalid interruption"
        );
        // This is explicit abandonment, not another attempt. Never replay effects.
        self.0.execute("UPDATE jobs SET state='resolved',seq=seq+1,activity='Interruption acknowledged; not rerun' WHERE id=? AND state='interrupted'",[id])?;
        Ok(self.job(id)?.snapshot())
    }

    pub(super) fn pending(&self) -> Result<Vec<Job>> {
        Ok(self
            .0
            .prepare(&format!(
                "{JOIN} WHERE state='accepted' AND NOT EXISTS (SELECT 1 FROM jobs AS earlier WHERE earlier.session=jobs.session AND earlier.state='interrupted') ORDER BY jobs.rowid"
            ))?
            .query_map([], Job::read)?
            .collect::<rusqlite::Result<Vec<_>>>()?)
    }

    pub(super) fn update(
        &self,
        id: &str,
        state: &str,
        answer: &str,
        activity: &str,
    ) -> Result<Value> {
        self.record(
            id,
            &json!({"type":state,"answer":answer,"activity":activity}),
        )
    }

    pub(super) fn record(&self, id: &str, event: &Value) -> Result<Value> {
        let state = event["type"].as_str().context("Missing job state")?;
        let mut job = self.job(id)?;
        if let Some(status) = event["status"].as_str() {
            job.status = status.chars().take(384).collect();
        }
        if let Some(tools) = event["tools"].as_array() {
            ensure!(
                tools.len() <= 16 && serde_json::to_vec(tools)?.len() <= 4096,
                "Unexpected tool data"
            );
            job.tools = Value::Array(tools.clone());
        }
        if state != "progress"
            && let Some(tools) = job.tools.as_array_mut()
        {
            for tool in tools.iter_mut().filter(|t| t["state"] == "running") {
                tool["state"] = json!("stopped");
            }
        }
        let answer = event["answer"].as_str().unwrap_or_default();
        let activity = event["activity"].as_str().unwrap_or_default();
        ensure!(
            matches!(job.state.as_str(), "accepted" | "progress"),
            "Turn already finished"
        );
        job.state = state.to_owned();
        job.seq += 1;
        job.answer = answer.to_owned();
        job.activity = activity.chars().take(160).collect();
        // Preserve the full answer in Coder's native journal. Never split a UTF-8
        // character, or make an oversized answer block reconnecting to this session.
        while serde_json::to_vec(&job.snapshot())?.len() >= super::FRAME - 1024 {
            ensure!(job.answer.len() > 128, "Oversized receipt");
            let end = job.answer.floor_char_boundary(job.answer.len() * 3 / 4);
            job.answer.truncate(end);
            job.answer.push_str("\n… [Full output in the Mac session]");
        }
        self.0.execute(
            "UPDATE jobs SET state=?,seq=?,answer=?,activity=?,status=?,tools=? WHERE id=?",
            params![
                job.state,
                job.seq,
                job.answer,
                job.activity,
                job.status,
                serde_json::to_string(&job.tools)?,
                id
            ],
        )?;
        Ok(job.snapshot())
    }

    pub(super) fn seen(&self, session: &Session, id: &str) -> Result<()> {
        ensure!(self.0.execute("UPDATE jobs SET seen=1 WHERE id=? AND session=? AND state NOT IN ('accepted','progress')",[id,&session.id])?==1,"Unknown result");
        Ok(())
    }
}
