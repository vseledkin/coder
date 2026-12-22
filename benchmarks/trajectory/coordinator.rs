//! Coordinate one four-policy pilot. Default to a scripted loopback drill.

// Rust guideline compliant 2026-08-12

use super::{
    Archive, Command, Context, EFFORT, Grade, MODEL, POLICIES, PathBuf, Result, Stdio, directory,
    ensure, fs, json, peer::Peer, sandbox::Docker, save, task,
};
use serde::{Deserialize, Serialize};
#[cfg(test)]
use serde_json::Value;
use std::{
    env,
    os::unix::fs::DirBuilderExt,
    sync::{
        Arc,
        atomic::{AtomicBool, Ordering},
    },
    time::{Duration, Instant},
};
use tiny_http::{Header, Response, Server};

#[derive(clap::Args)]
pub(super) struct Options {
    /// Submit real OpenAI Responses requests. Requires isolation and a spending guard.
    #[arg(long, requires_all=["max_cost_usd","image","docker_socket","team_socket"])]
    pub(super) live: bool,
    /// Select live authentication. Codex uses Coder’s existing shared ChatGPT link.
    #[arg(long, requires = "live", value_enum)]
    pub(super) auth: Option<super::login::Route>,
    /// Per-session USD stop threshold checked before calls; not a hard ceiling.
    #[arg(long, requires = "live")]
    pub(super) max_cost_usd: Option<f64>,
    /// Local Rust toolchain image ID, sha256:... . No pulls.
    #[arg(long, requires = "docker_socket")]
    pub(super) image: Option<String>,
    #[arg(long, requires = "image")]
    pub(super) docker_socket: Option<PathBuf>,
    /// Existing team hub. Only fixed lifecycle events leave the coordinator.
    #[arg(long)]
    pub(super) team_socket: Option<PathBuf>,
    #[command(flatten)]
    pub(super) selection: super::registry::Selection,
}

#[derive(Serialize, Deserialize, Clone, PartialEq, Eq, Hash)]
pub(super) struct Profile {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(super) task: Option<super::registry::Identity>,
    pub(super) live: bool,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub(super) auth: Option<super::login::Route>,
    pub(super) turns: u32,
    pub(super) timeout_s: u64,
    pub(super) threshold: Option<String>,
    pub(super) image: Option<String>,
}

fn notify(opts: &Options, policy: &str, event: &str) -> Result<()> {
    if let Some(socket) = &opts.team_socket {
        ensure!(
            Command::new("team")
                .env_clear()
                .env("PATH", env::var_os("PATH").unwrap_or_default())
                .arg("--socket")
                .arg(socket)
                .args(["send", "--from", policy, "--to", "benchmark", event])
                .stdin(Stdio::null())
                .stdout(Stdio::null())
                .stderr(Stdio::null())
                .status()?
                .success(),
            "Team hub unavailable"
        );
    }
    Ok(())
}

// Each scripted prompt applies its own reviewed source and finishes normally.
fn loopback(driver: &task::Driver) -> Result<String> {
    let server = Server::http("127.0.0.1:0").map_err(|_| anyhow::anyhow!("Local listener"))?;
    let url = format!("http://{}", server.server_addr());
    let mut outputs = Vec::new();
    for stage in 0..=driver.earlier.len() {
        let mut command = String::new();
        for (name, source) in driver.reference(stage)? {
            if name.starts_with("src/") {
                command.push_str(&format!("cat > {name} <<'RUST'\n{source}RUST\n"));
            }
        }
        outputs.push(json!({"type":"function_call","name":"bash","call_id":format!("calibration-{stage}"),"arguments":json!({"command":command,"description":"Apply the fixed synthetic calibration patch"}).to_string()}));
        outputs.push(json!({"type":"message","role":"assistant","content":[{"type":"output_text","text":"Synthetic calibration only"}]}));
    }
    std::thread::spawn(move || {
        for (n, output) in outputs.into_iter().enumerate() {
            let Ok(Some(request)) = server.recv_timeout(Duration::from_secs(30)) else {
                break;
            };
            let body = json!({"status":"completed","output":[output],"usage":{"input_tokens":3000,"input_tokens_details":{"cached_tokens":if n==0 {0} else {1024}},"output_tokens":30}});
            let header =
                Header::from_bytes("Content-Type", "application/json").expect("Static HTTP header");
            if request
                .respond(Response::from_string(body.to_string()).with_header(header))
                .is_err()
            {
                break;
            }
        }
    });
    Ok(url)
}

fn decide(registered: bool, ended: bool, score: Option<(bool, bool)>) -> Option<Grade> {
    if !registered {
        return None;
    }
    Some(match (ended, score) {
        (false, _) => Grade::Interrupted,
        (_, None) => Grade::Unscored,
        (_, Some((true, true))) => Grade::Passed,
        _ => Grade::Failed,
    })
}

struct Batch<'a> {
    archive: &'a Archive,
    options: &'a Options,
    login: Option<super::login::Login>,
    docker: Option<Docker>,
    stop: Arc<AtomicBool>,
    job: &'a super::registry::Job,
    starter: task::Workspace,
}

impl Batch<'_> {
    fn attempt(&self, policy: &str) -> Result<()> {
        let a = self.archive;
        let opts = self.options;
        let job = self.job;
        let driver = job.driver;
        let root = a.root.join("work").join(policy);
        let home = root.join("home");
        let work = root.join("candidate");
        let shadow = root.join("cwd");
        let bin = root.join("bin");
        for d in [&root, &home, &work, &shadow, &bin] {
            directory(d, true)?;
        }
        task::write(&work, &self.starter)?;
        save(
            &home.join("config.json"),
            &json!({"request_max_retries":0,"stream_max_retries":0,"unbounded_connection_retries":false}),
        )?;
        let mut cmd = Command::new(&a.coder);
        cmd.env_clear()
            .env("HOME", &home)
            .env("CODER_HOME", &home)
            .args([
                "--context-policy",
                policy,
                "--max-turns",
                &super::registry::budget(job.turns, driver.earlier.len() + 1).to_string(),
                "--timeout-s",
                &job.timeout_s.to_string(),
            ]);
        let cwd = if let Some(docker) = &self.docker {
            std::os::unix::fs::symlink(env::current_exe()?, bin.join("bash"))?;
            docker.configure(&mut cmd, &work);
            cmd.env("PATH", &bin);
            &shadow
        } else {
            ensure!(!opts.live, "Live execution requires isolation");
            cmd.env("PATH", "/usr/bin:/bin");
            &work
        };
        if let Some(login) = &self.login {
            login.configure(&mut cmd, &home)?;
            cmd.args([
                "--max-cost-usd",
                &opts.max_cost_usd.context("Missing guard")?.to_string(),
            ]);
        } else {
            cmd.args(["--auth", "none", "--api-base", &loopback(driver)?]);
        }
        cmd.current_dir(cwd).args([
            "acp",
            "--allow-bash",
            "--provider",
            "openai-responses",
            "--model",
            MODEL,
            "--effort",
            EFFORT,
        ]);
        let mut peer = Peer::spawn(&mut cmd, Duration::from_secs(job.timeout_s + 10))?;
        peer.send(1, "initialize", json!({"protocolVersion":1}))?;
        peer.until(1, &self.stop)?;
        peer.send(2, "session/new", json!({"cwd":cwd,"mcpServers":[]}))?;
        let session = peer.until(2, &self.stop)?;
        let sid = session["sessionId"].as_str().context("No ACP session")?;
        notify(opts, policy, "ready")?;
        a.begin(policy, sid, Some(driver.fingerprint(&self.starter)))?;
        // From registration onward never return before stopping the writer and sealing.
        let start = Instant::now();
        if !driver.earlier.is_empty() {
            peer.constrain(start + Duration::from_secs(job.timeout_s));
        }
        let mut earlier = Vec::new();
        let mut hashes = Vec::new();
        let mut completed = 0;
        let exchange = (|| -> Result<()> {
            for (i, prompt) in driver.prompts().enumerate() {
                ensure!(
                    !self.stop.load(Ordering::Relaxed)
                        && start.elapsed() < Duration::from_secs(job.timeout_s),
                    "Interrupted"
                );
                let id = 3 + i as u64;
                peer.send(
                    id,
                    "session/prompt",
                    json!({"sessionId":sid,"prompt":[{"type":"text","text":prompt.trim_end()}]}),
                )?;
                ensure!(
                    peer.until(id, &self.stop)?["stopReason"] == "end_turn",
                    "Incomplete prompt"
                );
                completed += 1;
                if i < driver.earlier.len() {
                    // Capture while the peer is idle. Never mount historical submissions
                    // in the worker, or run untrusted tests until the writer has stopped.
                    let files = driver.candidate(&work)?;
                    let path = a.slot(policy)?.join(format!("checkpoint-{i}.json"));
                    save(&path, &files)?;
                    hashes.push(super::digest(&path)?);
                    earlier.push(files);
                }
            }
            Ok(())
        })();
        let elapsed = start.elapsed().as_millis();
        drop(peer);
        let ended = exchange.is_ok();
        let mut outcome = json!({"wall_ms":elapsed,"ended":ended});
        if !driver.earlier.is_empty() {
            outcome["completed_prompts"] = json!(completed);
            outcome["checkpoint_digests"] = json!(hashes);
        }
        let mut checkpoints = Vec::new();
        let score = if ended {
            driver
                .candidate(&work)
                .and_then(|files| {
                    outcome["candidate_sha256"] = json!(driver.fingerprint(&files));
                    let command = |root: &std::path::Path| match &self.docker {
                        Some(d) => d.command(root, true),
                        None => task::local(root),
                    };
                    for (i, previous) in earlier.iter().enumerate() {
                        checkpoints.push(driver.checkpoint(i, previous, command, &a.root)?);
                    }
                    if !checkpoints.is_empty() {
                        outcome["checkpoints"] = json!(checkpoints);
                    }
                    driver.grade_at(&files, command, &a.root)
                })
                .ok()
        } else {
            None
        };
        let checks = score.as_ref().map(|s| {
            outcome["public"] = json!(s.public);
            outcome["checks"] = json!(s.matches());
            (
                s.public,
                s.passed() && super::accepts(driver.earlier.len(), &checkpoints),
            )
        });
        let grade = decide(true, ended, checks).expect("Registered attempt");
        a.seal_with(policy, grade, Some(outcome))?;
        notify(opts, policy, "sealed")?;
        let (_, _, e) = a.check(policy)?;
        ensure!(
            e.recorded()
                && e.accounted()
                && e.requests.len() <= job.turns as usize
                && grade != Grade::Unscored,
            "Invalid evidence"
        );
        Ok(())
    }
}

pub(super) fn run(a: &Archive, opts: &Options, job: &super::registry::Job) -> Result<()> {
    let driver = job.driver;
    ensure!(
        fs::read_dir(&a.root)?.all(|e| e.is_ok_and(|e| e.file_name() == "experiment.json")),
        "Use a fresh batch"
    );
    let login = opts
        .live
        .then(|| {
            super::login::Login::prepare(
                opts.auth.unwrap_or_default(),
                opts.max_cost_usd,
                &a.home,
                &a.coder,
            )
        })
        .transpose()
        .inspect_err(|_| {
            eprintln!(
                "Live preflight failed: check the selected login, model, effort and spending guard."
            )
        })?;
    let docker = if opts.image.is_some() {
        ensure!(
            !nix::unistd::getuid().is_root() && !a.root.to_string_lossy().contains(':'),
            "Unsafe live environment"
        );
        let client = env::split_paths(&env::var_os("PATH").unwrap_or_default())
            .map(|p| p.join("docker"))
            .find(|p| p.is_file())
            .context("Docker unavailable")?;
        let docker = Docker {
            client,
            socket: opts.docker_socket.clone().context("Missing socket")?,
            image: opts.image.clone().context("Missing image")?,
        };
        docker.check()?;
        ensure!(
            driver
                .grade_at(
                    &driver.fixture(&[])?,
                    |root| docker.command(root, true),
                    &a.root
                )?
                .passed(),
            "Isolated grader unavailable"
        );
        for i in 0..driver.earlier.len() {
            ensure!(
                driver.checkpoint(
                    i,
                    &driver.reference(i)?,
                    |root| docker.command(root, true),
                    &a.root
                )?,
                "Isolated checkpoint grader unavailable"
            );
        }
        Some(docker)
    } else {
        None
    };
    notify(opts, "coordinator", "starting")?;
    let stop = Arc::new(AtomicBool::new(false));
    for sig in [signal_hook::consts::SIGINT, signal_hook::consts::SIGTERM] {
        signal_hook::flag::register(sig, stop.clone())?;
    }
    let profile = Profile {
        task: Some(job.identity.clone()),
        live: opts.live,
        auth: opts.live.then(|| opts.auth.unwrap_or_default()),
        turns: job.turns,
        timeout_s: job.timeout_s,
        threshold: opts.max_cost_usd.map(|v| v.to_string()),
        image: opts.image.clone(),
    };
    save(&a.root.join("coordinator.json"), &profile)?;
    fs::DirBuilder::new()
        .mode(0o700)
        .create(a.root.join("work"))?;
    let batch = Batch {
        archive: a,
        options: opts,
        login,
        job,
        docker,
        stop,
        starter: driver.fixture(driver.defects)?,
    };
    let ok = std::thread::scope(|scope| {
        let workers = POLICIES.map(|policy| scope.spawn(|| batch.attempt(policy)));
        workers
            .map(|w| w.join().is_ok_and(|r| r.is_ok()))
            .into_iter()
            .all(|v| v)
    });
    let complete = a.report()?;
    ensure!(ok && complete, "Incomplete pilot");
    Ok(())
}

#[cfg(test)]
#[test]
fn decisions() -> Result<()> {
    let mut rows = Vec::new();
    for bits in 0..32 {
        let [registered, ended, public, probes, scored] = [16, 8, 4, 2, 1].map(|b| bits & b != 0);
        let grade = decide(registered, ended, scored.then_some((public, probes)));
        rows.push(
            [
                registered,
                grade.is_some(),
                grade == Some(Grade::Passed),
                grade == Some(Grade::Failed),
                grade == Some(Grade::Interrupted),
                grade == Some(Grade::Unscored),
            ]
            .map(u8::from),
        );
    }
    if let Some(dir) = env::var_os("CODER_TEST_RECEIPTS") {
        save(
            &std::path::Path::new(&dir).join("coordinatorDecisions.json"),
            &rows,
        )?;
    }
    Ok(())
}

#[cfg(test)]
#[test]
#[ignore = "requires Coder; covered by make benchmark and the conformance gate"]
fn matched_drill() -> Result<()> {
    let home = tempfile::tempdir()?;
    let coder = PathBuf::from(env::var_os("CODER_TRAJECTORY_BINARY").context("Missing binary")?);
    let options = Options {
        live: false,
        auth: None,
        max_cost_usd: None,
        image: None,
        docker_socket: None,
        team_socket: None,
        selection: Default::default(),
    };
    let selected = |turns| {
        super::registry::jobs(&super::registry::Selection {
            turns: Some(turns),
            timeout_s: Some(60),
            ..Default::default()
        })
        .map(|mut j| j.remove(0))
    };
    let driver = selected(2)?.driver;
    let completed = Archive::new(home.path(), "completed".into(), &coder)?;
    run(&completed, &options, &selected(2)?)?;
    assert!(run(&completed, &options, &selected(2)?).is_err());
    let stopped = Archive::new(home.path(), "limited".into(), &coder)?;
    run(&stopped, &options, &selected(1)?)?;
    for policy in POLICIES {
        let (plan, grade, e) = completed.check(policy)?;
        assert!(grade == Grade::Passed && e.accounted());
        assert_eq!(plan.profile.map(|p| p.live), Some(false));
        assert_eq!(e.requests.len(), 2);
        assert_eq!(
            e.outcome.context("Missing grade")?["checks"],
            json!(vec![true; driver.expected.len()])
        );
        let (_, grade, e) = stopped.check(policy)?;
        assert!(grade == Grade::Interrupted && e.accounted());
        assert_eq!(e.requests.len(), 1);
    }
    // The teardown checks touch only a disposable synthetic batch.
    let logs = tempfile::tempdir()?;
    let record = super::experiment::Experiment::start(&completed, logs.path(), false)?;
    let work = completed.root.join("work");
    let (_, plan) = completed.plan("full")?;
    let journal = work
        .join("full/home/sessions")
        .join(&plan.session)
        .join("log/journal.jsonl");
    let original = fs::read(&journal)?;
    fs::write(&journal, b"changed after sealing")?;
    assert!(record.teardown(&completed).is_err());
    assert!(work.is_dir());
    fs::write(&journal, original)?;
    fs::write(work.join("not-owned"), b"unrelated")?;
    assert!(record.teardown(&completed).is_err());
    assert!(work.join("not-owned").is_file());
    fs::remove_file(work.join("not-owned"))?;
    record.teardown(&completed)?;
    record.teardown(&completed)?;
    assert!(!work.exists());
    assert!(completed.root.join("submissions.json").is_file());
    let id: String =
        serde_json::from_reader(super::open(&completed.root.join("experiment.json"))?)?;
    let reports = logs.path().join(id);
    let text = fs::read_to_string(reports.join("results.json"))?;
    assert!(!text.contains(&plan.session) && !text.contains(driver.prompt.trim()));
    let report: Value = serde_json::from_str(&text)?;
    assert_eq!(report["attempts"].as_array().map(Vec::len), Some(4));
    assert_eq!(report["schema"], 2);
    assert_eq!(report["identity"], json!(selected(2)?.identity));
    assert!(fs::read_to_string(reports.join("journal.jsonl"))?.contains("scratch_removed"));
    let limited = super::experiment::Experiment::start(&stopped, logs.path(), false)?;
    limited.teardown(&stopped)?;
    assert!(completed.report()? && stopped.report()?);
    assert!(super::observe::compare(&[completed, stopped]).is_err());
    Ok(())
}

#[cfg(test)]
#[test]
fn require_live_guards() {
    use clap::Parser;
    let parse = |args: &[&str]| {
        super::Args::try_parse_from(
            ["trajectory", "--batch", "x", "run"]
                .into_iter()
                .chain(args.iter().copied()),
        )
    };
    assert!(parse(&[]).is_ok());
    assert!(parse(&["--task", "001", "--suite", "core"]).is_err());
    assert!(parse(&["--live"]).is_err());
    assert!(parse(&["--auth", "codex"]).is_err());
    assert!(parse(&["--turns", "71"]).is_err());
    assert!(parse(&["--max-cost-usd", "1"]).is_err());
    assert!(
        parse(&[
            "--live",
            "--max-cost-usd",
            "1",
            "--image",
            "id",
            "--docker-socket",
            "socket"
        ])
        .is_err()
    );
}

#[cfg(test)]
#[test]
#[ignore = "requires Coder; covered by make benchmark and the conformance gate"]
fn migration_drill() -> Result<()> {
    let home = tempfile::tempdir()?;
    let coder = PathBuf::from(env::var_os("CODER_TRAJECTORY_BINARY").context("Missing binary")?);
    let options = Options {
        live: false,
        auth: None,
        max_cost_usd: None,
        image: None,
        docker_socket: None,
        team_socket: None,
        selection: Default::default(),
    };
    let selected = |turns| {
        super::registry::jobs(&super::registry::Selection {
            task: Some("003".into()),
            turns: Some(turns),
            timeout_s: Some(90),
            ..Default::default()
        })
        .map(|mut v| v.remove(0))
    };
    let a = Archive::new(home.path(), "migration".into(), &coder)?;
    run(&a, &options, &selected(10)?)?;
    for policy in POLICIES {
        let (_, grade, e) = a.check(policy)?;
        assert!(grade == Grade::Passed && e.accounted());
        assert_eq!(e.requests.len(), 10);
        assert_eq!(e.completed, 5);
        let outcome = e.outcome.context("No stage results")?;
        assert_eq!(outcome["checkpoints"], json!(vec![true; 4]));
    }
    let logs = tempfile::tempdir()?;
    let record = super::experiment::Experiment::start(&a, logs.path(), false)?;
    record.teardown(&a)?;
    let id: String = serde_json::from_reader(super::open(&a.root.join("experiment.json"))?)?;
    let report: Value =
        serde_json::from_reader(super::open(&logs.path().join(id).join("results.json"))?)?;
    assert_eq!(report["attempts"][0]["checkpoints"], json!(vec![true; 4]));
    assert!(report["attempts"][0].get("checkpoint_digests").is_none());
    let path = a.slot("core")?.join("checkpoint-1.json");
    let original = fs::read(&path)?;
    fs::write(&path, b"altered synthetic submission")?;
    assert!(a.check("core").is_err());
    fs::write(path, original)?;
    assert!(a.check("core").is_ok());
    let stopped = Archive::new(home.path(), "migration-stopped".into(), &coder)?;
    run(&stopped, &options, &selected(5)?)?;
    for policy in POLICIES {
        let (_, grade, e) = stopped.check(policy)?;
        assert!(grade == Grade::Interrupted && e.accounted());
        assert_eq!((e.completed, e.requests.len()), (0, 1));
    }
    Ok(())
}
