//! Bootstrap a private team hub and borrow the default Colima Docker profile.
//!
//! Never change contexts, delete VMs, or prune shared Docker storage.

// Rust guideline compliant 2026-08-12

use super::{
    Archive, Command, Context, Path, PathBuf, Result, Stdio, coordinator, ensure,
    experiment::Experiment,
};
use std::{env, process::Child, time::Duration};

// Official Rust 1.100.1 slim-bookworm manifest, not a mutable tag.
const IMAGE: &str = "rust@sha256:47145dcd375f5f2a29b245a79009b5a341c6001cf42e9bff5f5e5ab9f4abf16a";

#[derive(clap::Args)]
pub(super) struct Settings {
    /// Paid inference instead of the scripted local rehearsal.
    #[arg(long, requires = "max_cost_usd")]
    live: bool,
    /// Live authentication: api-key (default) or Coder’s existing shared Codex login.
    #[arg(long, requires = "live", value_enum)]
    auth: Option<super::login::Route>,
    /// Per-worker stop threshold, not a hard cap.
    #[arg(long, requires = "live")]
    max_cost_usd: Option<f64>,
    #[command(flatten)]
    pub(super) selection: super::registry::Selection,
}

fn tool(name: &str) -> Command {
    let mut cmd = Command::new(name);
    cmd.env_clear()
        .env("HOME", env::var_os("HOME").unwrap_or_default())
        .env("PATH", env::var_os("PATH").unwrap_or_default())
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null());
    cmd
}
fn read(cmd: &mut Command) -> Result<String> {
    let output = cmd.stdout(Stdio::piped()).output()?;
    ensure!(output.status.success(), "Lab tool failed");
    Ok(String::from_utf8(output.stdout)?.trim().to_owned())
}
struct Resources {
    socket: PathBuf,
    started: bool,
    pulled: bool,
    team: Option<Child>,
    tmp: tempfile::TempDir,
}
impl Resources {
    fn docker(&self, args: &[&str]) -> Command {
        let mut cmd = tool("docker");
        cmd.arg("--config")
            .arg(self.tmp.path())
            .arg("--host")
            .arg(format!("unix://{}", self.socket.display()))
            .args(args);
        cmd
    }
    fn setup(&mut self, log: &Experiment) -> Result<String> {
        let profiles = read(tool("colima").args(["list", "--json"]))?;
        let profile = serde_json::Deserializer::from_str(&profiles)
            .into_iter::<serde_json::Value>()
            .filter_map(Result::ok)
            .find(|p| p["name"] == "default" && p["runtime"] == "docker")
            .context("Expected default Colima Docker profile")?;
        match profile["status"].as_str() {
            Some("Running") => log.log("colima_borrowed")?,
            Some("Stopped") => {
                ensure!(
                    tool("colima")
                        .args([
                            "start",
                            "default",
                            "--activate=false",
                            "--save-config=false",
                            "--ssh-config=false"
                        ])
                        .status()?
                        .success(),
                    "Colima startup failed"
                );
                self.started = true;
                log.log("colima_started")?;
            }
            _ => anyhow::bail!("Unknown profile state"),
        }
        let images = read(&mut self.docker(&["image", "ls", "--no-trunc", "--quiet"]))?;
        let expected = IMAGE
            .strip_prefix("rust@")
            .context("Missing image digest")?;
        if !images.lines().any(|id| id == expected) {
            ensure!(
                self.docker(&["pull", IMAGE]).status()?.success(),
                "Pinned Rust image unavailable"
            );
            self.pulled = true;
            log.log("rust_image_pulled")?;
        } else {
            log.log("rust_image_borrowed")?;
        }
        let image = read(&mut self.docker(&["image", "inspect", expected, "--format", "{{.Id}}"]))?;
        ensure!(image == expected, "Image mismatch");
        let socket = self.tmp.path().join("team.sock");
        self.team = Some(
            tool("team")
                .arg("--socket")
                .arg(&socket)
                .args(["hub", "--no-browser"])
                .spawn()?,
        );
        for _ in 0..100 {
            if socket.exists() {
                log.log("team_ready")?;
                return Ok(image);
            }
            std::thread::sleep(Duration::from_millis(50));
        }
        anyhow::bail!("Team failed to start")
    }
    fn release(&mut self) -> Result<()> {
        if let Some(mut hub) = self.team.take() {
            let _ = hub.kill();
            hub.wait()?;
        }
        if self.pulled {
            ensure!(
                self.docker(&["image", "rm", IMAGE]).status()?.success(),
                "Image still in use"
            );
            self.pulled = false;
        }
        if self.started {
            ensure!(
                read(&mut self.docker(&["ps", "-q"]))?.is_empty(),
                "Other workloads active"
            );
            ensure!(
                tool("colima").args(["stop", "default"]).status()?.success(),
                "Could not stop Colima"
            );
            self.started = false;
        }
        Ok(())
    }
}
impl Drop for Resources {
    fn drop(&mut self) {
        let _ = self.release();
    }
}

pub(super) fn execute(
    a: &Archive,
    command: &super::Operation,
    job: Option<&super::registry::Job>,
) -> Result<()> {
    let _guard = super::File::open(a.root.parent().context("Archive parent")?)?;
    _guard.try_lock()?;
    let base = Path::new("benchmarks/experiments");
    super::directory(Path::new("benchmarks"), false)?;
    let fresh = !matches!(command, super::Operation::Teardown);
    if !fresh {
        ensure!(
            a.root.join("coordinator.json").is_file(),
            "No coordinated run"
        );
    }
    let log = Experiment::start(a, base, fresh)?;
    let operation = match command {
        super::Operation::Lab(settings) => managed(a, &log, settings, job.context("Missing task")?),
        super::Operation::Run(opts) => coordinator::run(a, opts, job.context("Missing task")?),
        super::Operation::Teardown => Ok(()),
        _ => anyhow::bail!("Unknown lab command"),
    };
    if operation.is_err() {
        log.log("operation_failed")?;
    }
    let cleanup = log.teardown(a);
    if cleanup.is_err() {
        log.log("cleanup_blocked")?;
    }
    operation.and(cleanup)
}

fn managed(
    a: &Archive,
    log: &Experiment,
    settings: &Settings,
    job: &super::registry::Job,
) -> Result<()> {
    if settings.live {
        ensure!(
            settings
                .max_cost_usd
                .is_some_and(|n| n.is_finite() && n > 0.),
            "Missing live guard"
        );
    }
    let socket = PathBuf::from(env::var_os("HOME").context("Missing HOME")?)
        .join(".colima/default/docker.sock");
    let mut runtime = Resources {
        socket,
        started: false,
        pulled: false,
        team: None,
        tmp: tempfile::Builder::new()
            .prefix("coder-lab-")
            .tempdir_in("/tmp")?,
    };
    let setup = runtime.setup(log);
    let result = setup.and_then(|image| {
        log.log("dispatching_four_policies")?;
        coordinator::run(
            a,
            &coordinator::Options {
                live: settings.live,
                auth: settings.auth,
                max_cost_usd: settings.max_cost_usd,
                selection: settings.selection.clone(),
                docker_socket: Some(runtime.socket.clone()),
                image: Some(image),
                team_socket: Some(runtime.tmp.path().join("team.sock")),
            },
            job,
        )
    });
    let released = runtime.release();
    log.log(if released.is_ok() {
        "runtime_released"
    } else {
        "runtime_cleanup_blocked"
    })?;
    result.and(released)
}
