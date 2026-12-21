//! Run live tool calls and grading in separate networkless Rust containers.
//!
//! The only executable in the ACP PATH is a symlink named bash to this
//! runner. Model text is one argument to the container shell, never host code.

// Rust guideline compliant 2026-08-12

use super::{Command, Path, PathBuf, Result, ensure, fingerprint};
use std::{
    env,
    os::unix::{fs::FileTypeExt, process::CommandExt},
};

pub(super) struct Docker {
    pub(super) client: PathBuf,
    pub(super) socket: PathBuf,
    pub(super) image: String,
}

impl Docker {
    pub(super) fn check(&self) -> Result<()> {
        ensure!(
            self.client.is_absolute() && self.client.is_file(),
            "Docker path"
        );
        ensure!(
            self.socket.is_absolute() && self.socket.metadata()?.file_type().is_socket(),
            "Local Docker socket"
        );
        ensure!(
            self.image.strip_prefix("sha256:").is_some_and(fingerprint),
            "Use immutable local image ID"
        );
        Ok(())
    }

    pub(super) fn command(&self, work: &Path, grade: bool) -> Command {
        let mut cmd = Command::new(&self.client);
        let mode = if grade { "ro" } else { "rw" };
        cmd.env_clear()
            .env("HOME", "/var/empty")
            .arg("--host")
            .arg(format!("unix://{}", self.socket.display()))
            .args([
                "run",
                "--rm",
                "--pull=never",
                "--network=none",
                "--read-only",
                "--cap-drop=ALL",
                "--security-opt=no-new-privileges",
                "--pids-limit=128",
                "--memory=1g",
                "--cpus=2",
                "--log-driver=none",
                "--tmpfs=/tmp:rw,exec,nosuid,size=512m",
                "--env=HOME=/tmp",
                "--env=CARGO_TARGET_DIR=/tmp/target",
                "--env=CARGO_NET_OFFLINE=true",
                "--user",
            ])
            .arg(format!(
                "{}:{}",
                nix::unistd::getuid(),
                nix::unistd::getgid()
            ))
            .arg("--volume")
            .arg(format!("{}:/work:{mode}", work.display()))
            .args([
                "--workdir=/work",
                "--entrypoint=/usr/bin/timeout",
                &self.image,
                "-k",
                "2s",
                "90s",
            ]);
        if grade {
            cmd.arg("cargo");
        } else {
            cmd.args(["/bin/bash", "--noprofile", "-c"]);
        }
        cmd
    }

    pub(super) fn configure(&self, cmd: &mut Command, work: &Path) {
        cmd.env("BENCH_CLIENT", &self.client)
            .env("BENCH_SOCKET", &self.socket)
            .env("BENCH_IMAGE", &self.image)
            .env("BENCH_WORK", work);
    }
}

pub(super) fn shell() -> Result<()> {
    let args: Vec<_> = env::args_os().skip(1).collect();
    ensure!(
        args.len() == 2 && args[0] == "-lc",
        "Unexpected shell invocation"
    );
    let docker = Docker {
        client: env::var("BENCH_CLIENT")?.into(),
        socket: env::var("BENCH_SOCKET")?.into(),
        image: env::var("BENCH_IMAGE")?,
    };
    docker.check()?;
    let work = PathBuf::from(env::var("BENCH_WORK")?);
    ensure!(
        work.is_absolute() && work.is_dir() && !work.to_string_lossy().contains(':'),
        "Invalid workspace"
    );
    Err(docker.command(&work, false).arg(&args[1]).exec().into())
}

#[cfg(test)]
#[test]
fn only_mount_the_intended_workspace() {
    let runtime = Docker {
        client: "/bin/docker".into(),
        socket: "/private/docker.sock".into(),
        image: format!("sha256:{}", "b".repeat(64)),
    };
    for (grade, mount) in [
        (false, "/candidate:/work:rw"),
        (true, "/candidate:/work:ro"),
    ] {
        let cmd = runtime.command(Path::new("/candidate"), grade);
        let args: Vec<_> = cmd.get_args().filter_map(|s| s.to_str()).collect();
        for guard in [
            mount,
            "--network=none",
            "--pull=never",
            "--read-only",
            "--cap-drop=ALL",
            "--security-opt=no-new-privileges",
        ] {
            assert!(args.contains(&guard));
        }
        assert_eq!(args.iter().filter(|&&s| s == "--volume").count(), 1);
        assert!(!args.iter().any(|s| s.contains("OPENAI_API_KEY")));
    }
}
