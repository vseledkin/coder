//! Pinned editor, plugin checkouts, and optional Freehand environment.

use anyhow::{Context, Result, bail, ensure};
use sha2::{Digest, Sha256};
use std::{
    env, fs,
    path::{Path, PathBuf},
    process::Command,
    time::Duration,
};
use wait_timeout::ChildExt;

fn run(dir: &Path, program: &str, args: &[&str]) -> Result<()> {
    let mut child = Command::new(program)
        .current_dir(dir)
        .args(args)
        .spawn()
        .with_context(|| format!("starting {program}"))?;
    let Some(status) = child.wait_timeout(Duration::from_secs(150))? else {
        let _ = child.kill();
        child.wait()?;
        bail!("{program} timed out");
    };
    ensure!(status.success(), "{program} {args:?}: {status}");
    Ok(())
}

// Bump the cache version when changing the editor or either plugin pin.
// Never persist the user's NVIM_BIN as an executable for future test runs.
pub fn cache() -> PathBuf {
    let kind = if env::var_os("NVIM_BIN").is_some() {
        "custom"
    } else {
        "bundled"
    };
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("target/neovim/v1")
        .join(kind)
}

fn editor(root: &Path) -> Result<()> {
    // Checksums published with Neovim v0.12.1. Verify before extraction.
    let (platform, digest) = match (env::consts::OS, env::consts::ARCH) {
        ("macos", "aarch64") => (
            "macos-arm64",
            "b77e01c5421ac1bac593eed5c2ea1b950439306dd4c32371ac2473792da9a9d5",
        ),
        ("macos", "x86_64") => (
            "macos-x86_64",
            "e59a5eafcdf824e2bf6a738e75f8f62ba4ff1b7f1c7daaec2d134aa46737907c",
        ),
        ("linux", "aarch64") => (
            "linux-arm64",
            "a3f8aa5590fd2ac930bcc5c9070b9ac1ec33461d262b6428874c5fc640f3f13c",
        ),
        ("linux", "x86_64") => (
            "linux-x86_64",
            "ab757a1fd9ad307d53d2df4045698906a7ca3993d92260dd8fe49108712d57d0",
        ),
        _ => bail!("Set NVIM_BIN to an absolute path to Neovim 0.12 or later"),
    };
    let url = format!(
        "https://github.com/neovim/neovim/releases/download/v0.12.1/nvim-{platform}.tar.gz"
    );
    run(
        root,
        "curl",
        &[
            "-q",
            "-fsSL",
            "--proto",
            "=https",
            "--retry",
            "2",
            "--max-time",
            "120",
            "-o",
            "editor.tar.gz",
            &url,
        ],
    )?;
    let hash = Sha256::digest(fs::read(root.join("editor.tar.gz"))?);
    ensure!(
        hash.iter().map(|b| format!("{b:02x}")).collect::<String>() == digest,
        "Neovim checksum mismatch"
    );
    run(root, "tar", &["xzf", "editor.tar.gz"])?;
    fs::rename(root.join(format!("nvim-{platform}")), root.join("editor"))?;
    fs::remove_file(root.join("editor.tar.gz"))?;
    Ok(())
}

pub fn install(cache: &Path) -> Result<()> {
    let parent = cache.parent().context("missing cache parent")?;
    fs::create_dir_all(parent)?;
    let staging = tempfile::tempdir_in(parent)?;
    let root = staging.path();
    if env::var_os("NVIM_BIN").is_none() {
        editor(root)?;
    }
    for (name, repo, rev) in [
        (
            "codecompanion",
            "olimorris/codecompanion.nvim",
            "bebdb352dff7d0f220c15fde45d02d51ecdf7f47",
        ),
        (
            "plenary",
            "nvim-lua/plenary.nvim",
            "74b06c6c75e4eeb3108ec01852001636d85a932b",
        ),
    ] {
        let url = format!("https://github.com/{repo}.git");
        run(root, "git", &["init", "-q", name])?;
        run(
            root,
            "git",
            &["-C", name, "fetch", "-q", "--depth", "1", &url, rev],
        )?;
        run(
            root,
            "git",
            &["-C", name, "checkout", "-q", "--detach", rev],
        )?;
    }
    // Publish a complete checkout atomically, even with concurrent Cargo runs.
    if let Err(error) = fs::rename(root, cache)
        && !cache.is_dir()
    {
        return Err(error.into());
    }
    Ok(())
}

pub fn reference(root: &Path) -> Result<PathBuf> {
    let source = Path::new("external/FreeHand-main/src")
        .canonicalize()
        .context("Freehand not found; use make parity-neovim-coder for Coder alone")?;
    run(root, "uv", &["venv", "-q", "--python", "3.13", "venv"])?;
    run(
        root,
        "uv",
        &[
            "pip",
            "install",
            "-q",
            "--python",
            "venv/bin/python",
            "rich",
            "prompt_toolkit",
        ],
    )?;
    Ok(source)
}
