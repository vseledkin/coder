//! Git operations in temporary repositories with only local transport enabled.

// Rust guideline compliant 2026-08-12

use super::{Fixture, runtime::git};
use serde_json::json;
use std::{
    fs,
    path::{Path, PathBuf},
    process::Output,
};

fn repo(f: &Fixture, name: &str) -> PathBuf {
    let root = f.home.path().join(name);
    fs::create_dir(&root).unwrap();
    git(&root, &["init", "-b", "main"]);
    fs::write(root.join("file"), "before\n").unwrap();
    git(&root, &["add", "file"]);
    git(&root, &["commit", "-m", "first"]);
    root
}

fn run(f: &Fixture, root: &Path, args: &[&str]) -> Output {
    f.cmd(args)
        .env("GIT_ALLOW_PROTOCOL", "file")
        .env("GIT_CONFIG_NOSYSTEM", "1")
        .current_dir(root)
        .output()
        .unwrap()
}

fn ok(f: &Fixture, root: &Path, args: &[&str]) -> String {
    let out = run(f, root, args);
    assert!(out.status.success(), "{args:?} {out:?}");
    String::from_utf8(out.stdout).unwrap()
}

#[test]
fn git_preserves_diff_and_repository_whitespace() {
    let f = Fixture::new();
    let root = repo(&f, "project \t\n");
    assert!(ok(&f, &root, &["git", "diff"]).is_empty());
    fs::write(root.join("file"), "after \t \n").unwrap();
    let patch = ok(&f, &root, &["git", "diff"]);
    assert!(patch.ends_with("+after \t \n"), "{patch:?}");
    git(&root, &["add", "file"]);
    assert_eq!(ok(&f, &root, &["git", "diff", "--staged"]), patch);
    let output = ok(&f, &root, &["worktree", "add", "feature/other"]);
    let checkout = Path::new(output.strip_suffix('\n').unwrap());
    assert_eq!(
        git(checkout, &["branch", "--show-current"]),
        "feature/other"
    );
    assert_eq!(fs::read(checkout.join("file")).unwrap(), b"before\n");
}

#[test]
fn worktree_removal_preserves_saved_conversations() {
    let f = Fixture::new();
    let root = repo(&f, "repo");
    let output = ok(&f, &root, &["worktree", "add", "feature/work"]);
    let name = output.strip_suffix('\n').unwrap();
    let checkout = Path::new(name);
    let remove = ["worktree", "remove", name];
    let session = f.home.path().join("sessions/saved");
    fs::create_dir_all(&session).unwrap();
    fs::write(session.join("config.json"), "{").unwrap();
    for cwd in [checkout.to_owned(), checkout.join("nested")] {
        fs::write(
            session.join("session.json"),
            json!({"id":"saved","cwd":cwd}).to_string(),
        )
        .unwrap();
        let out = run(&f, &root, &remove);
        assert!(!out.status.success());
        assert!(String::from_utf8_lossy(&out.stderr).contains("saved"));
        assert!(checkout.join("file").exists());
    }
    let trash = f.home.path().join("trash");
    fs::create_dir(&trash).unwrap();
    fs::rename(&session, trash.join("saved")).unwrap();
    git(checkout, &["config", "status.showUntrackedFiles", "no"]);
    fs::write(checkout.join("notes"), "keep").unwrap();
    assert!(!run(&f, &root, &remove).status.success());
    assert_eq!(fs::read(checkout.join("notes")).unwrap(), b"keep");
    fs::remove_file(checkout.join("notes")).unwrap();
    ok(&f, &root, &remove);
    assert!(!checkout.exists());
}

#[test]
fn first_push_tracks_only_an_unambiguous_remote() {
    let f = Fixture::new();
    let root = repo(&f, "repo");
    let bare = |name: &str| {
        let path = f.home.path().join(name);
        fs::create_dir(&path).unwrap();
        git(&path, &["init", "--bare", "-b", "main"]);
        git(&root, &["remote", "add", name, path.to_str().unwrap()]);
        path
    };
    let first = bare("archive");
    let second = bare("backup");
    let push = ["git", "push"];
    assert!(!run(&f, &root, &push).status.success());
    git(&root, &["remote", "remove", "backup"]);
    for path in [&first, &second] {
        git(
            &root,
            &[
                "remote",
                "set-url",
                "--add",
                "--push",
                "archive",
                path.to_str().unwrap(),
            ],
        );
    }
    assert!(!run(&f, &root, &push).status.success());
    git(&root, &["config", "--unset-all", "remote.archive.pushurl"]);
    git(&root, &["config", "push.autoSetupRemote", "false"]);
    assert!(!run(&f, &root, &push).status.success());
    git(&root, &["config", "--unset", "push.autoSetupRemote"]);
    git(&root, &["config", "push.default", "nothing"]);
    assert!(!run(&f, &root, &push).status.success());
    git(&root, &["config", "--unset", "push.default"]);
    assert!(git(&first, &["branch", "--list"]).is_empty());
    assert!(git(&second, &["branch", "--list"]).is_empty());
    git(&root, &["switch", "-c", "feature/work"]);
    ok(&f, &root, &push);
    assert_eq!(
        git(&root, &["rev-parse", "--abbrev-ref", "@{u}"]),
        "archive/feature/work"
    );
    assert_eq!(
        git(&first, &["rev-parse", "feature/work"]),
        git(&root, &["rev-parse", "HEAD"])
    );
    assert!(git(&first, &["branch", "--list", "main"]).is_empty());
}
