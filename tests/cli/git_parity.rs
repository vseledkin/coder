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
fn worktree_removal_preserves_the_project_of_a_nested_checkout() {
    let f = Fixture::new();
    let root = repo(&f, "repo");
    let parent = ok(&f, &root, &["worktree", "add", "task/parent"]);
    let parent = parent.strip_suffix('\n').unwrap();
    let child = f
        .cmd(&[
            "--api-base",
            &f.base,
            "--worktree",
            "task/nested",
            "-p",
            "ask",
        ])
        .current_dir(parent)
        .spawn()
        .unwrap();
    super::reply(f.request("/responses"), 200, super::text("first"));
    super::success(child);
    let saved = super::runtime::session(&f);
    let record: serde_json::Value =
        serde_json::from_slice(&fs::read(saved.join("session.json")).unwrap()).unwrap();
    assert_ne!(record["cwd"], parent);
    assert_eq!(record["project"], parent);
    let out = run(&f, &root, &["worktree", "remove", parent]);
    assert!(
        !out.status.success() && String::from_utf8_lossy(&out.stderr).contains("session"),
        "{out:?}"
    );
    let child = f
        .cmd(&["-c", "-p", "again"])
        .current_dir(parent)
        .spawn()
        .unwrap();
    super::reply(f.request("/responses"), 200, super::text("second"));
    assert_eq!(super::success(child), "second\n");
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

#[test]
fn merging_and_removing_preserve_ignored_files() {
    let mut rows = Vec::new();
    for (index, (local, incoming, allowed)) in [
        ("notes", "notes", false),
        ("notes", "notes/page", false),
        ("notes/page", "notes", false),
        ("notes", "notes-old", true),
        ("notes/page", "notes/new", true),
        ("notes", "NOTES", false),
        ("one\ntwo", "one\ntwo", false),
        ("other", "notes", true),
    ]
    .into_iter()
    .enumerate()
    {
        let f = Fixture::new();
        let root = repo(&f, "repo");
        git(&root, &["config", "core.ignorecase", "true"]);
        fs::write(root.join(".git/info/exclude"), "*\n").unwrap();
        let added = ok(&f, &root, &["worktree", "add", "task/merge"]);
        let checkout = Path::new(added.strip_suffix('\n').unwrap());
        let dest = checkout.join(incoming);
        fs::create_dir_all(dest.parent().unwrap()).unwrap();
        fs::write(&dest, b"incoming").unwrap();
        git(checkout, &["add", "-f", "--", incoming]);
        git(checkout, &["commit", "-m", "feature"]);
        let untracked = root.join(local);
        fs::create_dir_all(untracked.parent().unwrap()).unwrap();
        fs::write(&untracked, b"personal").unwrap();
        let before = git(&root, &["rev-parse", "HEAD"]);
        let out = run(&f, checkout, &["worktree", "merge"]);
        let merged = out.status.success();
        assert_eq!(merged, allowed, "case {index}: {out:?}");
        let moved = before != git(&root, &["rev-parse", "HEAD"]);
        assert_eq!(moved, allowed);
        if allowed {
            assert_eq!(fs::read(root.join(incoming)).unwrap(), b"incoming");
        } else {
            assert!(
                String::from_utf8_lossy(&out.stderr).contains("ignored"),
                "{out:?}"
            );
            assert!(!root.join(".git/MERGE_HEAD").exists());
        }
        let intact = fs::read(untracked).unwrap() == b"personal";
        assert!(intact);
        let ignored = checkout.join("private-settings");
        fs::write(&ignored, b"retain").unwrap();
        let out = run(
            &f,
            &root,
            &["worktree", "remove", checkout.to_str().unwrap()],
        );
        assert!(
            !out.status.success() && String::from_utf8_lossy(&out.stderr).contains("ignored"),
            "{out:?}"
        );
        assert_eq!(fs::read(&ignored).unwrap(), b"retain");
        rows.push(vec![
            index as u64,
            merged.into(),
            moved.into(),
            intact.into(),
            out.status.success().into(),
        ]);
    }
    super::design::observe("ignoredPaths.json", &rows);
}

#[test]
fn resuming_checks_the_link_before_writing_or_sending() {
    use std::os::unix::fs::symlink;
    let f = Fixture::new();
    let root = repo(&f, "repo");
    let other = repo(&f, "foreign");
    let child = f
        .cmd(&[
            "--api-base",
            &f.base,
            "--worktree",
            "task/start",
            "--allow-bash",
            "-p",
            "first",
        ])
        .current_dir(&root)
        .spawn()
        .unwrap();
    super::reply(f.request("/responses"), 200, super::text("ok"));
    super::success(child);
    let saved = super::runtime::session(&f);
    let record: serde_json::Value =
        serde_json::from_slice(&fs::read(saved.join("session.json")).unwrap()).unwrap();
    let original = Path::new(record["cwd"].as_str().unwrap());
    let prior = || {
        [
            "session.json",
            "config.json",
            "transcript.json",
            ".state/meta.json",
            "log/journal.jsonl",
        ]
        .map(|name| fs::read(saved.join(name)).unwrap())
    };
    let expected = prior();
    let moved = f.home.path().join("moved");
    fs::rename(original, &moved).unwrap();
    let refuse = || {
        let mut child = f
            .cmd(&["-c", "-p", "do not send", "--allow-bash", "--json"])
            .current_dir(&root)
            .spawn()
            .unwrap();
        use wait_timeout::ChildExt;
        let status = child
            .wait_timeout(std::time::Duration::from_secs(4))
            .unwrap();
        if status.is_none() {
            let _ = child.kill();
        }
        let output = child.wait_with_output().unwrap();
        assert_eq!(status.unwrap().code(), Some(2), "{output:?}");
        assert!(String::from_utf8_lossy(&output.stdout).contains("worktree"));
        assert!(f.server.try_recv().unwrap().is_none());
        assert_eq!(prior(), expected);
    };
    // A symlink cannot stand in for the original checkout, even to its own files.
    symlink(&moved, original).unwrap();
    refuse();
    fs::remove_file(original).unwrap();
    git(
        &other,
        &[
            "worktree",
            "add",
            "-b",
            "foreign",
            original.to_str().unwrap(),
        ],
    );
    refuse();
    git(&other, &["worktree", "remove", original.to_str().unwrap()]);
    fs::rename(&moved, original).unwrap();
    let link = original.join(".git");
    let original_link = fs::read(&link).unwrap();
    let sibling = ok(&f, &root, &["worktree", "add", "task/other"]);
    let sibling = Path::new(sibling.strip_suffix('\n').unwrap());
    fs::copy(sibling.join(".git"), &link).unwrap();
    refuse();
    fs::write(link, original_link).unwrap();
    let child = f
        .cmd(&["-c", "-p", "resume"])
        .current_dir(&root)
        .spawn()
        .unwrap();
    super::reply(f.request("/responses"), 200, super::text("restored"));
    assert_eq!(super::success(child), "restored\n");
}

#[test]
fn linked_commands_ignore_the_callers_repository_and_index() {
    let f = Fixture::new();
    let root = repo(&f, "project");
    let foreign = repo(&f, "foreign");
    fs::write(foreign.join("foreign-only"), "outside").unwrap();
    let launch = |args: &[&str]| {
        let mut cmd = f.cmd(args);
        cmd.current_dir(&root)
            .env("GIT_DIR", foreign.join(".git"))
            .env("GIT_INDEX_FILE", foreign.join(".git/index"))
            .env("GIT_WORK_TREE", &foreign);
        cmd
    };
    assert!(!super::success(launch(&["git", "status"]).spawn().unwrap()).contains("foreign-only"));
    fs::write(
        f.home.path().join("config.json"),
        json!({"hooks":{"pre_bash":"git branch --show-current > hook-result"}}).to_string(),
    )
    .unwrap();
    let child = launch(&[
        "--worktree",
        "task/isolated",
        "--allow-bash",
        "--api-base",
        &f.base,
        "-p",
        "test",
    ])
    .spawn()
    .unwrap();
    super::reply(
        f.request("/responses"),
        200,
        super::bash("git branch --show-current; cat hook-result"),
    );
    let mut next = f.request("/responses");
    let input = super::body(&mut next)["input"].to_string();
    super::reply(next, 200, super::text("ok"));
    super::success(child);
    assert!(
        input.contains("task/isolated\\ntask/isolated\\n"),
        "{input}"
    );
    assert!(git(&foreign, &["branch", "--list", "task/isolated"]).is_empty());
}

#[test]
fn hidden_tracked_edits_block_merge_and_removal_without_changing_index_flags() {
    for (flag, expected) in [("--assume-unchanged", "h"), ("--skip-worktree", "S")] {
        let f = Fixture::new();
        let root = repo(&f, "repo");
        let out = ok(&f, &root, &["worktree", "add", "task/private"]);
        let path = out.strip_suffix('\n').unwrap();
        let checkout = Path::new(path);
        let remove = ["worktree", "remove", path];
        git(checkout, &["update-index", flag, "--", "file"]);
        fs::write(checkout.join("file"), "personal\n").unwrap();
        assert!(git(checkout, &["status", "--porcelain"]).is_empty());
        let before = git(&root, &["rev-parse", "HEAD"]);
        for out in [
            run(&f, checkout, &["worktree", "merge"]),
            run(&f, &root, &remove),
        ] {
            assert!(!out.status.success(), "{flag}: {out:?}");
            assert!(
                String::from_utf8_lossy(&out.stderr).contains("Uncommitted"),
                "{out:?}"
            );
        }
        assert_eq!(git(&root, &["rev-parse", "HEAD"]), before);
        assert_eq!(fs::read(checkout.join("file")).unwrap(), b"personal\n");
        assert_eq!(
            git(checkout, &["ls-files", "-v"]),
            format!("{expected} file")
        );
        // A clean hidden file and a sparse file intentionally left out of
        // the checkout should not block removal.
        if flag == "--skip-worktree" {
            fs::remove_file(checkout.join("file")).unwrap();
        } else {
            fs::write(checkout.join("file"), "before\n").unwrap();
        }
        ok(&f, &root, &remove);
        assert!(!checkout.exists());
    }
}

#[test]
fn worktree_operations_refuse_redirected_paths_before_writing() {
    use std::os::unix::fs::symlink;

    let f = Fixture::new();
    let root = repo(&f, "repo");
    let outside = f.home.path().join("outside");
    fs::create_dir(&outside).unwrap();
    let folder = f.home.path().join("worktrees");
    for path in [folder.clone(), folder.join("repo")] {
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        symlink(&outside, &path).unwrap();
        let out = run(&f, &root, &["worktree", "add", "task/new"]);
        assert!(!out.status.success(), "{out:?}");
        assert_eq!(fs::read_dir(&outside).unwrap().count(), 0);
        assert!(git(&root, &["branch", "--list", "task/new"]).is_empty());
        fs::remove_file(path).unwrap();
    }
    let out = ok(&f, &root, &["worktree", "add", "task/new"]);
    let checkout = Path::new(out.strip_suffix('\n').unwrap());
    let alias = f.home.path().join("old-path");
    symlink(checkout, &alias).unwrap();
    for suffix in ["", "/", "/."] {
        let path = format!("{}{suffix}", alias.display());
        let out = run(&f, &root, &["worktree", "remove", &path]);
        assert!(!out.status.success(), "{out:?}");
        assert!(checkout.join("file").is_file());
    }
}

#[test]
fn ignored_unicode_aliases_survive_worktree_merges() {
    for (local, incoming) in [
        ("é", "e\u{301}"),
        ("é", "É"),
        ("ς", "Σ"),
        ("µ", "Μ"),
        ("ß", "SS"),
    ] {
        let f = Fixture::new();
        let root = repo(&f, "repo");
        git(&root, &["config", "core.precomposeunicode", "false"]);
        // Also protect a case-insensitive volume when the Git repository
        // was originally configured on a case-sensitive one.
        let ignorecase = if root.join(".GIT").exists() {
            "false"
        } else {
            "true"
        };
        git(&root, &["config", "core.ignorecase", ignorecase]);
        fs::write(root.join(".git/info/exclude"), "*\n").unwrap();
        let out = ok(&f, &root, &["worktree", "add", "task/merge"]);
        let checkout = Path::new(out.strip_suffix('\n').unwrap());

        fs::write(checkout.join(incoming), "incoming").unwrap();
        git(checkout, &["add", "-f", "--", incoming]);
        git(checkout, &["commit", "-m", "feature"]);
        fs::write(root.join(local), "personal").unwrap();
        let before = git(&root, &["rev-parse", "HEAD"]);
        let out = run(&f, checkout, &["worktree", "merge"]);
        assert_eq!(
            fs::read(root.join(local)).unwrap(),
            b"personal",
            "{local} vs {incoming}"
        );
        assert!(!out.status.success(), "{out:?}");
        assert!(
            String::from_utf8_lossy(&out.stderr).contains("ignored"),
            "{out:?}"
        );
        assert_eq!(git(&root, &["rev-parse", "HEAD"]), before);
    }
}

#[test]
fn worktree_branch_limit_counts_characters() {
    let f = Fixture::new();
    let root = repo(&f, "repo");
    // Both names fit the filesystem's per-component limit.
    let branch = format!("{}/{}", "中".repeat(70), "a".repeat(129));
    let rejected = format!("{branch}x");
    assert!(
        !run(&f, &root, &["worktree", "add", &rejected])
            .status
            .success()
    );
    assert!(git(&root, &["branch", "--list", &rejected]).is_empty());
    let out = ok(&f, &root, &["worktree", "add", &branch]);
    let checkout = Path::new(out.strip_suffix('\n').unwrap());
    assert_eq!(git(checkout, &["branch", "--show-current"]), branch);
}
