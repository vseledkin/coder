//! Check snapshot recovery against real Git repositories and ordinary folders.

// Rust guideline compliant 2026-08-12

use super::{
    Fixture, bash, reply,
    runtime::{git, session},
    success, text,
};
use std::{fs, io::Write, path::Path, process::Stdio};

fn task(f: &Fixture, root: &Path, command: &str) {
    let child = f
        .cmd(&["--api-base", &f.base, "--allow-bash", "-p", "edit"])
        .current_dir(root)
        .spawn()
        .unwrap();
    reply(f.request("/responses"), 200, bash(command));
    reply(f.request("/responses"), 200, text("ok"));
    success(child);
}

fn chat(f: &Fixture, root: &Path, input: &str) -> String {
    let mut child = f
        .cmd(&["-c"])
        .current_dir(root)
        .stdin(Stdio::piped())
        .spawn()
        .unwrap();
    writeln!(child.stdin.take().unwrap(), "{input}\n/quit").unwrap();
    let out = child.wait_with_output().unwrap();
    let log = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    assert!(out.status.success(), "{log}");
    log
}

#[test]
fn snapshots_in_plain_folders_ignore_large_files_and_unborn_repositories() {
    let f = Fixture::new();
    let root = f.home.path().join("work \t\n");
    fs::create_dir_all(root.join("unborn")).unwrap();
    git(&root.join("unborn"), &["init", "-q"]);
    let big = root.join("data [1]*.bin");
    fs::write(&big, vec![0u8; 1024 * 1024 + 1]).unwrap();
    fs::write(root.join("file"), "original\n").unwrap();
    task(
        &f,
        &root,
        "echo small > 'data [1]*.bin'; echo second > file; echo keep > unborn/x",
    );
    let repo = fs::read_dir(f.home.path().join("snapshots"))
        .unwrap()
        .next()
        .unwrap()
        .unwrap()
        .path();
    let work = root.canonicalize().unwrap();
    let marker = fs::read(repo.join("workdir")).unwrap();
    assert_eq!(
        marker.strip_suffix(b"\n").unwrap(),
        work.as_os_str().as_encoded_bytes()
    );
    let preview = success(f.cmd(&["gc", "--dry-run", "--days", "0"]).spawn().unwrap());
    let applied = success(f.cmd(&["gc", "--days", "0"]).spawn().unwrap());
    assert!(repo.join("HEAD").is_file());
    super::design::observe(
        "snapshotPath.json",
        &[vec![
            u64::from(preview.contains("snapshots/")),
            u64::from(applied.contains("snapshots/")),
            u64::from(repo.join("HEAD").is_file()),
        ]],
    );
    let out = chat(&f, &root, "/diff\n/undo --yes");
    assert!(
        out.contains("+second") && !out.contains("data [1]"),
        "{out}"
    );
    assert_eq!(fs::read(root.join("file")).unwrap(), b"original\n");
    assert_eq!(fs::read(big).unwrap(), b"small\n");
    assert_eq!(fs::read(root.join("unborn/x")).unwrap(), b"keep\n");
    assert!(!root.join(".git").exists());
}

#[test]
fn snapshot_labels_use_the_public_command_and_hide_credential_arguments() {
    let f = Fixture::new();
    let root = f.home.path().join("work");
    fs::create_dir(&root).unwrap();
    fs::create_dir(f.home.path().join("commands")).unwrap();
    fs::write(
        f.home.path().join("commands/audit.md"),
        "PRIVATE template $ARGUMENTS",
    )
    .unwrap();
    let child = f
        .cmd(&[
            "--api-base",
            &f.base,
            "--allow-bash",
            "-p",
            "/audit reports --token PRIVATE-KEY",
        ])
        .current_dir(&root)
        .spawn()
        .unwrap();
    reply(f.request("/responses"), 200, bash("echo change > file"));
    reply(f.request("/responses"), 200, text("ok"));
    success(child);
    let changes = fs::read_to_string(session(&f).join("snapshots.json")).unwrap();
    let diff = chat(&f, &root, "/diff");
    for output in [changes, diff] {
        assert!(
            output.contains("/audit reports") && !output.contains("PRIVATE"),
            "{output}"
        );
    }
}

#[test]
fn oversized_names_remain_excluded_after_shrinking_without_hiding_neighbors() {
    let f = Fixture::new();
    let root = f.home.path().join("work");
    fs::create_dir(&root).unwrap();
    fs::write(root.join(".gitignore"), "!large\n").unwrap();
    for name in ["library\nnotes", "carriage\rreturn", "large"] {
        fs::write(root.join(name), vec![b'a'; 1024 * 1024 + 1]).unwrap();
    }
    for name in ["library", "notes"] {
        fs::write(root.join(name), "original\n").unwrap();
    }
    task(
        &f,
        &root,
        "echo small > 'library\nnotes'; echo small > 'carriage\rreturn'; echo small > large; echo edited > library; echo edited > notes",
    );
    let log = chat(&f, &root, "/diff\n/undo --yes");
    for name in ["library\nnotes", "carriage\rreturn", "large"] {
        assert!(
            fs::read(root.join(name)).is_ok_and(|bytes| bytes == b"small\n"),
            "Undo changed or removed {name:?}"
        );
    }
    for name in ["library", "notes"] {
        assert_eq!(fs::read(root.join(name)).unwrap(), b"original\n");
    }
    assert!(log.contains("2 files changed"), "{log}");
}

#[test]
fn snapshot_diff_reports_type_changes_once_and_aligns_following_files() {
    let f = Fixture::new();
    let root = f.home.path().join("work");
    fs::create_dir(&root).unwrap();
    fs::write(root.join("file"), "regular\n").unwrap();
    fs::write(root.join("second"), "before\n").unwrap();
    task(
        &f,
        &root,
        "rm file && ln -s target file && echo after > second",
    );
    let log = chat(&f, &root, "/diff\n/undo --yes");
    assert!(
        log.contains("2 files changed") && log.contains("T  file"),
        "{log}"
    );
    let patch = log.split_once("\nfile\n").unwrap().1;
    let (file, second) = patch.split_once("\nsecond\n").unwrap();
    assert!(
        file.contains("-regular") && file.contains("+target"),
        "{log}"
    );
    assert!(
        second.contains("-before") && second.contains("+after"),
        "{log}"
    );
    assert_eq!(fs::read(root.join("file")).unwrap(), b"regular\n");
    assert_eq!(fs::read(root.join("second")).unwrap(), b"before\n");
}

#[test]
fn stale_shadow_lock_recovery_leaves_user_index_and_other_locks_intact() {
    let f = Fixture::new();
    let root = f.home.path().join("work");
    fs::create_dir(&root).unwrap();
    git(&root, &["init", "-q"]);
    task(&f, &root, "echo one > file");
    let repo = fs::read_dir(f.home.path().join("snapshots"))
        .unwrap()
        .next()
        .unwrap()
        .unwrap()
        .path();
    let stale = repo.join("index.lock");
    let user = root.join(".git/index.lock");
    let other = repo.join("refs/heads/something.lock");
    for p in [&user, &other] {
        fs::write(p, b"busy").unwrap();
    }
    fs::write(&stale, "old").unwrap();
    task(&f, &root, "echo two > file");
    assert!(!stale.exists());
    for line in ["/diff", "/undo --yes"] {
        fs::write(&stale, "old").unwrap();
        let out = chat(&f, &root, line);
        assert!(!stale.exists(), "{out}");
        for p in [&user, &other] {
            assert_eq!(fs::read(p).unwrap(), b"busy");
        }
    }
    assert_eq!(fs::read(root.join("file")).unwrap(), b"one\n");
}

#[test]
fn an_invalid_snapshot_lock_never_authorizes_index_cleanup_or_a_restore() {
    let f = Fixture::new();
    let root = f.home.path().join("work");
    fs::create_dir(&root).unwrap();
    task(&f, &root, "echo edit > file");
    let repo = fs::read_dir(f.home.path().join("snapshots"))
        .unwrap()
        .next()
        .unwrap()
        .unwrap()
        .path();
    let lock = repo.join("freehand.lock");
    let stale = repo.join("index.lock");
    let unrelated = f.home.path().join("unrelated");
    fs::write(&stale, b"busy").unwrap();
    fs::remove_file(&lock).unwrap();
    std::os::unix::fs::symlink(&unrelated, &lock).unwrap();
    let out = chat(&f, &root, "/undo --yes");
    assert!(out.contains("Invalid snapshot lock"), "{out}");
    assert_eq!(fs::read(&stale).unwrap(), b"busy");
    assert!(!unrelated.exists());
    assert_eq!(fs::read(root.join("file")).unwrap(), b"edit\n");
    fs::remove_file(&lock).unwrap();
    let out = chat(&f, &root, "/undo --yes");
    assert!(!root.join("file").exists() && !stale.exists(), "{out}");
}

#[test]
fn undo_respects_worktree_case_rules_even_when_the_snapshot_repository_disagrees() {
    for prefix in ["", "ı"] {
        let f = Fixture::new();
        let root = f.home.path().join("work");
        fs::create_dir(&root).unwrap();
        let original = root.join(format!("{prefix}Foo.txt"));
        let renamed = root.join(format!("{prefix}foo.txt"));
        fs::write(&original, b"keep me\n").unwrap();
        let opposite = !renamed.exists();
        task(
            &f,
            &root,
            &format!(
                r#"git --git-dir "$HOME"/snapshots/* config core.ignorecase {opposite} && mv {prefix}Foo.txt tmp && mv tmp {prefix}foo.txt && echo changed > {prefix}other"#
            ),
        );
        assert!(renamed.is_file() && root.join(format!("{prefix}other")).is_file());
        let out = chat(&f, &root, "/undo --yes");
        assert_eq!(
            fs::read(&original).ok().as_deref(),
            Some(&b"keep me\n"[..]),
            "{out}"
        );
        assert_eq!(fs::read_dir(&root).unwrap().count(), 1, "{out}");
    }
}

#[test]
fn restoring_old_checkpoints_cannot_remove_the_only_copy_of_a_case_alias() {
    for (before, after, legacy) in [("Foo.txt", "foo.txt", true), ("É.txt", "é.txt", false)] {
        let f = Fixture::new();
        let root = f.home.path().join("work");
        fs::create_dir(&root).unwrap();
        let original = root.join(before);
        fs::write(&original, "keep me\n").unwrap();
        let insensitive = root.join(after).exists();
        // Force the old index format for ASCII. Git can still create both
        // entries for non-ASCII names with core.ignorecase enabled.
        let mut command = format!("mv {before} tmp && mv tmp {after} && echo changed > other");
        if legacy {
            command.push_str(r#" && git --git-dir "$HOME"/snapshots/* --work-tree . -c core.ignorecase=false add -A"#);
        }
        task(&f, &root, &command);
        assert!(root.join("other").is_file());
        let out = chat(&f, &root, "/undo --yes");
        assert!(original.is_file(), "{out}");
        assert_eq!(fs::read(original).unwrap(), b"keep me\n");
        if root.join("other").exists() {
            assert!(insensitive && out.contains("differ only in case"), "{out}");
        }
    }
}

#[test]
fn undo_keeps_the_only_copy_when_canonical_unicode_spellings_alias() {
    let f = Fixture::new();
    let root = f.home.path().join("work");
    fs::create_dir(&root).unwrap();
    let original = root.join("é.txt");
    let decomposed = "e\u{301}.txt";
    fs::write(&original, "keep me\n").unwrap();
    let aliases = root.join(decomposed).exists();
    task(
        &f,
        &root,
        &format!(
            r#"git --git-dir "$HOME"/snapshots/* config core.precomposeunicode false && mv é.txt tmp && mv tmp {decomposed} && echo changed > other"#
        ),
    );
    assert!(root.join("other").is_file() && root.join(decomposed).is_file());
    let out = chat(&f, &root, "/undo --yes");
    assert!(original.is_file(), "{out}");
    assert_eq!(fs::read(original).unwrap(), b"keep me\n");
    if root.join("other").exists() {
        assert!(aliases && out.contains("alias"), "{out}");
    }
}

#[test]
fn file_rewind_without_a_plan_never_truncates_the_conversation() {
    let f = Fixture::new();
    let root = f.home.path().join("work");
    fs::create_dir(&root).unwrap();
    let file = root.join("file");
    fs::write(&file, "old\n").unwrap();
    task(&f, &root, "echo edit > file");
    fs::write(&file, "old\n").unwrap();
    let saved = session(&f);
    let files = ["transcript.json", "messages.json", "snapshots.json"];
    let before = files.map(|name| fs::read(saved.join(name)).unwrap());
    for line in ["/rewind 1 files", "/rewind 1 files --yes"] {
        let out = chat(&f, &root, line);
        assert!(out.contains("No matching file changes"), "{out}");
        assert_eq!(fs::read(&file).unwrap(), b"old\n");
        assert_eq!(
            before,
            files.map(|name| fs::read(saved.join(name)).unwrap())
        );
    }
}

#[test]
fn nested_repositories_block_the_whole_restore_and_keep_the_chat_usable() {
    for during in [true, false] {
        let f = Fixture::new();
        let root = f.home.path().join("work");
        let nested = root.join("tools/helper");
        fs::create_dir_all(&nested).unwrap();
        fs::write(root.join("outer"), "before\n").unwrap();
        let init = "git init -q tools/helper && git -C tools/helper add tracked && git -C tools/helper -c user.name=test -c user.email=test@example.org commit -qm initial";
        let edits = "echo after > outer; echo local > tools/helper/tracked";
        if during {
            task(&f, &root, &format!("{edits}; {init}"));
        } else {
            task(&f, &root, edits);
            git(&nested, &["init", "-q"]);
        }
        fs::write(nested.join("untracked"), "draft").unwrap();
        let saved = session(&f);
        let files = ["transcript.json", "messages.json", "snapshots.json"];
        let before = files.map(|name| fs::read(saved.join(name)).unwrap());
        for line in ["/undo --yes", "/rewind 1 files --yes"] {
            let log = chat(&f, &root, &format!("{line}\n/diff"));
            assert!(
                log.contains("nested Git repository at tools/helper") && log.contains("+after"),
                "{log}"
            );
            assert_eq!(fs::read(root.join("outer")).unwrap(), b"after\n");
            assert_eq!(fs::read(nested.join("tracked")).unwrap(), b"local\n");
            assert_eq!(fs::read(nested.join("untracked")).unwrap(), b"draft");
            assert_eq!(
                before,
                files.map(|name| fs::read(saved.join(name)).unwrap())
            );
        }
    }
}

#[test]
fn rewind_merges_nearby_edits_between_and_after_turns_in_the_same_file() {
    let f = Fixture::new();
    let root = f.home.path().join("work");
    fs::create_dir(&root).unwrap();
    git(&root, &["init", "-q"]);
    let path = root.join("story [1]*");
    fs::write(&path, "original\ngap\nthree\ngap\nfive\n").unwrap();
    git(&root, &["add", "."]);
    let staged = git(&root, &["write-tree"]);
    task(
        &f,
        &root,
        "printf 'agent\\ngap\\nthree\\ngap\\nfive\\n' > 'story [1]*'",
    );
    fs::write(&path, "agent\ngap\nbetween\ngap\nfive\n").unwrap();
    let child = f
        .cmd(&["-c", "--allow-bash", "-p", "another change"])
        .current_dir(&root)
        .spawn()
        .unwrap();
    reply(
        f.request("/responses"),
        200,
        bash("printf 'second\\ngap\\nbetween\\ngap\\nfive\\n' > 'story [1]*'"),
    );
    reply(f.request("/responses"), 200, text("ok"));
    success(child);
    let later = "second\ngap\nbetween\ngap\nafter\n";
    fs::write(&path, later).unwrap();
    let out = chat(&f, &root, "/rewind 1 files --yes");
    assert_eq!(
        fs::read_to_string(&path).unwrap(),
        "original\ngap\nbetween\ngap\nafter\n",
        "{out}"
    );
    assert_eq!(git(&root, &["write-tree"]), staged);
    let out = chat(&f, &root, "/undo --yes");
    assert_eq!(fs::read_to_string(&path).unwrap(), later, "{out}");
}

#[test]
fn scripted_confirmation_cannot_overwrite_conflicts_or_remove_the_chat() {
    let f = Fixture::new();
    let root = f.home.path().join("work");
    fs::create_dir(&root).unwrap();
    fs::write(root.join("binary"), b"a\0b").unwrap();
    fs::write(root.join("removed"), "old").unwrap();
    task(
        &f,
        &root,
        "printf 'b\\000b' > binary; mv removed created; echo clean > separate",
    );
    fs::write(root.join("binary"), b"z\0b").unwrap();
    fs::write(root.join("created"), "later").unwrap();
    fs::write(root.join("removed"), "recreated").unwrap();
    let saved = session(&f);
    let files = ["transcript.json", "messages.json", "snapshots.json"];
    let before = files.map(|name| fs::read(saved.join(name)).unwrap());
    for line in ["/undo --yes", "/rewind 1 files --yes"] {
        let log = chat(&f, &root, line);
        assert!(
            log.contains("Conflicting changes in binary, created, removed")
                && log.contains("Undo refused"),
            "{log}"
        );
        assert_eq!(fs::read(root.join("binary")).unwrap(), b"z\0b");
        assert_eq!(fs::read(root.join("created")).unwrap(), b"later");
        assert_eq!(fs::read(root.join("removed")).unwrap(), b"recreated");
        assert_eq!(fs::read(root.join("separate")).unwrap(), b"clean\n");
        assert_eq!(
            before,
            files.map(|name| fs::read(saved.join(name)).unwrap())
        );
    }
}

#[test]
fn another_sessions_overlapping_checkpoint_blocks_ambiguous_restores_but_a_fork_does_not() {
    let f = Fixture::new();
    let root = f.home.path().join("work");
    fs::create_dir(&root).unwrap();
    task(&f, &root, "echo edit > file");
    let saved = session(&f);
    let other = saved.parent().unwrap().join("other");
    fs::create_dir(&other).unwrap();
    fs::copy(saved.join("config.json"), other.join("config.json")).unwrap();
    let mut entries: serde_json::Value =
        serde_json::from_slice(&fs::read(saved.join("snapshots.json")).unwrap()).unwrap();
    let owner = entries[0]["owner"].take();
    entries[0]["owner"] = serde_json::json!("other");
    entries[0]["commit"] = serde_json::json!("0".repeat(40));
    fs::write(other.join("snapshots.json"), entries.to_string()).unwrap();
    for line in ["/undo --yes", "/rewind 1 files --yes"] {
        let log = chat(&f, &root, line);
        assert!(log.contains("Another session overlapped"), "{log}");
        assert_eq!(fs::read(root.join("file")).unwrap(), b"edit\n");
    }
    entries[0]["owner"] = owner;
    let index = other.join("snapshots.json");
    let elsewhere = other.join("moved.json");
    fs::rename(&index, &elsewhere).unwrap();
    fs::write(&elsewhere, entries.to_string()).unwrap();
    std::os::unix::fs::symlink(&elsewhere, &index).unwrap();
    let log = chat(&f, &root, "/undo --yes");
    assert!(
        log.contains("regular session file at snapshots.json"),
        "{log}"
    );
    assert_eq!(fs::read(root.join("file")).unwrap(), b"edit\n");
    fs::remove_file(index).unwrap();
    fs::write(other.join("snapshots.json"), entries.to_string()).unwrap();
    let log = chat(&f, &root, "/undo --yes");
    assert!(!root.join("file").exists(), "{log}");
}

#[test]
fn diff_compares_live_files_filters_both_ranges_and_hides_patch_headers() {
    let f = Fixture::new();
    let root = f.home.path().join("work");
    fs::create_dir_all(root.join("docs")).unwrap();
    let file = root.join("docs/橙 [a]*");
    fs::write(&file, "old\n").unwrap();
    task(&f, &root, "echo first > 'docs/橙 [a]*'; echo x > removed");
    let child = f
        .cmd(&["-c", "--allow-bash", "-p", "follow up"])
        .current_dir(&root)
        .spawn()
        .unwrap();
    reply(f.request("/responses"), 200, bash("mv removed renamed"));
    reply(f.request("/responses"), 200, text("ok"));
    success(child);
    fs::write(&file, "++ data\n").unwrap();
    fs::write(root.join("bytes"), b"a\0b").unwrap();
    let log = chat(&f, &root, "/diff");
    for marker in [
        "4 files changed since your last message, “follow up”",
        "+2 −2",
        "A  bytes  binary",
        "D  removed  −1",
        "M  docs/橙 [a]*  +1  −1",
        "A  renamed  +1",
        "-first",
        "+++ data",
    ] {
        assert!(log.contains(marker), "{marker} missing from {log}");
    }
    for header in [
        "GIT binary patch",
        "diff --git",
        "--- a/",
        "+++ b/",
        "index ",
    ] {
        assert!(!log.contains(header), "{log}");
    }
    for filter in ["docs", "docs/橙 [a]*"] {
        let log = chat(&f, &root, &format!("/diff all {filter}"));
        assert!(
            log.contains("1 file changed since your first message, “edit” · +1 −1")
                && log.contains("-old")
                && !log.contains("removed"),
            "{log}"
        );
    }
    assert!(chat(&f, &root, "/diff missing").contains(" in missing."));
    fs::write(&file, "several\n".repeat(800)).unwrap();
    let log = chat(&f, &root, "/diff docs");
    assert!(
        log.contains("+800 −1")
            && log.contains("/diff PATH")
            && log.matches("+several").count() < 400,
        "{log}"
    );
}

#[test]
fn checkpoint_overlaps_inference_but_tools_wait_for_it() {
    use nix::{sys::stat::Mode, unistd::mkfifo};
    use std::{
        os::unix::fs::{OpenOptionsExt, PermissionsExt},
        thread,
        time::{Duration, Instant},
    };
    let f = Fixture::new();
    let root = f.home.path().join("work");
    let bin = f.home.path().join("bin");
    fs::create_dir(&root).unwrap();
    fs::create_dir(&bin).unwrap();
    let gate = f.home.path().join("release");
    mkfifo(&gate, Mode::S_IRUSR | Mode::S_IWUSR).unwrap();
    let shim = bin.join("git");
    fs::write(
        &shim,
        r#"#!/bin/sh
case " $* " in
  *" ls-files "*)
    if test -p "$HOME/release"; then
      read -r signal < "$HOME/release" || exit 1
      test "$signal" = ready || exit 1
      test ! -e made.txt || : > "$HOME/ran-early"
    fi ;;
esac
exec /usr/bin/git "$@"
"#,
    )
    .unwrap();
    fs::set_permissions(&shim, fs::Permissions::from_mode(0o755)).unwrap();
    let mut child = f
        .cmd(&["--api-base", &f.base, "--allow-bash", "-p", "make a file"])
        .current_dir(&root)
        .env("PATH", format!("{}:/usr/bin:/bin", bin.display()))
        .spawn()
        .unwrap();
    let first = f.request("/responses");
    // A nonblocking writer can only open once Git is waiting at the
    // checkpoint. No fixed delay or second process is needed to signal it.
    let deadline = Instant::now() + Duration::from_secs(15);
    let mut release = loop {
        match fs::OpenOptions::new()
            .write(true)
            .custom_flags(nix::libc::O_NONBLOCK)
            .open(&gate)
        {
            Ok(file) => break file,
            Err(e) if e.raw_os_error() == Some(nix::libc::ENXIO) => {
                assert!(
                    child.try_wait().unwrap().is_none(),
                    "Coder exited before the checkpoint"
                );
                assert!(
                    Instant::now() < deadline,
                    "Git never reached the checkpoint"
                );
                thread::sleep(Duration::from_millis(10));
            }
            Err(e) => panic!("opening the checkpoint pipe: {e}"),
        }
    };
    fs::remove_file(&gate).unwrap();
    reply(first, 200, bash("echo made > made.txt"));
    let pending = session(&f).join(".state/pending.json");
    while !pending.is_file() && Instant::now() < deadline {
        thread::sleep(Duration::from_millis(10));
    }
    assert!(
        pending.is_file(),
        "the model reply should already be recorded"
    );
    assert!(!root.join("made.txt").exists());
    writeln!(release, "ready").unwrap();
    drop(release);
    reply(f.request("/responses"), 200, text("ok"));
    success(child);
    assert!(!f.home.path().join("ran-early").exists());
    assert!(root.join("made.txt").is_file());
    let log = chat(&f, &root, "/undo --yes");
    assert!(!root.join("made.txt").exists(), "{log}");
}

#[test]
fn shadow_reuses_committed_blobs_without_adding_project_objects() {
    let f = Fixture::new();
    let root = f.home.path().join("my repo");
    fs::create_dir(&root).unwrap();
    git(&root, &["init", "-q"]);
    for n in 0..20 {
        fs::write(root.join(format!("file{n}")), format!("version {n}\n")).unwrap();
    }
    git(&root, &["add", "."]);
    git(&root, &["commit", "-qm", "base"]);
    let initial = git(&root, &["count-objects", "-v"]);
    let index = fs::read(root.join(".git/index")).unwrap();
    fs::write(root.join("file1"), "unstaged\n").unwrap();
    task(&f, &root, "echo changed > file2");
    task(&f, &root, "echo more > file3");
    let repos = fs::read_dir(f.home.path().join("snapshots"))
        .unwrap()
        .map(|e| e.unwrap().path())
        .collect::<Vec<_>>();
    assert_eq!(repos.len(), 1);
    let objects = repos[0].join("objects");
    let alternate = fs::read_to_string(objects.join("info/alternates")).unwrap();
    assert_eq!(
        Path::new(alternate.trim()),
        root.join(".git/objects").canonicalize().unwrap()
    );
    let count: usize = fs::read_dir(&objects)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|dir| dir.file_name().unwrap().len() == 2)
        .map(|dir| fs::read_dir(dir).unwrap().count())
        .sum();
    assert!(count <= 10, "unexpectedly copied {count} objects");
    assert_eq!(git(&root, &["count-objects", "-v"]), initial);
    assert_eq!(fs::read(root.join(".git/index")).unwrap(), index);
    assert_eq!(fs::read(root.join("file1")).unwrap(), b"unstaged\n");
}

#[test]
fn gc_respects_locks_and_expiry_in_preview_and_apply() {
    use std::{os::unix::fs::symlink, time::SystemTime};
    let f = Fixture::new();
    let home = f.home.path();
    let mut locks = Vec::new();
    let mut cases = vec![];
    for kind in ["snapshots", "sessions", "trash"] {
        for expired in [false, true] {
            for lock in ["absent", "free", "held", "link"] {
                let id = format!("{kind}-{expired}-{lock}");
                let dir = home.join(kind).join(&id);
                fs::create_dir_all(&dir).unwrap();
                let (marker, lockfile, target) = if kind == "snapshots" {
                    fs::write(dir.join("workdir"), format!("{}/gone\n", home.display())).unwrap();
                    (dir.clone(), dir.join("freehand.lock"), dir.clone())
                } else {
                    fs::create_dir(dir.join(".state")).unwrap();
                    let (marker, target) = if kind == "sessions" {
                        (dir.join(".state/meta.json"), dir.join("log/outputs"))
                    } else {
                        fs::create_dir_all(home.join("trace").join(&id)).unwrap();
                        (dir.join(".trashed-at"), dir.clone())
                    };
                    fs::write(&marker, "{}").unwrap();
                    (marker, dir.join(".state/session.lock"), target)
                };
                fs::create_dir_all(&target).unwrap();
                fs::write(target.join("payload"), b"saved").unwrap();
                match lock {
                    "held" => {
                        let file = fs::File::create(&lockfile).unwrap();
                        file.lock().unwrap();
                        locks.push(file);
                    }
                    "link" => symlink(target.join("payload"), &lockfile).unwrap(),
                    "free" => fs::write(&lockfile, "").unwrap(),
                    _ => (),
                }
                if expired {
                    fs::File::open(marker)
                        .unwrap()
                        .set_modified(SystemTime::UNIX_EPOCH)
                        .unwrap();
                }
                cases.push((kind, id, target, lockfile, expired, lock));
            }
        }
    }
    let mut rows = vec![];
    for released in [false, true] {
        if released {
            locks.clear();
        }
        let preview = success(f.cmd(&["gc", "--dry-run"]).spawn().unwrap());
        for (_, _, target, lockfile, expired, lock) in &cases {
            if !released {
                assert!(target.join("payload").is_file());
                assert_eq!(lockfile.exists(), *lock != "absent");
            }
            if *expired && *lock == "link" {
                assert!(lockfile.is_symlink());
            }
        }
        let applied = success(f.cmd(&["gc"]).spawn().unwrap());
        for (i, (kind, id, target, _, expired, lock)) in cases.iter().enumerate() {
            let path = target.strip_prefix(home).unwrap().display().to_string();
            let listed = preview.contains(&path);
            let removed = applied.contains(&path);
            let gone = !target.join("payload").exists();
            assert_eq!(listed, removed, "{path}");
            assert_eq!(
                gone,
                *expired && *lock != "link" && (*lock != "held" || released),
                "{path}"
            );
            if *kind == "trash" {
                assert_eq!(!home.join("trace").join(id).exists(), gone);
            }
            rows.push(vec![
                released as u64,
                i as u64,
                listed as u64,
                removed as u64,
                gone as u64,
            ]);
        }
    }
    super::design::observe("gcLocks.json", &rows);
}
