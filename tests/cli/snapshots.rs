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

#[test]
fn snapshot_rewind_joint() {
    let mut rows = Vec::new();
    for case in 0..4 {
        rows.extend(snapshot_joint::run(case));
    }
    assert_eq!(rows.len(), 32);
    assert!(rows.iter().all(|r| r.len() == 40));
    super::design::observe("snapshotRewindJoint.json", &rows);
}

mod snapshot_joint {
    use super::{Fixture, Path, bash, chat, fs, reply, session, success, text};
    use crate::{body, header};
    use serde_json::{Value, json};
    use std::{collections::HashSet, io::ErrorKind, path::PathBuf};

    const COMMAND: &str =
        r"printf 'b\000b' > binary && printf 'created\n' >> added && printf 'wrote\n'";
    const GUIDE: &str =
        "Use /rewind NUMBER to choose what to restore. /rewind NUMBER chat keeps files.";

    fn optional(path: &Path) -> Option<Vec<u8>> {
        match fs::read(path) {
            Ok(bytes) => Some(bytes),
            Err(e) if e.kind() == ErrorKind::NotFound => None,
            Err(e) => panic!("cannot read snapshot probe file: {e}"),
        }
    }

    fn read(path: &Path) -> Value {
        serde_json::from_slice(&fs::read(path).unwrap()).unwrap()
    }

    fn micros(v: &Value) -> u64 {
        let usd = v.as_f64().unwrap();
        let amount = (usd * 1_000_000.).round() as u64;
        assert_eq!(usd, amount as f64 / 1_000_000.);
        amount
    }

    fn prompt(s: &str) -> u64 {
        match s {
            "anchor" => 1,
            "edit" => 2,
            "audit" => 3,
            _ => panic!("unknown rewind prompt"),
        }
    }

    fn sequence(items: &[Value]) -> u64 {
        items.iter().fold(0, |n, item| {
            let code = match item["type"].as_str().unwrap() {
                "message" => {
                    let content = item["content"].as_array().unwrap();
                    assert_eq!(content.len(), 1);
                    let s = content[0]["text"].as_str().unwrap();
                    match (
                        item["role"].as_str().unwrap(),
                        content[0]["type"].as_str().unwrap(),
                        s,
                    ) {
                        ("user", "input_text", "anchor") => 1,
                        ("assistant", "output_text", "retained") => 2,
                        ("user", "input_text", t)
                            if t.starts_with("<context>\n")
                                && t.ends_with("</context>\n\nedit") =>
                        {
                            3
                        }
                        ("assistant", "output_text", "changed") => 6,
                        ("user", "input_text", "audit") => 7,
                        ("assistant", "output_text", "checked") => 8,
                        _ => panic!("unrecognized snapshot message"),
                    }
                }
                "function_call" => {
                    assert_eq!(item, &bash(COMMAND)["output"][0]);
                    4
                }
                "function_call_output" => {
                    assert_eq!(item["call_id"], "edit");
                    let s = item["output"].as_str().unwrap();
                    assert!(s.starts_with("wrote\n[exit 0, ") && s.ends_with("s]"));
                    5
                }
                _ => panic!("unrecognized snapshot item"),
            };
            n * 10 + code
        })
    }

    // The edited prompt is allowed Bash for this invocation only. Compare
    // each body with the actual durable transcript at the held request.
    fn post(f: &Fixture, wire: &mut Vec<Vec<Value>>) -> tiny_http::Request {
        let mut req = f.request("/responses");
        assert_eq!(req.method(), &tiny_http::Method::Post);
        assert!(header(&req, "Authorization").is_none());
        let sid = uuid::Uuid::parse_str(header(&req, "session_id").unwrap()).unwrap();
        let packet = body(&mut req);
        assert_eq!(packet["model"], "local");
        assert_eq!(packet["stream"], false);
        assert_eq!(packet["prompt_cache_key"], sid.simple().to_string());
        let dir = session(f);
        assert_eq!(
            read(&dir.join(".state/meta.json"))["session_id"],
            packet["prompt_cache_key"]
        );
        let tools = packet["tools"].as_array().unwrap();
        if matches!(wire.len(), 1 | 2) {
            assert_eq!(tools.len(), 1);
            assert_eq!(tools[0]["name"], "bash");
        } else {
            assert!(tools.is_empty());
        }
        let input = packet["input"].as_array().unwrap().clone();
        let mut disk = read(&dir.join("transcript.json"))["items"]
            .as_array()
            .unwrap()
            .clone();
        for item in &mut disk {
            if item["role"] == "assistant" {
                assert_eq!(
                    item.as_object_mut().unwrap().remove("id"),
                    Some(Value::Null)
                );
            }
        }
        assert_eq!(input, disk);
        match wire.len() {
            0 => assert_eq!(sequence(&input), 1),
            1 => assert_eq!(sequence(&input), 123),
            2 => assert_eq!(sequence(&input), 12345),
            3 => assert!(matches!(sequence(&input), 127 | 1234567)),
            _ => panic!("extra model request"),
        }
        wire.push(input);
        req
    }

    fn respond(req: tiny_http::Request, i: u64, mut response: Value) {
        response["usage"] = json!({"input_tokens":1000*i, "output_tokens":11*i,
            "input_tokens_details":{"cached_tokens":100*i,"cache_write_tokens":10*i}});
        reply(req, 200, response);
    }

    fn output(log: &str) -> (u64, u64) {
        if log.is_empty() {
            return (0, 0);
        }
        let failed = log.contains("/rewind failed,");
        let banner = log.lines().any(|s| s == "Rewind to before edit");
        let recalled = log.lines().any(|s| s == "edit");
        let conflict = log.contains("Conflicting changes in binary");
        let refused = log.contains(
            "/rewind failed, Undo refused. Conflicting files require interactive confirmation.",
        );
        let missing = log.contains("/rewind failed, No such message");
        let list = log.lines().any(|s| s == GUIDE);
        let class = match (banner, recalled, failed, conflict, refused, missing, list) {
            (true, true, false, false, false, false, false) => 1,
            (true, false, true, true, true, false, false) => 2,
            (false, false, true, false, false, true, false) => 3,
            (false, false, false, false, false, false, true) => 4,
            _ => panic!("unexpected rewind output: {log}"),
        };
        let mut choices = 0;
        if list {
            let mut next = 1;
            for line in log.lines() {
                if let Some((ordinal, label)) = line.split_once("  ")
                    && let Ok(n) = ordinal.parse::<usize>()
                {
                    assert_eq!(n, next);
                    next += 1;
                    choices = 10 * choices + prompt(label);
                }
            }
        }
        (class, choices)
    }

    struct Image {
        files: [Option<Vec<u8>>; 3],
        items: Vec<Value>,
        messages: Vec<Value>,
        meta: Value,
        log: Vec<Value>,
    }

    impl Image {
        fn capture(dir: &Path) -> Self {
            let files = ["transcript.json", "messages.json", "snapshots.json"]
                .map(|name| optional(&dir.join(name)));
            let transcript: Value = serde_json::from_slice(files[0].as_deref().unwrap()).unwrap();
            // These are clean checkpoints with no outstanding transcript edit.
            assert_eq!(
                read(&dir.join(".state/transcript.last_good.json")),
                transcript
            );
            let messages = serde_json::from_slice(files[1].as_deref().unwrap()).unwrap();
            let meta = read(&dir.join(".state/meta.json"));
            let log = fs::read_to_string(dir.join("log/journal.jsonl"))
                .unwrap()
                .lines()
                .map(|line| serde_json::from_str(line).unwrap())
                .collect();
            assert_eq!(meta["transcript_bytes"], files[0].as_ref().unwrap().len());
            for name in [".state/pending.json", ".state/checkpoint.json"] {
                assert!(!dir.join(name).try_exists().unwrap());
            }
            assert!(meta["billing_receipt"].is_null());
            assert!(meta["rewind_notice"].is_null());
            Self {
                files,
                items: transcript["items"].as_array().unwrap().clone(),
                messages,
                meta,
                log,
            }
        }

        fn index(&self, id: &str) -> [u64; 5] {
            let mut codes = 0;
            let mut linked = 0;
            let changes: Vec<Value> = self.files[2]
                .as_deref()
                .map(|b| serde_json::from_slice(b).unwrap())
                .unwrap_or_default();
            let shape = match changes.as_slice() {
                [] if self.files[2].is_none() => 0,
                [entry] => {
                    for key in ["commit", "end"] {
                        let hash = entry[key].as_str().unwrap();
                        assert!(
                            matches!(hash.len(), 40 | 64)
                                && hash.bytes().all(|c| c.is_ascii_hexdigit())
                        );
                    }
                    assert_ne!(entry["commit"], entry["end"]);
                    if entry["owner"] == id {
                        assert_eq!(entry["label"], "edit");
                        assert!(entry["time"].is_number() && entry["end_time"].is_number());
                        1
                    } else {
                        assert_eq!(entry.as_object().unwrap().len(), 2);
                        2
                    }
                }
                _ => panic!("unexpected checkpoint index"),
            };
            for message in &self.messages {
                let code = prompt(message["text"].as_str().unwrap());
                codes = codes * 10 + code;
                let at = message["items"].as_u64().unwrap() as usize;
                assert_eq!(sequence(&self.items[at..=at]), [0, 1, 3, 7][code as usize]);
                assert!(message["time"].is_number());
                if !message["commit"].is_null() {
                    let matched = changes
                        .iter()
                        .find(|e| e["commit"] == message["commit"])
                        .unwrap();
                    assert_eq!(matched["time"], message["time"]);
                    assert_eq!(matched["label"], message["text"]);
                    assert_eq!(matched["owner"], id);
                    linked += 1;
                }
            }
            [
                self.messages.len() as u64,
                codes,
                linked,
                changes.len() as u64,
                shape,
            ]
        }
    }

    // Observe the unfiltered journal, never infer a charge from what /rewind lists.
    fn ledger(
        image: &Image,
        id: &str,
        stage: usize,
        rewound: bool,
        posts: usize,
        wire: &[Vec<Value>],
    ) -> Vec<u64> {
        let meta = &image.meta;
        let calls = posts - usize::from(stage == 1);
        let mut order = vec![
            "session",
            "user",
            "model_call",
            "assistant",
            "usage",
            "result",
        ];
        if stage >= 1 {
            order.extend([
                "session",
                "user",
                "model_call",
                "tool_start",
                "tool_end",
                "usage",
                "model_call",
            ]);
        }
        if stage >= 2 {
            order.extend(["assistant", "usage", "result"]);
        }
        if stage >= 4 {
            order.push("session");
        }
        if rewound {
            order.push("rewind");
        }
        if stage >= 5 {
            order.push("session");
        }
        if stage >= 6 {
            order.extend([
                "session",
                "user",
                "model_call",
                "assistant",
                "usage",
                "result",
            ]);
        }
        if stage == 7 {
            order.push("session");
        }
        let types: Vec<_> = image
            .log
            .iter()
            .map(|e| e["type"].as_str().unwrap())
            .collect();
        assert_eq!(types, order, "raw journal at stage {stage}");
        let count = |name: &str| types.iter().filter(|&&s| s == name).count() as u64;
        let mut ids = Vec::new();
        let mut unique = HashSet::new();
        let mut sums = [0_u64; 5];
        let mut users = 0;
        let mut raw_users = 0;
        let mut starts = 0;
        let mut sessions = 0;
        for e in &image.log {
            match e["type"].as_str().unwrap() {
                "session" => {
                    assert_eq!(e["id"], id);
                    assert_eq!(e["resumed"], sessions > 0);
                    sessions += 1;
                }
                "model_call" => {
                    starts += 1;
                    assert_eq!(e["kind"], "request_start");
                    assert_eq!(e["turn"], starts);
                    assert_eq!(e["model"], "local");
                }
                "user" => {
                    raw_users += 1;
                    assert_eq!(prompt(e["text"].as_str().unwrap()), raw_users);
                    assert_eq!(e["queued"], false);
                }
                "tool_start" => {
                    assert_eq!(e["call_id"], wire[2][3]["call_id"]);
                    assert_eq!(e["name"], "bash");
                    assert_eq!(e["args"], wire[2][3]["arguments"]);
                }
                "tool_end" => {
                    assert_eq!(e["name"], "bash");
                    assert_eq!(e["exit_code"], 0);
                    assert!(
                        Path::new(e["output"].as_str().unwrap())
                            .ends_with("log/outputs/t002_c1.txt")
                    );
                    assert_eq!(e["killed"], false);
                    assert_eq!(e["call_id"], wire[2][4]["call_id"]);
                    assert_eq!(e["result"], wire[2][4]["output"]);
                }
                "rewind" => {
                    users = e["users"].as_u64().unwrap();
                    assert_eq!(users, 1);
                    assert_eq!(e["turn"], 3);
                }
                "usage" => {
                    let i = ids.len() as u64 + 1;
                    assert_eq!(e["kind"], "model_call");
                    assert_eq!(e["turn"], i);
                    assert_eq!(e["request"], i);
                    assert_eq!(e["model"], "local");
                    assert_eq!(e["request_model"], "local");
                    assert_eq!(e["usage_complete"], true);
                    assert_eq!(e["cache_measured"], true);
                    assert_eq!(e["cost_known"], true);
                    assert!(e.get("provider_cost_usd").is_none());
                    let stamp = e["billing_id"].as_str().unwrap();
                    assert!(!stamp.is_empty() && unique.insert(stamp));
                    ids.push(stamp);
                    let delta = amounts(e);
                    assert_eq!(delta, [1000 * i, 100 * i, 10 * i, 11 * i, 9550 * i]);
                    for (sum, amount) in sums.iter_mut().zip(delta) {
                        *sum += amount;
                    }
                }
                "result" => {
                    assert_eq!(e["session"], id);
                    assert_eq!(e["status"], if ids.len() == 1 { "done" } else { "replied" });
                    assert_eq!(amounts(&e["usage"]), sums);
                }
                _ => (),
            }
        }
        assert_eq!(starts, posts);
        assert_eq!(ids.len(), calls);
        let last = match &meta["last_billing_id"] {
            Value::Null => 0,
            v => ids.iter().position(|&id| Some(id) == v.as_str()).unwrap() + 1,
        };
        assert_eq!(last, calls);
        let counters = ["turn", "model_calls", "tool_calls", "bash_calls"]
            .map(|key| meta[key].as_u64().unwrap());
        let tools = u64::from(stage >= 1);
        assert_eq!(counters, [calls as u64, calls as u64, tools, tools]);
        assert_eq!(meta["usage_complete"], true);
        assert_eq!(meta["cost_known"], true);
        let totals = amounts(meta);
        assert_eq!(totals, sums);
        let mut fields = vec![
            count("rewind"),
            users,
            count("session"),
            count("model_call"),
            count("tool_start"),
            count("tool_end"),
            count("usage"),
            unique.len() as u64,
            last as u64,
        ];
        fields.extend(counters);
        fields.extend(totals);
        assert_eq!(fields.len(), 18);
        fields
    }

    fn amounts(v: &Value) -> [u64; 5] {
        let n = |k: &str| v[k].as_u64().unwrap();
        [
            n("input_tokens"),
            n("cached_tokens"),
            n("cache_write_tokens"),
            n("output_tokens"),
            micros(&v["cost_usd"]),
        ]
    }

    fn workspace(root: &Path) -> [u64; 3] {
        assert!(!root.join(".git").try_exists().unwrap());
        let binary = match fs::read(root.join("binary")).unwrap().as_slice() {
            b"a\0b" => 1,
            b"b\0b" => 2,
            b"z\0b" => 3,
            _ => panic!("unknown binary contents"),
        };
        let present = |name: &str, contents: &[u8]| match optional(&root.join(name)) {
            None => 0,
            Some(bytes) => {
                assert_eq!(bytes, contents);
                1
            }
        };
        let added = present("added", b"created\n");
        let outside = present("outside", b"keep\n");
        assert_eq!(
            fs::read_dir(root).unwrap().count() as u64,
            1 + added + outside
        );
        [binary, added, outside]
    }

    fn archives(dir: &Path, full: Option<&Image>) -> [u64; 2] {
        let mut files = 0;
        let mut equal = 0;
        let logs = dir.join("log/outputs");
        if logs.try_exists().unwrap() {
            for entry in fs::read_dir(logs).unwrap() {
                let entry = entry.unwrap();
                let name = entry.file_name();
                let name = name.to_str().unwrap();
                if name.starts_with("rewind-") && name.ends_with(".json") {
                    assert!(entry.file_type().unwrap().is_file());
                    files += 1;
                    let saved = read(&entry.path());
                    equal += u64::from(saved["items"].as_array().unwrap() == &full.unwrap().items);
                }
            }
        }
        [files, equal]
    }

    struct Trial {
        case: usize,
        f: Fixture,
        root: PathBuf,
        dir: PathBuf,
        wire: Vec<Vec<Value>>,
        images: Vec<Image>,
        rows: Vec<Vec<u64>>,
    }

    impl Trial {
        fn sample(&mut self, stage: usize, log: &str) {
            assert_eq!(stage, self.images.len());
            assert!(self.f.server.try_recv().unwrap().is_none());
            assert_eq!(session(&self.f), self.dir);
            assert_eq!(fs::read_dir(self.dir.parent().unwrap()).unwrap().count(), 1);
            let id = self.dir.file_name().unwrap().to_str().unwrap();
            let info = read(&self.dir.join("session.json"));
            assert_eq!(info["id"], id);
            assert_eq!(
                Path::new(info["cwd"].as_str().unwrap()),
                self.root.canonicalize().unwrap()
            );
            if stage >= 1 {
                let mut shadows = fs::read_dir(self.f.home.path().join("snapshots")).unwrap();
                let shadow = shadows.next().unwrap().unwrap().path();
                assert!(shadows.next().is_none());
                assert!(shadow.join("HEAD").is_file());
                let mark = fs::read(shadow.join("workdir")).unwrap();
                assert_eq!(
                    mark.strip_suffix(b"\n").unwrap(),
                    self.root
                        .canonicalize()
                        .unwrap()
                        .as_os_str()
                        .as_encoded_bytes()
                );
                let raw = fs::read(self.dir.join("log/outputs/t002_c1.txt")).unwrap();
                assert_eq!(raw, format!("$ {COMMAND}\nwrote\n").as_bytes());
            }
            let image = Image::capture(&self.dir);
            let rewound = self.case < 2 && stage >= 4;
            let audit = stage >= 6;
            let posts = self.wire.len();
            assert_eq!(
                posts,
                if stage == 0 {
                    1
                } else if audit {
                    4
                } else {
                    3
                }
            );
            let wire_code = sequence(self.wire.last().unwrap());
            let (class, choices) = output(log);
            let files = workspace(&self.root);
            let disk_code = sequence(&image.items);
            let index = image.index(id);
            let (wanted_items, wanted_messages) = match stage {
                0 => (12, 1),
                1 => (12345, 12),
                2..=5 if rewound => (12, 1),
                2..=5 => (123456, 12),
                6..=7 if rewound => (1278, 13),
                6..=7 => (12345678, 123),
                _ => unreachable!(),
            };
            assert_eq!(disk_code, wanted_items);
            assert_eq!(index[1], wanted_messages);
            let wanted_class = match stage {
                4 => [1, 1, 2, 3][self.case],
                5 | 7 => 4,
                _ => 0,
            };
            assert_eq!(class, wanted_class);
            assert_eq!(choices, if class == 4 { index[1] } else { 0 });
            if audit {
                assert_eq!(wire_code, if rewound { 127 } else { 1234567 });
            }
            let wanted_files = match (stage, self.case) {
                (0, _) => [1, 0, 0],
                (1 | 2, _) => [2, 1, 0],
                (4..=7, 1) => [1, 0, 1],
                (_, 2) => [3, 1, 1],
                _ => [2, 1, 1],
            };
            assert_eq!(files, wanted_files);
            assert_eq!(index[2], u64::from(stage >= 2 && !rewound));
            assert_eq!(
                index[4],
                if stage < 2 {
                    0
                } else if rewound && self.case == 1 {
                    2
                } else {
                    1
                }
            );
            if let Some(prev) = self.images.last() {
                assert!(image.log.starts_with(&prev.log));
                assert_eq!(image.meta["session_id"], prev.meta["session_id"]);
                if matches!(stage, 3 | 5 | 7) || (stage == 4 && !rewound) {
                    assert_eq!(image.files, prev.files);
                    assert_eq!(image.meta, prev.meta);
                }
                if stage == 1 || stage == 2 || stage == 6 {
                    assert!(image.items.starts_with(&prev.items));
                }
                if stage == 6 {
                    assert!(image.messages.starts_with(&prev.messages));
                    assert_eq!(image.files[2], prev.files[2]);
                }
                if stage == 4 && rewound {
                    assert_eq!(image.items, self.images[0].items);
                    assert_eq!(image.messages, self.images[0].messages);
                    assert_eq!(
                        image.meta["generation"],
                        prev.meta["generation"].as_u64().unwrap() + 1
                    );
                }
            }
            let full = if stage == 2 {
                Some(&image)
            } else {
                self.images.get(2)
            };
            let prefix = full.map_or(0, |saved| {
                image
                    .items
                    .iter()
                    .zip(&saved.items)
                    .take_while(|(a, b)| a == b)
                    .count() as u64
            });
            let same = [0, 1, 2]
                .map(|k| u64::from(full.is_some_and(|saved| image.files[k] == saved.files[k])));
            let backup = archives(&self.dir, full);
            assert_eq!(backup, [u64::from(rewound); 2]);
            if stage >= 2 {
                assert_eq!(prefix, if rewound { 2 } else { 6 });
                let intact = u64::from(!rewound && !audit);
                assert_eq!(
                    same,
                    [intact, intact, u64::from(!(rewound && self.case == 1))]
                );
            }
            let mut row = vec![
                self.case as u64,
                stage as u64,
                posts as u64,
                wire_code,
                class,
                choices,
            ];
            row.extend(files);
            row.extend([image.items.len() as u64, disk_code, prefix]);
            row.extend(index);
            row.extend(same);
            row.extend(backup);
            assert_eq!(row.len(), 22);
            row.extend(ledger(&image, id, stage, rewound, posts, &self.wire));
            self.rows.push(row);
            self.images.push(image);
        }
    }

    pub(super) fn run(case: usize) -> Vec<Vec<u64>> {
        let f = Fixture::new();
        let root = f.home.path().join("work");
        fs::create_dir(&root).unwrap();
        fs::write(root.join("binary"), b"a\0b").unwrap();
        let settings = json!({
            "provider":"openai-responses", "model":"local", "api_base":f.base,
            "auth":"none", "stream":false, "session_titles":"off", "status_line":false,
            "mid_turn_steering":false, "project_instructions":false,"progress_updates":false,
            "request_max_retries":0,"stream_max_retries":0,"unbounded_connection_retries":false,
            "pricing_per_token":{"per_million":[10,2,12,30]}
        });
        fs::write(f.home.path().join("config.json"), settings.to_string()).unwrap();
        let mut wire = Vec::new();
        let first = f
            .cmd(&["--context-policy", "full", "-p", "anchor"])
            .current_dir(&root)
            .spawn()
            .unwrap();
        respond(post(&f, &mut wire), 1, text("retained"));
        assert_eq!(success(first), "retained\n");
        let dir = session(&f);
        let mut trial = Trial {
            case,
            f,
            root,
            dir,
            wire,
            images: Vec::new(),
            rows: Vec::new(),
        };
        trial.sample(0, "");

        let edit = trial
            .f
            .cmd(&["-c", "--allow-bash", "-p", "edit"])
            .current_dir(&trial.root)
            .spawn()
            .unwrap();
        let req = post(&trial.f, &mut trial.wire);
        assert_eq!(workspace(&trial.root), [1, 0, 0]);
        respond(req, 2, bash(COMMAND));
        let held = post(&trial.f, &mut trial.wire);
        trial.sample(1, "");
        respond(held, 3, text("changed"));
        assert_eq!(success(edit), "changed\n");
        trial.sample(2, "");

        fs::write(trial.root.join("outside"), b"keep\n").unwrap();
        if case == 2 {
            fs::write(trial.root.join("binary"), b"z\0b").unwrap();
        }
        trial.sample(3, "");
        let line = match case {
            0 => "/rewind 2 chat",
            1 | 2 => "/rewind 2 files --yes",
            3 => "/rewind 9 files --yes",
            _ => unreachable!(),
        };
        let result = chat(&trial.f, &trial.root, line);
        trial.sample(4, &result);
        let list = chat(&trial.f, &trial.root, "/rewind");
        trial.sample(5, &list);

        let audit = trial
            .f
            .cmd(&["-c", "-p", "audit"])
            .current_dir(&trial.root)
            .spawn()
            .unwrap();
        respond(post(&trial.f, &mut trial.wire), 4, text("checked"));
        assert_eq!(success(audit), "checked\n");
        trial.sample(6, "");
        let final_list = chat(&trial.f, &trial.root, "/rewind");
        trial.sample(7, &final_list);
        assert_eq!(trial.rows.len(), 8);
        trial.rows
    }
}
