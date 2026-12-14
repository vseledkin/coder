//! Verify skill visibility and command expansion at the provider boundary.

// Rust guideline compliant 2026-08-12

use super::{Fixture, body, reply, success, text};
use std::fs;

fn submitted(f: &Fixture, prompt: &str) -> String {
    submitted_at(f, f.home.path(), prompt)
}

fn submitted_at(f: &Fixture, cwd: &std::path::Path, prompt: &str) -> String {
    let child = f
        .cmd(&["--api-base", &f.base, "--allow-bash", "-p", prompt])
        .current_dir(cwd)
        .spawn()
        .unwrap();
    let mut req = f.request("/responses");
    let message = body(&mut req)["input"][0]["content"][0]["text"]
        .as_str()
        .unwrap()
        .to_owned();
    reply(req, 200, text("ok"));
    success(child);
    message
}

#[test]
fn manual_flags_and_command_headers_survive_bom_and_legacy_newlines() {
    let f = Fixture::new();
    for (folder, body) in [
        (
            "bom",
            "\u{feff}---\nname: ' manual-bom '\ndisable-model-invocation: true\n---",
        ),
        (
            "carriage",
            "---\rname: manual-cr\rdisable-model-invocation: YES\r---\r",
        ),
        (
            "folded",
            "---\ndescription: legacy: syntax\ndisable-model-invocation: >\n  yes\n---\n",
        ),
        (
            "divider",
            "---\ndescription: | # example\n  text\n  ---\n  more\ndisable-model-invocation: true\n---\n",
        ),
    ] {
        let dir = f.home.path().join("skills").join(folder);
        fs::create_dir_all(&dir).unwrap();
        fs::write(dir.join("SKILL.md"), body).unwrap();
    }
    let commands = f.home.path().join("commands");
    fs::create_dir_all(&commands).unwrap();
    fs::write(
        commands.join("greet.md"),
        "\u{feff}---\rdescription: local menu text\r---\rHello $ARGUMENTS!\rEnjoy.\r",
    )
    .unwrap();
    let listing = success(f.cmd(&["skills"]).spawn().unwrap());
    assert_eq!(listing.matches("(manual only)").count(), 4, "{listing}");
    assert!(listing.contains("/divider  text --- more"));
    assert!(listing.contains("/manual-cr") && listing.contains("/manual-bom"));
    let request = submitted(&f, "/greet world");
    assert!(request.ends_with("Hello world!\nEnjoy.\n"));
    assert!(!request.contains("local menu text") && !request.contains("<skills>"));
    let manual = submitted(&f, "/manual-bom now");
    assert!(manual.ends_with("bom/SKILL.md first and follow it.\n\nnow\n"));
}

#[test]
fn project_skills_override_case_aliases_and_keep_literal_paths() {
    let f = Fixture::new();
    let repo = f.home.path().join("repo");
    let personal = f.home.path().join("skills/personal");
    let local = repo.join(".agents/skills/arg-$ARGUMENTS");
    fs::create_dir_all(&personal).unwrap();
    fs::create_dir_all(&local).unwrap();
    fs::write(
        personal.join("SKILL.md"),
        "---\nname: deploy\ndescription: personal version\n---",
    )
    .unwrap();
    fs::write(
        local.join("SKILL.md"),
        "---\nname: Deploy\ndescription: local version\ndisable-model-invocation: true\n---",
    )
    .unwrap();
    let before = submitted_at(&f, &repo, "/Deploy 123");
    assert!(before.contains("personal version"));
    assert!(before.ends_with("personal/SKILL.md first and follow it.\n\n123\n"));
    success(f.cmd(&["trust"]).current_dir(&repo).spawn().unwrap());
    let after = submitted_at(&f, &repo, "/DEPLOY 123");
    assert!(!after.contains("<skills>"));
    assert!(after.ends_with("arg-$ARGUMENTS/SKILL.md first and follow it.\n\n123\n"));
    let listing = success(f.cmd(&["skills"]).current_dir(&repo).spawn().unwrap());
    assert!(listing.contains("local version") && !listing.contains("personal version"));

    // A command file with the same name has priority over the skill.
    for folder in [".freehand", ".coder"] {
        let commands = repo.join(folder).join("commands");
        fs::create_dir_all(&commands).unwrap();
        fs::write(commands.join("Deploy.md"), format!("From {folder}")).unwrap();
    }
    let from_file = submitted_at(&f, &repo, "/deploy 456");
    assert!(from_file.ends_with("From .coder\n\n456\n"));
}

#[test]
fn trusted_instructions_count_normalized_characters_in_directory_order() {
    let f = Fixture::new();
    let repo = f.home.path().join("repo");
    let cwd = repo.join("middle/inside");
    fs::create_dir_all(&cwd).unwrap();
    super::runtime::git(&repo, &["init", "-q"]);
    fs::write(f.home.path().join("AGENTS.md"), "personal rules").unwrap();
    fs::write(repo.join("CLAUDE.md"), "unused fallback").unwrap();
    fs::write(repo.join("AGENTS.md"), "root rules").unwrap();
    let exact = format!("{}OK", "a\r\n".repeat(19_999));
    fs::write(repo.join("middle/CLAUDE.md"), exact).unwrap();
    let full = "🌲".repeat(40_000);
    fs::write(cwd.join("AGENTS.md"), format!("\u{feff}{full}omitted")).unwrap();
    success(f.cmd(&["trust"]).current_dir(&repo).spawn().unwrap());
    let request = submitted_at(&f, &cwd, "hello");
    let (_, rules) = request.split_once("personal rules").unwrap();
    let (_, rules) = rules.split_once("root rules").unwrap();
    let (_, rules) = rules.split_once("OK\n</project_instructions>").unwrap();
    assert!(rules.contains(&format!("{full}\n…[truncated")));
    assert!(!request.contains("unused fallback") && !request.contains("omitted"));
    assert_eq!(request.matches("…[truncated").count(), 1);
}

#[test]
fn manual_skill_metadata_stays_out_of_model_context() {
    let f = Fixture::new();
    let skills = f.home.path().join("skills");
    let long = format!(
        "---\nnotes: {}\ndisable-model-invocation: true\n---\n",
        "a".repeat(8200)
    );
    for (folder, source) in [
        (
            "padded",
            " ---  \r\nname: explicit-only\r\ndisable-model-invocation: yes\r\n--- \r\n",
        ),
        ("final", "---\ndisable-model-invocation: 1\n---"),
        ("quoted", "---\ndisable-model-invocation: ' YES  '\n---\n"),
        (
            "legacy",
            "---\ndescription: stage: private\ndisable-model-invocation: TRUE\n---\n",
        ),
        (
            "comment",
            "---\ndisable-model-invocation: true # manual\n---\n",
        ),
        ("large", long.as_str()),
    ] {
        let dir = skills.join(folder);
        fs::create_dir_all(&dir).unwrap();
        fs::write(dir.join("SKILL.md"), source).unwrap();
    }
    fs::create_dir(skills.join("visible")).unwrap();
    fs::write(
        skills.join("visible/SKILL.md"),
        b"---\nname: ''\ndescription: readable\n---\n\xff",
    )
    .unwrap();

    let listing = success(f.cmd(&["skills"]).spawn().unwrap());
    assert_eq!(listing.matches("(manual only)").count(), 6, "{listing}");
    assert!(listing.contains("/legacy  stage: private"));
    assert!(listing.contains("/visible  readable"));
    let message = submitted(&f, "/explicit-only staging");
    let context = message.split_once("</skills>").unwrap().0;
    assert!(context.contains("visible: readable"));
    assert_eq!(context.matches("/SKILL.md").count(), 1, "{context}");
    assert!(message.contains("padded/SKILL.md first and follow it.\n\nstaging"));
}

#[test]
fn markdown_commands_strip_padded_fences_and_preserve_arguments() {
    let f = Fixture::new();
    let commands = f.home.path().join("commands");
    fs::create_dir_all(&commands).unwrap();
    fs::write(
        commands.join("Plan-It.md"),
        " --- \r\ndescription: menu only\r\n---  \r\nStudy $ARGUMENTS.\r\nCheck $ARGUMENTS.",
    )
    .unwrap();
    let message = submitted(&f, "/PLAN-it issue 42");
    assert!(
        message.ends_with("Study issue 42.\nCheck issue 42.\n"),
        "{message:?}"
    );
    assert!(!message.contains("menu only"));
    let multiline = submitted(&f, "/plan-it\nissue 42\nnext line");
    assert!(multiline.ends_with("Study issue 42\nnext line.\nCheck issue 42\nnext line.\n"));
}

#[test]
fn skipped_project_skills_explain_the_omission_without_sending_metadata() {
    let f = Fixture::new();
    let cwd = f.home.path().join("repo");
    let skill = cwd.join(".agents/skills/internal");
    fs::create_dir_all(&skill).unwrap();
    let listing = || success(f.cmd(&["skills"]).current_dir(&cwd).spawn().unwrap());
    let empty = listing();
    assert!(empty.contains("NAME/SKILL.md") && empty.contains("not trusted"));
    assert!(!empty.contains(".agents"));
    for (present, trusted) in [(false, false), (true, false), (true, true)] {
        if present {
            fs::write(
                skill.join("SKILL.md"),
                "---\nname: internal\ndescription: private fixture\n---\n",
            )
            .unwrap();
        }
        if trusted {
            success(f.cmd(&["trust"]).current_dir(&cwd).spawn().unwrap());
        }
        let list = listing();
        assert_eq!(list.contains("private fixture"), trusted);
        assert_eq!(list.contains("not trusted"), !trusted);
        let child = f
            .cmd(&["--allow-bash", "--api-base", &f.base, "-p", "hello"])
            .current_dir(&cwd)
            .spawn()
            .unwrap();
        let mut req = f.request("/responses");
        let message = body(&mut req)["input"].to_string();
        reply(req, 200, text("ok"));
        let out = child.wait_with_output().unwrap();
        assert!(out.status.success(), "{out:?}");
        assert_eq!(message.contains("private fixture"), trusted);
        let err = String::from_utf8(out.stderr).unwrap();
        assert_eq!(
            err.contains("project skills are left out"),
            present && !trusted,
            "{err}"
        );
        assert!(!err.contains("private fixture"));
    }
}

#[test]
fn slash_commands_keep_captured_images_and_ignore_template_paths() {
    use base64::{Engine, engine::general_purpose::STANDARD};
    let f = Fixture::new();
    let home = f.home.path();
    fs::write(
        home.join("config.json"),
        r#"{"session_titles":"off","mid_turn_steering":false}"#,
    )
    .unwrap();
    fs::create_dir(home.join("commands")).unwrap();
    fs::write(
        home.join("commands/inspect.md"),
        "Check $ARGUMENTS against reference.png",
    )
    .unwrap();
    fs::write(home.join("reference.png"), b"\x89PNG\r\n\x1a\nprivate").unwrap();
    let original = b"\x89PNG\r\n\x1a\nfirst";
    let replacement = b"\x89PNG\r\n\x1a\nsecond";
    let file = home.join("shot.png");
    fs::write(&file, original).unwrap();
    let mut terminal = super::terminal::Terminal::open(&f, &["--api-base", &f.base]);
    terminal.wait("Ask anything");
    terminal.send("/inspect \x1b[200~shot.png\x1b[201~");
    terminal.wait("/inspect @[Image #1]");
    fs::write(&file, replacement).unwrap();
    for (line, prefix, expected, answer) in [
        ("\r", "Check ", original.as_slice(), "first captured"),
        (
            "/review shot.png\r",
            "Review my",
            replacement.as_slice(),
            "second captured",
        ),
    ] {
        terminal.send(line);
        let mut req = f.request("/responses");
        let data = body(&mut req);
        let content = &data["input"].as_array().unwrap().last().unwrap()["content"];
        assert!(content[0]["text"].as_str().unwrap().starts_with(prefix));
        assert_eq!(content.as_array().unwrap().len(), 2);
        assert_eq!(
            content[1]["image_url"],
            format!("data:image/png;base64,{}", STANDARD.encode(expected))
        );
        reply(req, 200, text(answer));
        terminal.wait(answer);
        terminal.wait("shortcuts");
    }
    terminal.send("next\r");
    let held = f.request("/responses");
    terminal.wait("esc to interrupt");
    terminal.send("/inspect later\r");
    terminal.wait("take back");
    reply(held, 200, text("ready"));
    let mut req = f.request("/responses");
    let data = body(&mut req);
    let parts = &data["input"].as_array().unwrap().last().unwrap()["content"];
    assert_eq!(parts.as_array().unwrap().len(), 1);
    assert_eq!(parts[0]["text"], "Check later against reference.png");
    reply(req, 200, text("queued text only"));
    terminal.wait("queued text only");
    terminal.finish();
}

#[test]
fn explicit_no_project_stays_personal_when_reopened_and_branched() {
    use serde_json::{Value, json};
    use std::{io::Write, process::Stdio};
    for marker in [None, Some(false), Some(true)] {
        let f = Fixture::new();
        let home = f.home.path();
        let cwd = home.join("workspaces/scratch");
        let session = home.join("sessions/scratch");
        for path in [
            home.join("commands"),
            cwd.join(".coder/commands"),
            cwd.join(".agents/skills/local"),
            session.join(".state"),
        ] {
            fs::create_dir_all(path).unwrap();
        }
        let cwd = cwd.canonicalize().unwrap();
        fs::write(home.join("commands/check.md"), "personal $ARGUMENTS").unwrap();
        fs::write(cwd.join(".coder/commands/check.md"), "project $ARGUMENTS").unwrap();
        fs::write(
            cwd.join(".agents/skills/local/SKILL.md"),
            "---\ndescription: local description\n---",
        )
        .unwrap();
        fs::write(cwd.join("AGENTS.md"), "local instructions").unwrap();
        success(f.cmd(&["trust"]).current_dir(&cwd).spawn().unwrap());

        let mut info = json!({"id":"scratch","cwd":cwd,"interactive":true});
        let mut config = json!({"model":"fixture","api_base":f.base,"workdir":cwd});
        if let Some(stale) = marker {
            info["project"] = Value::Null;
            if stale {
                config["project_instructions"] = json!(true);
            }
        }
        fs::write(session.join("session.json"), info.to_string()).unwrap();
        fs::write(session.join("config.json"), config.to_string()).unwrap();
        let mut child = f
            .cmd(&["--resume", "scratch", "--plain", "--allow-bash"])
            .stdin(Stdio::piped())
            .spawn()
            .unwrap();
        writeln!(
            child.stdin.take().unwrap(),
            "/skills\n/check here\n/fork\n/new\n/quit"
        )
        .unwrap();
        let mut req = f.request("/responses");
        let data = body(&mut req);
        let sent = data["input"][0]["content"][0]["text"].as_str().unwrap();
        let project = marker.is_none();
        assert_eq!(sent.contains("local instructions"), project);
        assert_eq!(sent.contains("local description"), project);
        assert!(sent.ends_with(if project {
            "project here"
        } else {
            "personal here"
        }));
        reply(req, 200, text("ready"));
        let output = child.wait_with_output().unwrap();
        assert!(output.status.success(), "{output:?}");
        let listing = String::from_utf8(output.stdout).unwrap();
        assert_eq!(listing.contains("local description"), project);
        assert!(!listing.contains("not trusted"));
        assert!(
            !String::from_utf8(output.stderr)
                .unwrap()
                .contains("project instructions")
        );
        let mut copies = 0;
        for item in fs::read_dir(home.join("sessions")).unwrap() {
            let dir = item.unwrap().path();
            if dir == session {
                continue;
            }
            copies += 1;
            let read = |name: &str| {
                serde_json::from_slice::<Value>(&fs::read(dir.join(name)).unwrap()).unwrap()
            };
            let info = read("session.json");
            let cfg = read("config.json");
            assert_eq!(info["cwd"], json!(cwd));
            assert_eq!(
                info.get("project"),
                Some(if project { &info["cwd"] } else { &Value::Null })
            );
            assert_eq!(cfg["workdir"], json!(cwd));
            assert_eq!(cfg["project_instructions"], project);
        }
        assert_eq!(copies, 2);
    }
}
