//! Verify skill visibility and command expansion at the provider boundary.

// Rust guideline compliant 2026-08-12

use super::{Fixture, body, reply, success, text};
use std::fs;

fn submitted(f: &Fixture, prompt: &str) -> String {
    let child = f
        .cmd(&["--api-base", &f.base, "--allow-bash", "-p", prompt])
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
