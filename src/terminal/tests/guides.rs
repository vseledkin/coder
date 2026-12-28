//! Check the advertised CLI and terminal surface against the feature map.

// Rust guideline compliant 2026-08-12

use super::super::input::COMMANDS;
use clap::CommandFactory;
use pulldown_cmark::{Event, Parser, Tag, TagEnd};
use std::{collections::BTreeSet, fs, path::Path};

fn advertised() -> BTreeSet<String> {
    fn commands(cmd: &clap::Command, prefix: &str, keys: &mut BTreeSet<String>) {
        for sub in cmd.get_subcommands().filter(|c| !c.is_hide_set()) {
            if sub.get_name() == "help" {
                continue; // Clap generates nested help for the same commands.
            }
            let key = format!("{prefix} {}", sub.get_name());
            keys.insert(key.clone());
            commands(sub, &key, keys);
        }
    }
    let mut cli = crate::Cli::command();
    cli.build();
    let mut keys: BTreeSet<_> = COMMANDS
        .iter()
        .map(|(name, _)| format!("/{name}"))
        .collect();
    keys.extend(["/exit", "/branch", "/clear", "coder help"].map(String::from));
    commands(&cli, "coder", &mut keys);
    for arg in cli.get_arguments().filter(|a| !a.is_hide_set()) {
        if let Some(name) = arg.get_long() {
            keys.insert(format!("--{name}"));
        }
        for alias in arg.get_all_aliases().unwrap_or_default() {
            keys.insert(format!("--{alias}"));
        }
    }
    keys
}

#[derive(Default)]
struct Section {
    body: String,
    image: bool,
}

// Neither a link destination, a heading nor a commented-out example counts.
fn section(page: &str, anchor: &str, root: &Path) -> Option<Section> {
    let mut heading = None;
    let mut image = None;
    let mut result = Section::default();
    let mut found = false;
    for event in Parser::new(page) {
        match event {
            Event::Start(Tag::Heading { .. }) if found => break,
            Event::Start(Tag::Heading { .. }) => heading = Some(String::new()),
            Event::End(TagEnd::Heading(_)) => {
                let mut slug = heading.take().unwrap().to_lowercase().replace(' ', "-");
                slug.retain(|c| c.is_alphanumeric() || matches!(c, '-' | '_'));
                found = slug == anchor;
            }
            Event::Start(Tag::Image { dest_url, .. }) if found => {
                image = Some((root.join(dest_url.as_ref()), String::new()));
            }
            Event::End(TagEnd::Image) if found => {
                let (path, alt) = image.take().unwrap();
                if !alt.trim().is_empty() && path.is_file() && imagesize::size(path).is_ok() {
                    result.image = true;
                }
            }
            Event::Text(t) | Event::Code(t) => {
                if let Some(title) = &mut heading {
                    title.push_str(&t);
                } else if let Some((_, alt)) = &mut image {
                    alt.push_str(&t);
                } else if found {
                    result.body.push(' ');
                    result.body.push_str(&t);
                }
            }
            _ => {}
        }
    }
    found.then_some(result)
}

fn documents(text: &str, key: &str) -> bool {
    fn part(c: char) -> bool {
        c.is_alphanumeric() || matches!(c, '-' | '_' | '/')
    }
    text.match_indices(key)
        .any(|(pos, _)| !text[..pos].ends_with(part) && !text[pos + key.len()..].starts_with(part))
}

#[test]
fn documented_commands() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let guides = root.join("doc-for-human");
    let expected = advertised();
    let mut seen = BTreeSet::new();
    let table = fs::read_to_string(root.join("verification/features.tsv")).unwrap();
    for row in table.lines().filter(|s| !s.starts_with('#')) {
        let fields: Vec<_> = row.split('\t').collect();
        let [keys, guide, owner, _, visual] = fields.as_slice() else {
            panic!("Bad feature row: {row}")
        };
        assert!(root.join(owner).is_file(), "Missing Rust owner: {owner}");
        let (file, anchor) = guide.split_once('#').unwrap();
        let path = guides.join(format!("{file}.md"));
        let page = fs::read_to_string(&path).unwrap_or_else(|e| panic!("{guide}: {e}"));
        let entry =
            section(&page, anchor, &guides).unwrap_or_else(|| panic!("Missing section: {guide}"));
        for key in keys.split(';') {
            assert!(seen.insert(key.to_owned()), "Duplicate feature: {key}");
            assert!(documents(&entry.body, key), "Document {key} in {guide}");
        }
        match *visual {
            "image" => assert!(entry.image, "Missing local image with alt text: {guide}"),
            "cli" | "private" | "variable" => (),
            _ => panic!("Missing visual decision: {guide}"),
        }
    }
    let drift = expected.symmetric_difference(&seen).collect::<Vec<_>>();
    assert!(
        drift.is_empty(),
        "Review verification/features.tsv for: {drift:?}"
    );
}

#[test]
fn documentation_controls() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("doc-for-human");
    let actual = fs::read_to_string(root.join("terminal.md")).unwrap();
    let cases = [
        actual.as_str(),
        "# Other\n/goal",
        "# Work toward a goal\n/goalkeeper\n<!-- /goal -->",
        "# Work toward a goal\n/goal\n![](screenshots/goal.png)",
        "# Work toward a goal\n/goal\n![Status](missing.png)",
    ];
    let rows: Vec<Vec<u64>> = cases
        .iter()
        .map(|page| {
            let entry = section(page, "work-toward-a-goal", &root);
            let command = entry.as_ref().is_some_and(|s| documents(&s.body, "/goal"));
            let image = entry.as_ref().is_some_and(|s| s.image);
            vec![
                entry.is_some().into(),
                command.into(),
                image.into(),
                (command && image).into(),
            ]
        })
        .collect();
    assert_eq!(rows[0][3], 1);
    assert!(rows[1..].iter().all(|r| r[3] == 0));
    crate::receipts::observe("documentationChecks.json", &rows);
}
