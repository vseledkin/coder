//! Keep the documentation entry points and runnable configuration examples usable.

// Rust guideline compliant 2026-08-12

use pulldown_cmark::{CodeBlockKind, Event, HeadingLevel, Options, Parser, Tag, TagEnd};
use std::{collections::HashSet, fs, path::Path};

// Local guide anchors use GitHub's hyphenated heading text.
fn has_heading(source: &str, anchor: &str) -> bool {
    let mut heading = String::new();
    for event in Parser::new(source) {
        match event {
            Event::Start(Tag::Heading { .. }) => heading.clear(),
            Event::Text(text) | Event::Code(text) => heading.push_str(&text),
            Event::End(TagEnd::Heading(_)) => {
                let mut slug = heading.trim().to_lowercase().replace(' ', "-");
                slug.retain(|c| c.is_alphanumeric() || matches!(c, '-' | '_'));
                if slug == anchor {
                    return true;
                }
            }
            _ => {}
        }
    }
    false
}

fn links(page: &Path) -> HashSet<String> {
    let text = fs::read_to_string(page).unwrap();
    let mut targets = HashSet::new();
    let mut titles = 0;
    let mut json = None;
    for event in Parser::new_ext(&text, Options::ENABLE_TABLES) {
        match event {
            Event::Start(Tag::Heading {
                level: HeadingLevel::H1,
                ..
            }) => titles += 1,
            Event::Start(Tag::Link { dest_url, .. } | Tag::Image { dest_url, .. }) => {
                if dest_url.contains("://") || dest_url.starts_with("mailto:") {
                    continue;
                }
                let (file, anchor) = dest_url.split_once('#').unwrap_or((&dest_url, ""));
                let path = if file.is_empty() {
                    page.to_owned()
                } else {
                    page.parent().unwrap().join(file)
                };
                assert!(
                    path.exists(),
                    "{} links to missing {dest_url}",
                    page.display()
                );
                if !anchor.is_empty() {
                    let source = fs::read_to_string(&path).unwrap();
                    assert!(
                        has_heading(&source, anchor),
                        "{} links to missing section {dest_url}",
                        page.display()
                    );
                }
                targets.insert(file.to_owned());
            }
            Event::Start(Tag::CodeBlock(CodeBlockKind::Fenced(lang)))
                if lang.as_ref() == "json" =>
            {
                json = Some(String::new());
            }
            Event::Text(body) => {
                if let Some(example) = &mut json {
                    example.push_str(&body);
                }
            }
            Event::End(TagEnd::CodeBlock) => {
                if let Some(example) = json.take() {
                    serde_json::from_str::<serde_json::Value>(&example)
                        .unwrap_or_else(|e| panic!("Invalid JSON in {}: {e}", page.display()));
                }
            }
            _ => {}
        }
    }
    assert_eq!(titles, 1, "Expected a single title in {}", page.display());
    targets
}

#[test]
fn guides_are_linked_and_configuration_examples_parse() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    assert!(links(&root.join("README.md")).contains("doc-for-human/README.md"));
    for directory in ["doc-for-human", "doc-for-agent"] {
        check_guides(&root.join(directory));
    }
}

fn check_guides(guides: &Path) {
    let index = links(&guides.join("README.md"));
    for entry in fs::read_dir(guides).unwrap() {
        let page = entry.unwrap().path();
        if page.extension().is_some_and(|ext| ext == "md") && page != guides.join("README.md") {
            let name = page.file_name().unwrap().to_str().unwrap();
            assert!(
                index.contains(name),
                "Missing index entry for {}",
                page.display()
            );
            assert!(
                links(&page).contains("README.md"),
                "No link back to the index in {}",
                page.display()
            );
        }
    }
}
