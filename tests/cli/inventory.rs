//! Enumerate unexpanded function declarations in every workspace source tree.

// Rust guideline compliant 2026-08-12

#[path = "inventory/qualified.rs"]
mod qualified;

use std::{env, fs, io::Write, path::Path};
use syn::visit::{self, Visit};

#[derive(Default)]
struct Declarations(Vec<String>);

impl<'ast> Visit<'ast> for Declarations {
    fn visit_signature(&mut self, sig: &'ast syn::Signature) {
        self.0.push(sig.ident.to_string());
        visit::visit_signature(self, sig);
    }
}

fn collect(dir: &Path, rows: &mut Vec<String>, symbols: &mut Vec<String>, sites: &mut Vec<String>) {
    for entry in fs::read_dir(dir).unwrap() {
        let entry = entry.unwrap();
        let kind = entry.file_type().unwrap();
        let path = entry.path();
        assert!(!kind.is_symlink(), "review source link {}", path.display());
        if kind.is_dir() {
            collect(&path, rows, symbols, sites);
        } else if path.extension().is_some_and(|ext| ext == "rs") {
            let source = fs::read_to_string(&path).unwrap();
            let tree =
                syn::parse_file(&source).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
            let mut names = Declarations::default();
            names.visit_file(&tree);
            let (found, local) = qualified::rows(&path.to_string_lossy().replace('\\', "/"), &tree);
            assert_eq!(
                found.len(),
                names.0.len(),
                "qualified count for {}",
                path.display()
            );
            symbols.extend(found);
            sites.extend(local);
            names.0.sort_unstable();
            // Retain multiplicity, including same-named methods and cfg variants.
            names.0.insert(0, path.to_string_lossy().replace('\\', "/"));
            rows.push(names.0.join(" "));
        }
    }
}

#[test]
fn system_functions() {
    let manifest = fs::read_to_string("Cargo.toml").unwrap();
    let workspace: toml::Value = toml::from_str(&manifest).unwrap();
    let mut rows = Vec::new();
    let mut symbols = Vec::new();
    let mut sites = Vec::new();
    collect(Path::new("src"), &mut rows, &mut symbols, &mut sites);
    for member in workspace["workspace"]["members"].as_array().unwrap() {
        collect(
            &Path::new(member.as_str().unwrap()).join("src"),
            &mut rows,
            &mut symbols,
            &mut sites,
        );
    }
    rows.sort_unstable();
    let observed = rows.join("\n") + "\n";
    if let Some(dir) = env::var_os("CODER_TEST_RECEIPTS") {
        fs::File::create_new(Path::new(&dir).join("system-functions.txt"))
            .unwrap()
            .write_all(observed.as_bytes())
            .unwrap();
    }
    symbols.sort_unstable();
    let qualified = symbols.join("\n") + "\n";
    if let Some(dir) = env::var_os("CODER_TEST_RECEIPTS") {
        fs::File::create_new(Path::new(&dir).join("system-symbols.tsv"))
            .unwrap()
            .write_all(qualified.as_bytes())
            .unwrap();
    }
    sites.sort_unstable();
    let footprints = sites.join("\n") + "\n";
    if let Some(dir) = env::var_os("CODER_TEST_RECEIPTS") {
        fs::File::create_new(Path::new(&dir).join("system-sites.tsv"))
            .unwrap()
            .write_all(footprints.as_bytes())
            .unwrap();
    }
    let expected = fs::read_to_string("verification/system-functions.txt").unwrap();
    if observed != expected {
        let diff = rows
            .iter()
            .map(String::as_str)
            .find(|row| !expected.lines().any(|old| old == *row))
            .or_else(|| {
                expected
                    .lines()
                    .find(|old| !observed.lines().any(|row| row == *old))
            });
        panic!(
            "Review system inventory drift at {:?}; compare system-functions.txt in the receipt directory",
            diff.and_then(|row| row.split_whitespace().next())
        );
    }
    let expected = fs::read_to_string("verification/system-symbols.tsv")
        .expect("Review system-symbols.tsv in the receipt directory");
    assert!(
        qualified == expected,
        "Review qualified Rust symbols and contract drift in system-symbols.tsv"
    );
    let expected = fs::read_to_string("verification/system-sites.tsv")
        .expect("Review system-sites.tsv in the receipt directory");
    assert!(
        footprints == expected,
        "Review direct Rust syntax sites in system-sites.tsv"
    );
}
