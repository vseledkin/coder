//! Locate declarations by source, lexical owner, and conditional attributes.

// Rust guideline compliant 2026-08-12

use quote::ToTokens;
use sha2::{Digest, Sha256};
use std::fmt::Write;
use syn::{
    Attribute,
    visit::{self, Visit},
};

#[path = "footprint.rs"]
mod footprint;

#[derive(Default)]
struct Index {
    owners: Vec<String>,
    guards: Vec<String>,
    rows: Vec<String>,
    sites: Vec<String>,
}

fn text(t: &impl ToTokens) -> String {
    t.to_token_stream().to_string().escape_default().to_string()
}

impl Index {
    fn scope(&mut self, name: String, attrs: &[Attribute], visit: impl FnOnce(&mut Self)) {
        let depth = self.guards.len();
        self.guards.extend(
            attrs
                .iter()
                .filter(|a| {
                    ["cfg", "cfg_attr", "test"]
                        .iter()
                        .any(|key| a.path().is_ident(key))
                })
                .map(|a| text(&a.meta)),
        );
        self.owners.push(name);
        visit(self);
        self.owners.pop();
        self.guards.truncate(depth);
    }

    fn emit(&mut self, item: &impl ToTokens, sig: &syn::Signature, body: Option<&syn::Block>) {
        let digest = Sha256::digest(item.to_token_stream().to_string().as_bytes());
        let guard = if self.guards.is_empty() {
            "-".into()
        } else {
            self.guards.join(";")
        };
        let mut row = format!("{}\t{guard}\t", self.owners.join("::"));
        for byte in digest {
            write!(row, "{byte:02x}").unwrap();
        }
        self.sites
            .push(format!("{row}\t{}", footprint::row(sig, body)));
        self.rows.push(row);
    }
}

impl<'ast> Visit<'ast> for Index {
    fn visit_item_mod(&mut self, n: &'ast syn::ItemMod) {
        self.scope(n.ident.to_string(), &n.attrs, |s| {
            visit::visit_item_mod(s, n)
        });
    }
    fn visit_item_impl(&mut self, n: &'ast syn::ItemImpl) {
        let ty = text(&n.self_ty);
        let name = match &n.trait_ {
            Some((_, path, _)) => format!("<{ty} as {}>", text(path)),
            None => ty,
        };
        self.scope(name, &n.attrs, |s| visit::visit_item_impl(s, n));
    }
    fn visit_item_trait(&mut self, n: &'ast syn::ItemTrait) {
        self.scope(format!("trait {}", n.ident), &n.attrs, |s| {
            visit::visit_item_trait(s, n)
        });
    }
    fn visit_item_fn(&mut self, n: &'ast syn::ItemFn) {
        self.scope(n.sig.ident.to_string(), &n.attrs, |s| {
            s.emit(n, &n.sig, Some(&n.block));
            visit::visit_item_fn(s, n)
        });
    }
    fn visit_impl_item_fn(&mut self, n: &'ast syn::ImplItemFn) {
        self.scope(n.sig.ident.to_string(), &n.attrs, |s| {
            s.emit(n, &n.sig, Some(&n.block));
            visit::visit_impl_item_fn(s, n)
        });
    }
    fn visit_trait_item_fn(&mut self, n: &'ast syn::TraitItemFn) {
        self.scope(n.sig.ident.to_string(), &n.attrs, |s| {
            s.emit(n, &n.sig, n.default.as_ref());
            visit::visit_trait_item_fn(s, n)
        });
    }
    fn visit_foreign_item_fn(&mut self, n: &'ast syn::ForeignItemFn) {
        self.scope(n.sig.ident.to_string(), &n.attrs, |s| {
            s.emit(n, &n.sig, None);
            visit::visit_foreign_item_fn(s, n)
        });
    }
}

pub(super) fn rows(path: &str, tree: &syn::File) -> (Vec<String>, Vec<String>) {
    let mut index = Index::default();
    index.scope(path.to_owned(), &tree.attrs, |s| s.visit_file(tree));
    (index.rows, index.sites)
}

#[test]
fn lexical_identity_and_drift() {
    let sample = r#"
        #[cfg(test)] mod inner {
            trait Read { fn read(); }
            impl Read for A { fn read() {} }
            impl B { fn read() { fn nested() {} } }
            #[cfg(unix)] fn variant() {}
            #[cfg(windows)] fn variant() {}
        }
        fn outside() -> u8 { 1 }
    "#;
    let parse = |src: &str| rows("test.rs", &syn::parse_file(src).unwrap()).0;
    let before = parse(sample);
    let identities: Vec<_> = before
        .iter()
        .map(|row| row.rsplit_once('\t').unwrap().0)
        .collect();
    assert_eq!(
        identities,
        [
            "test.rs::inner::trait Read::read\tcfg (test)",
            "test.rs::inner::<A as Read>::read\tcfg (test)",
            "test.rs::inner::B::read\tcfg (test)",
            "test.rs::inner::B::read::nested\tcfg (test)",
            "test.rs::inner::variant\tcfg (test);cfg (unix)",
            "test.rs::inner::variant\tcfg (test);cfg (windows)",
            "test.rs::outside\t-",
        ]
    );
    assert_eq!(before, parse(&sample.replace("{ 1 }", "{1}")));
    let after = parse(&sample.replace("{ 1 }", "{ 2 }"));
    let (old, unchanged) = before.split_last().unwrap();
    let (new, others) = after.split_last().unwrap();
    assert_eq!(unchanged, others);
    assert_eq!(
        old.rsplit_once('\t').unwrap().0,
        new.rsplit_once('\t').unwrap().0
    );
    assert_ne!(old, new);
}
