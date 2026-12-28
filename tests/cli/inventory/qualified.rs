//! Locate declarations by source, lexical owner, and conditional attributes.

// Rust guideline compliant 2026-08-12

use quote::ToTokens;
use sha2::{Digest, Sha256};
use std::fmt::Write;
use syn::{
    Attribute,
    visit::{self, Visit},
};

#[derive(Default)]
struct Index {
    owners: Vec<String>,
    guards: Vec<String>,
    rows: Vec<String>,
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

    fn emit(&mut self, item: &impl ToTokens) {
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
            s.emit(n);
            visit::visit_item_fn(s, n)
        });
    }
    fn visit_impl_item_fn(&mut self, n: &'ast syn::ImplItemFn) {
        self.scope(n.sig.ident.to_string(), &n.attrs, |s| {
            s.emit(n);
            visit::visit_impl_item_fn(s, n)
        });
    }
    fn visit_trait_item_fn(&mut self, n: &'ast syn::TraitItemFn) {
        self.scope(n.sig.ident.to_string(), &n.attrs, |s| {
            s.emit(n);
            visit::visit_trait_item_fn(s, n)
        });
    }
    fn visit_foreign_item_fn(&mut self, n: &'ast syn::ForeignItemFn) {
        self.scope(n.sig.ident.to_string(), &n.attrs, |s| {
            s.emit(n);
            visit::visit_foreign_item_fn(s, n)
        });
    }
}

pub(super) fn rows(path: &str, tree: &syn::File) -> Vec<String> {
    let mut index = Index::default();
    index.scope(path.to_owned(), &tree.attrs, |s| s.visit_file(tree));
    index.rows
}
