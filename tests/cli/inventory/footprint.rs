//! Local, unexpanded syntax only. Do not infer authority, purity or reachability.

// Rust guideline compliant 2026-08-12

use std::collections::BTreeSet;
use syn::{
    BinOp, Expr, FnArg, Signature, Type,
    visit::{self, Visit},
};

// Record named places, never actual arguments, literals or opaque token bodies.
fn place(e: &Expr) -> String {
    match e {
        Expr::Path(p) => path(&p.path),
        Expr::Field(f) => format!("{}.{}", place(&f.base), super::text(&f.member)),
        Expr::Index(i) => format!("{}[]", place(&i.expr)),
        Expr::Unary(u) if matches!(u.op, syn::UnOp::Deref(_)) => format!("*{}", place(&u.expr)),
        Expr::Paren(p) => place(&p.expr),
        Expr::Group(g) => place(&g.expr),
        Expr::Reference(r) => place(&r.expr),
        _ => "<expr>".into(),
    }
}

fn path(p: &syn::Path) -> String {
    p.segments
        .iter()
        .map(|s| s.ident.to_string())
        .collect::<Vec<_>>()
        .join("::")
}

#[derive(Default)]
struct Footprint {
    mutable: BTreeSet<String>,
    writes: BTreeSet<String>,
    calls: BTreeSet<String>,
    opaque: BTreeSet<String>,
}

impl<'ast> Visit<'ast> for Footprint {
    // A nested function gets its own qualified identity; closures and async
    // bodies are lexical sites and may run later, more than once or not at all.
    fn visit_item(&mut self, _: &'ast syn::Item) {}

    fn visit_expr(&mut self, e: &'ast Expr) {
        match e {
            Expr::Assign(a) => {
                self.writes.insert(place(&a.left));
            }
            Expr::Binary(b)
                if matches!(
                    b.op,
                    BinOp::AddAssign(_)
                        | BinOp::SubAssign(_)
                        | BinOp::MulAssign(_)
                        | BinOp::DivAssign(_)
                        | BinOp::RemAssign(_)
                        | BinOp::BitXorAssign(_)
                        | BinOp::BitAndAssign(_)
                        | BinOp::BitOrAssign(_)
                        | BinOp::ShlAssign(_)
                        | BinOp::ShrAssign(_)
                ) =>
            {
                self.writes.insert(place(&b.left));
            }
            Expr::Reference(r) if r.mutability.is_some() => {
                self.mutable.insert(format!("borrow:{}", place(&r.expr)));
            }
            Expr::Call(c) => {
                self.calls.insert(place(&c.func));
            }
            Expr::MethodCall(c) => {
                self.calls.insert(format!(".{}", c.method));
            }
            Expr::Unsafe(_) => {
                self.opaque.insert("unsafe".into());
            }
            Expr::Closure(_) => {
                self.opaque.insert("closure".into());
            }
            Expr::Async(_) => {
                self.opaque.insert("async".into());
            }
            Expr::Await(_) => {
                self.opaque.insert("await".into());
            }
            Expr::Verbatim(_) => {
                self.opaque.insert("verbatim".into());
            }
            _ => (),
        }
        visit::visit_expr(self, e);
    }

    fn visit_macro(&mut self, m: &'ast syn::Macro) {
        self.opaque.insert(format!("{}!", path(&m.path)));
    }
}

pub(super) fn row(sig: &Signature, block: Option<&syn::Block>) -> String {
    let mut f = Footprint::default();
    for arg in &sig.inputs {
        match arg {
            FnArg::Receiver(r) if r.mutability.is_some() => {
                f.mutable.insert("arg:self".into());
            }
            FnArg::Typed(t) if matches!(&*t.ty, Type::Reference(r) if r.mutability.is_some()) => {
                let name = match &*t.pat {
                    syn::Pat::Ident(id) => id.ident.to_string(),
                    _ => "<pattern>".into(),
                };
                f.mutable.insert(format!("arg:{name}"));
            }
            _ => (),
        }
    }
    if let Some(body) = block {
        f.visit_block(body);
    } else {
        f.opaque.insert("declaration".into());
    }
    [f.mutable, f.writes, f.calls, f.opaque]
        .map(|items| {
            if items.is_empty() {
                "-".to_owned()
            } else {
                items.into_iter().collect::<Vec<_>>().join(";")
            }
        })
        .join("\t")
}

#[test]
fn separates_deferred_calls_from_nested_items() {
    let f: syn::ItemFn = syn::parse_quote! {
        fn edit(s: &mut State) {
            fn nested() { forbidden(); }
            s.calls += 1;
            s.pending[2] = start();
            let _ = || report(&mut s.state);
            debug!("do not include this literal");
            s.save();
        }
    };
    assert_eq!(
        row(&f.sig, Some(&f.block)),
        "arg:s;borrow:s.state\ts.calls;s.pending[]\t.save;report;start\tclosure;debug!"
    );
}
