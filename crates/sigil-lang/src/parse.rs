//! Source-bounded scanner and recursive descent for Sigil 0.

// Rust guideline compliant 2026-08-12

use super::{
    Agent, Bindings, Edge, Expr, Guard, Node, Port, Program, Result, SOURCE_LIMIT, Span, Target,
};
use std::collections::BTreeMap;

const KEYWORDS: &[&str] = &[
    "sigil",
    "agent",
    "input",
    "output",
    "host",
    "needs",
    "node",
    "start",
    "fail",
    "success",
    "when",
    "otherwise",
    "each",
    "true",
    "false",
];

struct Parser<'a> {
    tokens: Vec<(&'a str, Span)>,
    pos: usize,
}

fn scan(source: &str) -> Result<Parser<'_>> {
    let mut tokens = Vec::new();
    let mut s = Span {
        start: 0,
        end: 0,
        line: 1,
        column: 1,
    };
    if source.len() > SOURCE_LIMIT {
        return Err(s.error("SG001", "source exceeds 256 KiB"));
    }
    let mut chars = source.char_indices().peekable();
    while let Some((i, c)) = chars.next() {
        s.start = i;
        s.end = i + c.len_utf8();
        let tail = &source[i..];
        let mut emit = true;
        match c {
            '\r' if tail.starts_with("\r\n") => continue,
            '\n' => {
                s.line += 1;
                s.column = 1;
                continue;
            }
            ' ' | '\t' => emit = false,
            '/' if tail.starts_with("//") => {
                emit = false;
                while let Some((j, ch)) = chars.next_if(|(_, ch)| !matches!(ch, '\n' | '\r' | '\0'))
                {
                    s.end = j + ch.len_utf8();
                }
            }
            '"' => {
                let mut escaped = false;
                loop {
                    let Some((j, ch)) = chars.next() else {
                        return Err(s.error("SG001", "unterminated string"));
                    };
                    if ch < ' ' {
                        return Err(s.error("SG001", "unescaped control character"));
                    }
                    s.end = j + ch.len_utf8();
                    if !escaped && ch == '"' {
                        break;
                    }
                    escaped = !escaped && ch == '\\';
                }
            }
            'a'..='z' | 'A'..='Z' | '_' | '0'..='9' => {
                while let Some((j, _)) =
                    chars.next_if(|(_, ch)| ch.is_ascii_alphanumeric() || *ch == '_')
                {
                    s.end = j + 1;
                }
                if s.end - i > 128 {
                    return Err(s.error("SG001", "identifier or numeral too long"));
                }
            }
            '-' if tail.starts_with("->") => {
                chars.next();
                s.end += 1;
            }
            '>' | '=' if tail.as_bytes().get(1) == Some(&b'=') => {
                chars.next();
                s.end += 1;
            }
            '{' | '}' | '(' | ')' | ':' | ',' | '=' | '.' | '<' | '>' | '?' => {}
            _ => return Err(s.error("SG001", "unexpected source character")),
        }
        let text = &source[s.start..s.end];
        if emit {
            tokens.push((text, s));
        }
        s.column += text.chars().count();
    }
    s.start = source.len();
    s.end = s.start;
    tokens.push(("", s));
    Ok(Parser { tokens, pos: 0 })
}

impl<'a> Parser<'a> {
    fn peek(&self) -> &'a str {
        self.tokens[self.pos].0
    }
    fn span(&self) -> Span {
        self.tokens[self.pos].1
    }
    fn eat(&mut self, t: &str) -> bool {
        if self.peek() == t {
            self.pos += 1;
            true
        } else {
            false
        }
    }
    fn need(&mut self, t: &str) -> Result<()> {
        if self.eat(t) {
            Ok(())
        } else {
            Err(self
                .span()
                .error("SG001", "unexpected token or incomplete declaration"))
        }
    }
    fn name(&mut self) -> Result<String> {
        let t = self.peek();
        if !t.starts_with(|c: char| c.is_ascii_alphabetic() || c == '_') || KEYWORDS.contains(&t) {
            return Err(self.span().error("SG001", "expected an identifier"));
        }
        self.pos += 1;
        Ok(t.to_owned())
    }
    fn nat(&mut self) -> Result<u64> {
        let t = self.peek();
        if t.len() > 1 && t.starts_with('0') {
            return Err(self.span().error("SG001", "leading zero in natural number"));
        }
        let n = t.parse().map_err(|_| {
            self.span()
                .error("SG001", "expected a 64-bit natural number")
        })?;
        self.pos += 1;
        Ok(n)
    }
    fn ports(&mut self, key: &str) -> Result<BTreeMap<String, String>> {
        let mut ports = BTreeMap::new();
        while self.eat(key) {
            let span = self.span();
            let name = self.name()?;
            self.need(":")?;
            let mut ty = self.name()?;
            if self.eat("<") {
                ty = format!("{ty}<{}>", self.name()?);
                self.need(">")?;
            }
            if ports.insert(name, ty).is_some() {
                return Err(span.error("SG101", "duplicate port"));
            }
        }
        Ok(ports)
    }
    fn port(&mut self) -> Result<Port> {
        let site = if self.eat("host") {
            "host".into()
        } else if self.eat("input") {
            "input".into()
        } else {
            self.name()?
        };
        self.need(".")?;
        Ok(Port {
            site,
            name: self.name()?,
        })
    }
    fn expr(&mut self) -> Result<Expr> {
        let t = self.peek();
        if self.eat("each") {
            self.need("(")?;
            let p = self.port()?;
            self.need(")")?;
            return Ok(Expr::Each(p));
        }
        if self.eat("true") {
            return Ok(Expr::Bool(true));
        }
        if self.eat("false") {
            return Ok(Expr::Bool(false));
        }
        if t.starts_with('"') {
            let text = serde_json::from_str(t)
                .map_err(|_| self.span().error("SG001", "invalid string literal"))?;
            self.pos += 1;
            return Ok(Expr::Text(text));
        }
        if t.starts_with(|c: char| c.is_ascii_digit()) {
            return self.nat().map(Expr::Nat);
        }
        if self.tokens.get(self.pos + 1).is_some_and(|x| x.0 == ".") {
            return self.port().map(Expr::Port);
        }
        self.name().map(Expr::Symbol)
    }
    fn bindings(&mut self, end: &str) -> Result<Bindings> {
        let mut args = Bindings::new();
        if self.eat(end) {
            return Ok(args);
        }
        loop {
            let span = self.span();
            let k = if self.eat("agent") {
                "agent".to_owned()
            } else {
                self.name()?
            };
            self.need("=")?;
            if args.insert(k, self.expr()?).is_some() {
                return Err(span.error("SG101", "duplicate binding"));
            }
            if self.eat(end) {
                return Ok(args);
            }
            self.need(",")?;
        }
    }
    fn edge(&mut self) -> Result<Edge> {
        let span = self.span();
        let source = self.port()?;
        self.need("->")?;
        let target = if self.eat("success") {
            self.need("(")?;
            Target::Success(self.bindings(")")?)
        } else if self.eat("fail") {
            Target::Fail(self.name()?)
        } else {
            Target::Site(self.name()?)
        };
        let guard = if self.eat("otherwise") {
            Guard::Otherwise
        } else if self.eat("when") {
            let selector = self.port()?;
            let op = self.peek();
            if !matches!(op, "<" | ">=" | "==") {
                return Err(self.span().error("SG001", "expected <, >= or =="));
            }
            self.pos += 1;
            let n = u128::from(self.nat()?);
            let (lower, upper) = match op {
                "<" => (0, Some(n)),
                ">=" => (n, None),
                _ => (n, Some(n + 1)),
            };
            Guard::Range {
                selector,
                lower,
                upper,
            }
        } else {
            Guard::Always
        };
        Ok(Edge {
            span,
            source,
            target,
            guard,
        })
    }
    fn agent(&mut self, span: Span) -> Result<Agent> {
        self.need("{")?;
        let inputs = self.ports("input")?;
        let outputs = self.ports("output")?;
        if outputs.is_empty() {
            return Err(span.error("SG001", "expected an output"));
        }
        let mut needs = BTreeMap::new();
        if self.eat("needs") {
            loop {
                let mut k = self.name()?;
                while self.eat(".") {
                    k.push('.');
                    k.push_str(&self.name()?);
                }
                if needs.insert(k, self.eat("?")).is_some() {
                    return Err(span.error("SG101", "duplicate capability"));
                }
                if !self.eat(",") {
                    break;
                }
            }
        }
        let mut nodes = BTreeMap::new();
        while self.eat("node") {
            let at = self.span();
            let name = self.name()?;
            self.need(":")?;
            let kind = self.name()?;
            self.need("{")?;
            let node = Node {
                span: at,
                kind,
                bindings: self.bindings("}")?,
            };
            if nodes.insert(name, node).is_some() {
                return Err(at.error("SG101", "duplicate node"));
            }
        }
        self.need("start")?;
        self.need("->")?;
        let start = self.name()?;
        let mut edges = Vec::new();
        while !self.eat("}") {
            edges.push(self.edge()?);
        }
        // Bound work for dominance and guard coverage on hostile source.
        if nodes.is_empty() || nodes.len() > 256 || edges.is_empty() || edges.len() > 1024 {
            return Err(span.error("SG001", "expected 1..256 nodes and 1..1024 edges"));
        }
        Ok(Agent {
            span,
            inputs,
            outputs,
            needs,
            nodes,
            start,
            edges,
        })
    }
}

pub(super) fn program(source: &str) -> Result<Program> {
    let mut p = scan(source)?;
    p.need("sigil")?;
    p.need("0")?;
    let mut agents = BTreeMap::new();
    while !p.peek().is_empty() {
        p.need("agent")?;
        let span = p.span();
        let name = p.name()?;
        if agents.insert(name, p.agent(span)?).is_some() {
            return Err(span.error("SG101", "duplicate agent"));
        }
        if agents.len() > 64 {
            return Err(span.error("SG001", "too many definitions"));
        }
    }
    if agents.is_empty() {
        return Err(p.span().error("SG001", "expected an agent"));
    }
    Ok(Program { version: 0, agents })
}
