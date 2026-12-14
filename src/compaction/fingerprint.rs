//! Match Freehand's sorted, UTF-8 JSON fingerprints without copying the transcript.

// Rust guideline compliant 2026-08-12

use crate::session::hex;
use serde_json::Value;
use sha2::{Digest, Sha256};

struct Fingerprint {
    hash: Sha256,
    sorted: bool,
    scratch: Vec<u8>,
}

impl Fingerprint {
    fn array(&mut self, items: &[Value]) {
        self.hash.update(b"[");
        for (i, item) in items.iter().enumerate() {
            if i != 0 {
                self.hash.update(b", ");
            }
            self.value(item);
        }
        self.hash.update(b"]");
    }

    fn scalar(&mut self, value: &impl serde::Serialize) {
        self.scratch.clear();
        serde_json::to_writer(&mut self.scratch, value).expect("JSON values serialize");
        self.hash.update(&self.scratch);
    }

    fn value(&mut self, value: &Value) {
        match value {
            Value::Array(items) => self.array(items),
            Value::Object(map) => {
                self.hash.update(b"{");
                let mut entries: Vec<_> = map.iter().collect();
                if self.sorted {
                    entries.sort_unstable_by_key(|&(key, _)| key);
                }
                for (i, (key, field)) in entries.into_iter().enumerate() {
                    if i != 0 {
                        self.hash.update(b", ");
                    }
                    self.scalar(key);
                    self.hash.update(b": ");
                    self.value(field);
                }
                self.hash.update(b"}");
            }
            // The trace wire formatter already matches Python's exponent notation.
            Value::Number(n) if self.sorted && n.is_f64() => {
                self.hash
                    .update(crate::trace::wire::bytes(value).expect("JSON number"));
            }
            _ => self.scalar(value),
        }
    }
}

pub(super) fn digest(items: &[Value], sorted: bool) -> String {
    let mut state = Fingerprint {
        hash: Sha256::new(),
        sorted,
        scratch: Vec::new(),
    };
    state.array(items);
    hex(&state.hash.finalize())
}
