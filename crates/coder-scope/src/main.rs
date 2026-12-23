//! Standalone offline viewer. No interpreter or host is linked here.

// Rust guideline compliant 2026-08-12

fn main() -> eframe::Result {
    coder_scope::run(Vec::new())
}
