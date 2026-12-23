//! Standalone viewer. No interpreter or host is linked here.

// Rust guideline compliant 2026-08-12

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = std::env::args_os().skip(1);
    let sessions = match args.next() {
        None => false,
        Some(arg) if arg == "--sessions" && args.next().is_none() => true,
        Some(arg) if arg == "--terminal-view" => {
            let path = args
                .next()
                .filter(|_| args.next().is_none())
                .ok_or("Missing terminal endpoint")?;
            let feed = coder_scope::live::connect(std::path::Path::new(&path))?;
            coder_scope::run(vec![feed])?;
            return Ok(());
        }
        _ => return Err("Usage: coder-scope [--sessions]".into()),
    };
    coder_scope::standalone(sessions)
}
