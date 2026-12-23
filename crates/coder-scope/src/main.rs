//! Standalone viewer. No interpreter or host is linked here.

// Rust guideline compliant 2026-08-12

fn main() -> Result<(), Box<dyn std::error::Error>> {
    let mut args = std::env::args_os().skip(1);
    let sessions = match args.next() {
        None => false,
        Some(arg) if arg == "--sessions" && args.next().is_none() => true,
        Some(arg) if arg == "--terminal-resume" => {
            let path = args.next().ok_or("Missing terminal endpoint")?;
            let base = args
                .next()
                .filter(|_| args.next().is_none())
                .ok_or("Missing replay boundary")?;
            coder_scope::live::restore(
                std::path::Path::new(&path),
                base.to_str().ok_or("Invalid replay boundary")?.parse()?,
            )?;
            return Ok(());
        }
        Some(arg) if arg == "--terminal-view" => {
            let path = args
                .next()
                .filter(|_| args.next().is_none())
                .ok_or("Missing terminal endpoint")?;
            coder_scope::live::relay(std::path::Path::new(&path))?;
            return Ok(());
        }
        _ => return Err("Usage: coder-scope [--sessions]".into()),
    };
    coder_scope::standalone(sessions)
}
