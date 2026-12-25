//! Open drafts and transcripts in the configured terminal editor.

// Rust guideline compliant 2026-08-12

use super::{Screen, clean};
use std::{
    env, fs,
    io::{self, Write},
    os::unix::fs::PermissionsExt,
    path::{Path, PathBuf},
    process::Command,
};

fn executable(name: &str) -> Option<PathBuf> {
    env::split_paths(&env::var_os("PATH")?)
        .map(|dir| dir.join(name))
        .find(|p| fs::metadata(p).is_ok_and(|m| m.is_file() && m.permissions().mode() & 0o111 != 0))
}

fn command(raw: &str, path: &Path, draft: Option<&str>) -> io::Result<Command> {
    let args = shlex::split(raw).ok_or_else(|| {
        io::Error::new(
            io::ErrorKind::InvalidInput,
            "Check quoting in $VISUAL or $EDITOR",
        )
    })?;
    let mut args = args.iter();
    let program = args.next().map_or("vi", String::as_str);
    let mut cmd = Command::new(program);
    cmd.args(args);
    if let Some(text) = draft {
        // macOS can provide pico as nano, and vim.basic can be installed as vi.
        let resolved = executable(program)
            .and_then(|p| p.canonicalize().ok())
            .unwrap_or_else(|| PathBuf::from(program));
        let name = resolved
            .file_name()
            .and_then(|v| v.to_str())
            .unwrap_or(program);
        let line = text.matches('\n').count() + 1;
        let col = text.rsplit('\n').next().unwrap_or_default().chars().count() + 1;
        match name.split('.').next().unwrap_or_default() {
            "vim" | "nvim" | "gvim" | "mvim" => cmd.arg("+normal! G$"),
            "vi" | "nvi" | "pico" => cmd.arg(format!("+{line}")),
            "nano" | "rnano" => cmd.arg(format!("+{line},{col}")),
            "emacs" | "emacsclient" | "micro" => cmd.arg(format!("+{line}:{col}")),
            _ => &mut cmd,
        };
    }
    cmd.arg(path);
    Ok(cmd)
}

impl Screen {
    pub(super) fn editor(&mut self) -> io::Result<()> {
        self.voice_detach();
        let mut file = tempfile::Builder::new().suffix(".md").tempfile()?;
        file.write_all(self.input.as_bytes())?;
        self.external_editor(file.path(), true)?;
        let bytes = fs::read(file.path())?;
        let text = String::from_utf8_lossy(&bytes).replace("\r\n", "\n");
        let edited = clean(text.strip_suffix('\n').unwrap_or(&text));
        if edited != self.input {
            self.checkpoint(false);
            self.edits.marks.clear();
            self.input = edited;
        }
        self.cursor = self.input.len();
        self.selected = 0;
        Ok(())
    }

    pub(super) fn external_editor(&mut self, path: &Path, draft: bool) -> io::Result<()> {
        let raw = ["VISUAL", "EDITOR"]
            .into_iter()
            .find_map(|var| env::var(var).ok().filter(|s| !s.is_empty()))
            .unwrap_or_else(|| {
                if draft && executable("nano").is_some() {
                    "nano"
                } else {
                    "vi"
                }
                .into()
            });
        let mut cmd = command(&raw, path, draft.then_some(self.input.as_str()))?;
        self.run_external(&mut cmd)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn cursor_arguments_follow_the_resolved_editor_and_preserve_quoted_options() {
        let dir = tempfile::tempdir().unwrap();
        let path = dir.path().join("draft file.md");
        for (name, arg) in [
            ("vim.basic", "+normal! G$"),
            ("nvim", "+normal! G$"),
            ("nano", "+2,6"),
            ("micro", "+2:6"),
            ("emacs", "+2:6"),
            ("vi", "+2"),
        ] {
            let program = dir.path().join(name);
            let cmd = command(program.to_str().unwrap(), &path, Some("first\n界abcé")).unwrap();
            assert_eq!(
                cmd.get_args().collect::<Vec<_>>(),
                [std::ffi::OsStr::new(arg), path.as_os_str()]
            );
        }
        let cmd = command("'/my editor/code' --wait 'a b'", &path, Some("a")).unwrap();
        assert_eq!(cmd.get_program(), "/my editor/code");
        assert_eq!(
            cmd.get_args().collect::<Vec<_>>(),
            ["--wait", "a b", path.to_str().unwrap()]
        );
        assert!(command("bad 'argument", &path, None).is_err());
    }
}
