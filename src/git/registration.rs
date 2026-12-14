//! Recognize complete, live records from Git's NUL-delimited worktree list.

// Rust guideline compliant 2026-08-12

pub(super) fn listed(list: &str, path: &str) -> bool {
    !path.is_empty()
        && list.ends_with("\0\0")
        && list.split("\0\0").any(|record| {
            let mut fields = record.split('\0');
            fields.next().and_then(|s| s.strip_prefix("worktree ")) == Some(path)
                && !fields.any(|field| matches!(field.split(' ').next(), Some("bare" | "prunable")))
        })
}
