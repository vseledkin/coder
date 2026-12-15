//! Run trusted hook lists according to the policy in Coder.Hooks.

// Rust guideline compliant 2026-08-12

pub(super) fn execute<T, E>(
    blocking: bool,
    entries: impl Iterator<Item = Result<T, E>>,
    mut invoke: impl FnMut(T) -> Result<(), E>,
) -> Result<(), E> {
    if blocking {
        let checked = entries.collect::<Result<Vec<_>, _>>()?;
        checked.into_iter().try_for_each(invoke)
    } else {
        for hook in entries.flatten() {
            let _ = invoke(hook);
        }
        Ok(())
    }
}
