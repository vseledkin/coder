//! Run independent offline fixtures in bounded groups, returning input order.

// Rust guideline compliant 2026-08-12

use anyhow::{Result, ensure};

pub(crate) fn collect<T: Sync, U: Send>(
    inputs: &[T],
    workers: usize,
    run: impl Fn(&T) -> Result<U> + Sync,
) -> Result<Vec<U>> {
    ensure!(workers > 0, "empty fixture pool");
    if workers == 1 || inputs.len() < 2 {
        return inputs.iter().map(run).collect();
    }
    let run = &run;
    std::thread::scope(|scope| {
        let tasks: Vec<_> = inputs
            .chunks(inputs.len().div_ceil(workers))
            .map(|group| scope.spawn(move || group.iter().map(run).collect::<Result<Vec<_>>>()))
            .collect();
        // Joining in submission order keeps every row attached to its owner.
        // On failure the scope still waits for the other groups before exit.
        let mut rows = Vec::with_capacity(inputs.len());
        for task in tasks {
            rows.extend(task.join().expect("fixture worker panicked")?);
        }
        Ok(rows)
    })
}
