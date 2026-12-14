//! Prefix compression for adjacent call trace requests.

// Rust guideline compliant 2026-08-12

pub(super) fn common<T: PartialEq>(before: &[T], after: &[T]) -> usize {
    before.iter().zip(after).take_while(|(a, b)| a == b).count()
}

pub(super) fn valid(
    previous: u64,
    len: usize,
    n: u64,
    keep: usize,
    added: usize,
    items: usize,
) -> bool {
    n > previous && keep <= len && keep.checked_add(added) == Some(items)
}
