//! Compare whole path components in both directions for file-to-folder changes.

// Rust guideline compliant 2026-08-12

use std::{collections::BTreeSet, path::Path};

// Index only the incoming paths. Generated build directories can contain
// far more ignored entries than there are files in the change.
pub(super) fn collide(incoming: &str, ignored: &str, fold: bool) -> bool {
    let key = |s: &str| if fold { s.to_lowercase() } else { s.to_owned() };
    let paths = incoming
        .split_terminator('\0')
        .map(key)
        .collect::<BTreeSet<_>>();
    let parents = paths
        .iter()
        .flat_map(|p| Path::new(p).ancestors().skip(1))
        .collect::<BTreeSet<_>>();
    ignored.split_terminator('\0').any(|name| {
        let name = key(name.trim_end_matches('/'));
        let path = Path::new(&name);
        parents.contains(path)
            || path
                .ancestors()
                .any(|p| p.to_str().is_some_and(|s| paths.contains(s)))
    })
}
