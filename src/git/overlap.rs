//! Compare whole path components in both directions for file-to-folder changes.

// Rust guideline compliant 2026-08-12

use icu_normalizer::ComposingNormalizer;
use std::{collections::BTreeSet, path::Path};

// Index only the incoming paths. Generated build directories can contain
// far more ignored entries than there are files in the change.
pub(super) fn collide(incoming: &str, ignored: &str, fold: bool) -> bool {
    // Git may return decomposed names for one checkout and composed names
    // for another. Even case-sensitive macOS volumes can alias the two.
    let nfc = ComposingNormalizer::new_nfc();
    let key = |s: &str| {
        // Match the snapshot alias check. Lowercase alone keeps Greek
        // final sigma distinct and misses multi-letter mappings such as ß.
        let name = if fold {
            s.to_lowercase().to_uppercase()
        } else {
            s.to_owned()
        };
        if !name.is_ascii() && (fold || cfg!(target_os = "macos")) {
            nfc.normalize(&name).into_owned()
        } else {
            name
        }
    };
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
