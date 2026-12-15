//! Select the best usable evidence independently for each field.

// Rust guideline compliant 2026-08-12

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Source {
    Provider,
    Official,
    Catalog,
    Offline,
}

impl Source {
    pub(crate) fn label(self) -> &'static str {
        match self {
            Self::Provider => "provider discovery",
            Self::Official => "official documentation",
            Self::Catalog => "provider catalog",
            Self::Offline => "offline estimate",
        }
    }

    fn ttl(self) -> u64 {
        // Recheck account limits daily and published reference data monthly.
        const DAY: u64 = 86400;
        match self {
            Self::Provider => DAY,
            _ => 30 * DAY,
        }
    }
}

#[derive(Clone, Copy)]
pub(crate) struct Evidence<T> {
    pub source: Source,
    pub value: T,
    pub at: Option<u64>,
    pub stale: bool,
}

/// Fresh observations outrank stale observations. An undated fallback
/// never overrides dated evidence. Reject future dates and zero epochs.
pub(crate) fn pick<T>(
    now: u64,
    provider: Option<(T, u64)>,
    official: Option<(T, u64)>,
    catalog: Option<(T, u64)>,
    fallback: Option<T>,
) -> Option<Evidence<T>> {
    let mut older = None;
    for (source, candidate) in [
        (Source::Provider, provider),
        (Source::Official, official),
        (Source::Catalog, catalog),
    ] {
        let Some((value, at)) = candidate else {
            continue;
        };
        if at == 0 || at > now {
            continue;
        }
        let item = Evidence {
            source,
            value,
            at: Some(at),
            stale: now - at > source.ttl(),
        };
        if !item.stale {
            return Some(item);
        }
        older.get_or_insert(item);
    }
    older.or_else(|| {
        fallback.map(|value| Evidence {
            source: Source::Offline,
            value,
            at: None,
            stale: false,
        })
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn trust_matrix() {
        let mut rows = vec![vec![
            Source::Provider.ttl(),
            Source::Official.ttl(),
            Source::Catalog.ttl(),
        ]];
        let now = 10_000_000;
        for p in 0..5 {
            for d in 0..5 {
                for c in 0..5 {
                    for offline in 0..2 {
                        let item = |id, source: Source, state| match state {
                            0 => None,
                            1 => Some((id, now - source.ttl())),
                            2 => Some((id, now - source.ttl() - 1)),
                            3 => Some((id, now + 1)),
                            _ => Some((id, 0)),
                        };
                        let best = pick(
                            now,
                            item(1, Source::Provider, p),
                            item(2, Source::Official, d),
                            item(3, Source::Catalog, c),
                            (offline == 1).then_some(4),
                        );
                        let result = best.map_or(0, |v| v.value);
                        assert!(result <= 4);
                        rows.push(vec![
                            p,
                            d,
                            c,
                            offline,
                            result,
                            u64::from(best.is_some_and(|v| v.stale)),
                        ]);
                    }
                }
            }
        }
        crate::receipts::observe("sourceTrust.json", &rows);
    }
}
