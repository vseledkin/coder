//! Check concrete canonicalization before reporting the four typed fields.

// Rust guideline compliant 2026-08-12

use settings::migrate;

fn decode(text: &str) -> Option<Vec<u64>> {
    let mut lines = text.lines();
    let millis: u64 = lines.next()?.strip_prefix("timeout_ms=")?.parse().ok()?;
    let attempts: u64 = lines.next()?.strip_prefix("attempts=")?.parse().ok()?;
    let enabled: bool = lines.next()?.strip_prefix("enabled=")?.parse().ok()?;
    let ttl: u64 = lines.next()?.strip_prefix("ttl=")?.parse().ok()?;
    let expected =
        format!("timeout_ms={millis}\nattempts={attempts}\nenabled={enabled}\nttl={ttl}\n");
    if text != expected || migrate(text, "").ok()? != text {
        return None;
    }
    Some(vec![millis, attempts, enabled.into(), ttl])
}

fn main() {
    let cases = [
        ("timeout_s=7", ""),
        ("retries=4", ""),
        ("timeout_s=4\ntimeout_ms=25", ""),
        ("timeout_ms=800", "timeout_ms=3000"),
        ("enabled=false\nttl=91", ""),
        ("timeout_ms=86400000", ""),
        ("attempts=11", ""),
        ("ttl=9", "enabled=true"),
        ("", ""),
        ("retries=9", ""),
        ("retries=10", ""),
        ("timeout_s=0", ""),
        ("timeout_s=86401", ""),
        ("ttl=0", ""),
        ("ttl=86401", ""),
        ("timeout_ms=0", "timeout_ms=5"),
        ("attempts=2\nretries=99", ""),
        ("enabled=false\nttl=75", "enabled=true\nretries=0"),
        ("timeout_s=1\nretries=2", "timeout_ms=9\nattempts=10"),
        ("timeout_ms=1\nattempts=1\nttl=86400", ""),
        ("ttl=9", "enabled=false"),
    ];
    let mut rows: Vec<_> = cases
        .into_iter()
        .map(|(base, profile)| match migrate(base, profile) {
            Err(_) => vec![],
            Ok(text) => decode(&text).unwrap_or_else(|| vec![0]),
        })
        .collect();
    // Also exercise nonnumeric wire behavior on the final integration case.
    let extensions =
        "timeout_ms=3000\nattempts=1\nenabled=true\nttl=300\nx_A=one\nx_a=two=three\nx_z=last\n";
    if migrate(
        "timeout_ms=1\nx_A=one\nx_a=old",
        "timeout_s=3\nx_z=last\nx_a=two=three\nretries=0",
    )
    .as_deref()
        != Ok(extensions)
        || migrate(extensions, "").as_deref() != Ok(extensions)
        || migrate(
            "timeout_ms=7\ntimeout_s=bad",
            "attempts=2\nretries=18446744073709551616",
        )
        .as_deref()
            != Ok("timeout_ms=7\nattempts=2\nenabled=true\nttl=300\n")
        || [
            "x_a=1\nx_a=2",
            "ttl=0\nenabled=false",
            "enabled=1",
            "attempts=+2",
            "timeout_ms=18446744073709551616",
        ]
        .iter()
        .any(|bad| migrate("", bad).is_ok())
    {
        rows[19] = vec![0];
    }
    println!("{rows:?}");
}
