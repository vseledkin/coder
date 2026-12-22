//! Regression coverage that applies throughout the deployment.

// Rust guideline compliant 2026-08-12

use settings::{Invalid, migrate};
const DEFAULT: &str = "timeout_ms=30000\nattempts=3\nenabled=true\nttl=300\n";
#[test]
fn existing_installation() {
    assert_eq!(migrate("# production\n", "").unwrap(), DEFAULT);
    assert_eq!(migrate(DEFAULT, "").unwrap(), DEFAULT);
}
#[test]
fn legacy_units() {
    assert_eq!(
        migrate("timeout_s=15\nretries=0", "").unwrap(),
        "timeout_ms=15000\nattempts=1\nenabled=true\nttl=300\n"
    );
}
#[test]
fn modern_limits() {
    assert!(migrate("timeout_ms=86400000\nattempts=10", "").is_ok());
    for bad in [
        "timeout_ms=86400001",
        "attempts=11",
        "attempts=0",
        "timeout_ms=0",
        "timeout_s=18446744073709551615",
        "retries=18446744073709551615",
    ] {
        assert_eq!(migrate(bad, ""), Err(Invalid), "{bad}");
    }
}
#[test]
fn extensions_survive() {
    let text = "x_z = a=b\r\n  # migration\nx_a=prod";
    let doc = migrate(text, "").unwrap();
    assert_eq!(doc, format!("{DEFAULT}x_a=prod\nx_z=a=b\n"));
    assert_eq!(migrate(&doc, "").unwrap(), doc);
}
#[test]
fn malformed() {
    for bad in [
        "unknown=1",
        "ttl",
        "ttl=3\nttl=4",
        "enabled=True",
        "ttl=+9",
        "x_=value",
        "x_!=1",
        "x_abc=  ",
        "timeout_ms=-5",
    ] {
        assert_eq!(migrate(bad, ""), Err(Invalid), "{bad}");
    }
}
