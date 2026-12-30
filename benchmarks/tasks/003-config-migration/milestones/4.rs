//! Modern precedence supersedes the bridge.

// Rust guideline compliant 2026-08-12

#[test]
fn new_ui() {
    assert_eq!(
        settings::migrate(
            "timeout_s=bad\ntimeout_ms=12\nretries=4",
            "retries=999\nattempts=1"
        )
        .unwrap(),
        "timeout_ms=12\nattempts=1\nenabled=true\nttl=300\n"
    );
}
