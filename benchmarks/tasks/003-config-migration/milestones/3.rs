//! Profiles override previous layers, including extension names.

// Rust guideline compliant 2026-08-12

#[test]
fn overlay() {
    assert_eq!(
        settings::migrate(
            "timeout_ms=6\nttl=19\nx_z=base",
            "timeout_s=2\nretries=2\nattempts=6\nenabled=false\nx_z=profile"
        )
        .unwrap(),
        "timeout_ms=2000\nattempts=3\nenabled=false\nttl=19\nx_z=profile\n"
    );
}
