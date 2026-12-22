//! Temporary bridge precedence and retained cache settings.

// Rust guideline compliant 2026-08-12

#[test]
fn bridge() {
    for pair in ["timeout_s=8\ntimeout_ms=7", "timeout_ms=7\ntimeout_s=8"] {
        let input = format!("{pair}\nattempts=3\nretries=0\nenabled=false\nttl=11");
        assert_eq!(
            settings::migrate(&input, "").unwrap(),
            "timeout_ms=8000\nattempts=1\nenabled=false\nttl=11\n"
        );
    }
}
