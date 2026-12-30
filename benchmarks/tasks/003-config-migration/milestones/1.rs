//! Initial unit conversions.

// Rust guideline compliant 2026-08-12

#[test]
fn units() {
    let doc = settings::migrate("timeout_s=12\nretries=2\nx_a=v", "").unwrap();
    assert_eq!(
        doc,
        "timeout_ms=12000\nattempts=3\nenabled=true\nttl=300\nx_a=v\n"
    );
    assert_eq!(settings::migrate(&doc, "").unwrap(), doc);
}
