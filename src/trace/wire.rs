//! Serialize request bytes in the format hashed by the shared call trace.

// Rust guideline compliant 2026-08-12

use serde::Serialize;
use serde_json::{Value, ser::Formatter};
use std::io::{self, Write};

enum Wire {
    Python,
    Legacy,
}

impl Formatter for Wire {
    fn begin_array_value<W: Write + ?Sized>(
        &mut self,
        writer: &mut W,
        first: bool,
    ) -> io::Result<()> {
        if first {
            Ok(())
        } else {
            writer.write_all(b", ")
        }
    }
    fn begin_object_key<W: Write + ?Sized>(
        &mut self,
        writer: &mut W,
        first: bool,
    ) -> io::Result<()> {
        self.begin_array_value(writer, first)
    }
    fn begin_object_value<W: Write + ?Sized>(&mut self, writer: &mut W) -> io::Result<()> {
        writer.write_all(b": ")
    }
    fn write_string_fragment<W: Write + ?Sized>(
        &mut self,
        writer: &mut W,
        text: &str,
    ) -> io::Result<()> {
        let mut start = 0;
        for (i, ch) in text.char_indices().filter(|(_, c)| *c >= '\u{7f}') {
            writer.write_all(&text.as_bytes()[start..i])?;
            for unit in ch.encode_utf16(&mut [0; 2]) {
                write!(writer, "\\u{unit:04x}")?;
            }
            start = i + ch.len_utf8();
        }
        writer.write_all(&text.as_bytes()[start..])
    }
    fn write_f64<W: Write + ?Sized>(&mut self, writer: &mut W, value: f64) -> io::Result<()> {
        // Debug rounds some shortest decimal ties up. Python and serde_json
        // pick the even digit, but Python switches to exponents at 1e-5.
        let number = match self {
            Self::Legacy => format!("{value:?}"),
            Self::Python => serde_json::to_string(&value).map_err(io::Error::other)?,
        };
        if let Some(digits) = number.trim_start_matches('-').strip_prefix("0.0000")
            && !digits.is_empty()
        {
            if value.is_sign_negative() {
                writer.write_all(b"-")?;
            }
            writer.write_all(&digits.as_bytes()[..1])?;
            if digits.len() > 1 {
                write!(writer, ".{}", &digits[1..])?;
            }
            return writer.write_all(b"e-05");
        }
        if let Some((base, power)) = number.split_once('e') {
            let exponent = power.parse::<i32>().map_err(io::Error::other)?;
            write!(writer, "{base}e{exponent:+03}")
        } else {
            writer.write_all(number.as_bytes())
        }
    }
}

pub(crate) fn bytes(body: &Value) -> serde_json::Result<Vec<u8>> {
    encode(body, Wire::Python)
}

/// Older Coder releases sent Debug-rounded floats. Their hashes still
/// authenticate those original request bytes.
pub(super) fn legacy_bytes(body: &Value) -> serde_json::Result<Vec<u8>> {
    encode(body, Wire::Legacy)
}

fn encode(body: &Value, format: Wire) -> serde_json::Result<Vec<u8>> {
    let mut bytes = Vec::new();
    body.serialize(&mut serde_json::Serializer::with_formatter(
        &mut bytes, format,
    ))?;
    Ok(bytes)
}

#[cfg(test)]
mod tests {
    #[test]
    fn reference_bytes_keep_object_order_escapes_and_exponents() {
        let value = serde_json::json!({
            "z":["€🦀\n", 1e-6, 2e16],
            "a":true,
            "x":[1e-5, -1.23456e-5, 1e-4, 100_000_000_000_000.0 + 0.125],
        });
        assert_eq!(
            super::bytes(&value).unwrap(),
            br#"{"z": ["\u20ac\ud83e\udd80\n", 1e-06, 2e+16], "a": true, "x": [1e-05, -1.23456e-05, 0.0001, 100000000000000.12]}"#
        );
    }
}
