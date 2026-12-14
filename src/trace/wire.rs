//! Serialize request bytes in the format hashed by the shared call trace.

// Rust guideline compliant 2026-08-12

use serde::Serialize;
use serde_json::{Value, ser::Formatter};
use std::io::{self, Write};

struct Wire;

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
        let number = format!("{value:?}");
        if let Some((base, power)) = number.split_once('e') {
            let exponent = power.parse::<i32>().map_err(io::Error::other)?;
            write!(writer, "{base}e{exponent:+03}")
        } else {
            writer.write_all(number.as_bytes())
        }
    }
}

pub(crate) fn bytes(body: &Value) -> serde_json::Result<Vec<u8>> {
    let mut bytes = Vec::new();
    body.serialize(&mut serde_json::Serializer::with_formatter(
        &mut bytes, Wire,
    ))?;
    Ok(bytes)
}

#[cfg(test)]
mod tests {
    #[test]
    fn reference_bytes_keep_object_order_escapes_and_exponents() {
        let value = serde_json::json!({"z":["€🦀\n", 1e-6, 2e16], "a":true});
        assert_eq!(
            super::bytes(&value).unwrap(),
            br#"{"z": ["\u20ac\ud83e\udd80\n", 1e-06, 2e+16], "a": true}"#
        );
    }
}
