//! Read the pinned F32 SafeTensors checkpoint without a model runtime.

// Rust guideline compliant 2026-08-12

use anyhow::{Context, Result, ensure};
use serde::Deserialize;
use std::collections::HashMap;

#[derive(Deserialize)]
struct Entry {
    dtype: String,
    shape: Vec<usize>,
    data_offsets: [usize; 2],
}

pub(super) struct Weights<'a> {
    data: &'a [u8],
    entries: HashMap<String, Entry>,
}

impl<'a> Weights<'a> {
    pub fn parse(bytes: &'a [u8]) -> Result<Self> {
        let (len, rest) = bytes.split_first_chunk::<8>().context("Short checkpoint")?;
        let (header, data) = rest
            .split_at_checked(usize::try_from(u64::from_le_bytes(*len))?)
            .context("Invalid checkpoint header")?;
        let mut fields: serde_json::Map<String, serde_json::Value> =
            serde_json::from_slice(header)?;
        fields.remove("__metadata__");
        let entries = serde_json::from_value(serde_json::Value::Object(fields))?;
        Ok(Self { data, entries })
    }

    pub fn read(&self, name: &str, shape: &[usize]) -> Result<Vec<f32>> {
        let e = self
            .entries
            .get(name)
            .with_context(|| format!("Missing Inworld tensor {name}"))?;
        ensure!(
            e.dtype == "F32" && e.shape == shape,
            "Wrong type or shape for {name}"
        );
        let [start, end] = e.data_offsets;
        let bytes = self.data.get(start..end).context("Invalid tensor extent")?;
        ensure!(
            bytes.len() == shape.iter().product::<usize>() * 4,
            "Wrong length for {name}"
        );
        Ok(bytes
            .as_chunks::<4>()
            .0
            .iter()
            .copied()
            .map(f32::from_le_bytes)
            .collect())
    }
}
