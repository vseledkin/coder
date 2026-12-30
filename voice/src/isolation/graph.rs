//! Rust graph for Inworld Voice Isolator v1 realtime. GGML is the tensor
//! backend shared with Whisper, not a second model implementation.
//!
//! Tensor dimensions here are fastest first. All native pointers are private,
//! owned by the plan's arenas, and destroyed only after synchronous execution.

// Rust guideline compliant 2026-08-12

use super::{BANDS, BINS, BLOCK, weights::Weights};
use anyhow::{Result, ensure};
use std::ptr::null_mut;
use whisper_rs::whisper_rs_sys as gg;

type Tensor = *mut gg::ggml_tensor;
type Ctx = *mut gg::ggml_context;
const F32: gg::ggml_type = gg::ggml_type_GGML_TYPE_F32;
const F16: gg::ggml_type = gg::ggml_type_GGML_TYPE_F16;
const I32: gg::ggml_type = gg::ggml_type_GGML_TYPE_I32;
const T: i64 = BLOCK as i64;
const B: i64 = BANDS as i64;
const WIDTH: i64 = 512;
const WINDOW: usize = 1200;
// Leave room to append an entire block before retiring the oldest keys.
const RING: usize = 1280;
pub(super) const INPUT: usize = 192;
pub(super) const OUTPUT: usize = 352;

/// Own the graph allocator, both metadata arenas and persistent storage.
struct Memory {
    backend: gg::ggml_backend_t,
    weights: Ctx,
    ops: Ctx,
    buffer: gg::ggml_backend_buffer_t,
    allocator: gg::ggml_gallocr_t,
}

impl Drop for Memory {
    fn drop(&mut self) {
        // SAFETY: every handle has one owner, including on partial initialization.
        unsafe {
            if !self.allocator.is_null() {
                gg::ggml_gallocr_free(self.allocator);
            }
            if !self.buffer.is_null() {
                gg::ggml_backend_buffer_free(self.buffer);
            }
            if !self.ops.is_null() {
                gg::ggml_free(self.ops);
            }
            if !self.weights.is_null() {
                gg::ggml_free(self.weights);
            }
            gg::ggml_backend_free(self.backend);
        }
    }
}

impl Memory {
    fn new(cpu: bool) -> Result<Self> {
        // SAFETY: the backend owns its device resources. Metadata arenas do not
        // hold tensor data; the allocator and persistent buffer own that memory.
        unsafe {
            let backend = if cpu {
                gg::ggml_backend_cpu_init()
            } else {
                gg::ggml_backend_init_best()
            };
            ensure!(!backend.is_null(), "No GGML isolation backend");
            let mut mem = Self {
                backend,
                weights: null_mut(),
                ops: null_mut(),
                buffer: null_mut(),
                allocator: null_mut(),
            };
            if gg::ggml_backend_is_cpu(backend) {
                gg::ggml_backend_cpu_set_n_threads(backend, 8);
            }
            let arena = || {
                gg::ggml_init(gg::ggml_init_params {
                    mem_size: 8 << 20,
                    mem_buffer: null_mut(),
                    no_alloc: true,
                })
            };
            mem.weights = arena();
            mem.ops = arena();
            mem.allocator = gg::ggml_gallocr_new(gg::ggml_backend_get_default_buffer_type(backend));
            ensure!(
                !mem.weights.is_null() && !mem.ops.is_null() && !mem.allocator.is_null(),
                "Cannot allocate isolation graph"
            );
            Ok(mem)
        }
    }
}

pub(super) struct Network {
    mem: Memory,
    graph: *mut gg::ggml_cgraph,
    input: Tensor,
    output: Tensor,
    positions: Tensor,
    slots: Tensor,
    mask: Tensor,
    state: Vec<Tensor>,
    position: usize,
}

// SAFETY: the plan owns an independent backend and all its tensors. It is
// moved to the ingest thread before execution, never accessed concurrently.
unsafe impl Send for Network {}

/// Upload only initialized scalar arrays after checking the full byte extent.
unsafe fn upload<T: Copy>(tensor: Tensor, data: &[T]) {
    let len = std::mem::size_of_val(data);
    // SAFETY: caller supplies an allocated contiguous tensor in this plan.
    unsafe {
        assert_eq!(gg::ggml_nbytes(tensor), len);
        gg::ggml_backend_tensor_set(tensor, data.as_ptr().cast(), 0, len);
    }
}

impl Network {
    pub fn new(bytes: &[u8], cpu: bool) -> Result<Self> {
        let weights = Weights::parse(bytes)?;
        let mut mem = Memory::new(cpu)?;
        let mut build = Builder {
            ctx: mem.ops,
            storage: mem.weights,
            weights,
            floats: vec![],
            indices: vec![],
            state: vec![],
            updates: vec![],
            positions: null_mut(),
            slots: null_mut(),
            mask: null_mut(),
        };
        let input = build.tensor(F32, &[INPUT as i64, T, B]);
        build.positions = build.tensor(I32, &[T]);
        build.slots = build.tensor(I32, &[T]);
        build.mask = build.tensor(F16, &[RING as i64, T]);
        let output = build.network(input)?;
        // SAFETY: the fixed graph is entirely described by Rust constants, not
        // unchecked file dimensions. Keep both arenas alive through execution.
        unsafe {
            mem.buffer = gg::ggml_backend_alloc_ctx_tensors(mem.weights, mem.backend);
            ensure!(!mem.buffer.is_null(), "Cannot allocate isolation weights");
            gg::ggml_backend_buffer_clear(mem.buffer, 0);
            for (tensor, data) in build.floats {
                upload(tensor, &data);
            }
            for (tensor, data) in build.indices {
                upload(tensor, &data);
            }
            let graph = gg::ggml_new_graph_custom(mem.ops, 8192, false);
            gg::ggml_set_output(output);
            gg::ggml_build_forward_expand(graph, output);
            for update in build.updates {
                gg::ggml_build_forward_expand(graph, update);
            }
            ensure!(
                gg::ggml_gallocr_alloc_graph(mem.allocator, graph),
                "Cannot allocate isolation scratch space"
            );
            Ok(Self {
                mem,
                graph,
                input,
                output,
                positions: build.positions,
                slots: build.slots,
                mask: build.mask,
                state: build.state,
                position: 0,
            })
        }
    }

    pub fn reset(&mut self) {
        for &tensor in &self.state {
            // SAFETY: only cache tensors, not weights, are registered in state.
            unsafe {
                gg::ggml_backend_tensor_memset(tensor, 0, 0, gg::ggml_nbytes(tensor));
            }
        }
        self.position = 0;
    }

    pub fn run(&mut self, input: &[f32]) -> Result<Vec<f32>> {
        ensure!(
            input.len() == INPUT * BANDS * BLOCK,
            "Wrong isolation block size"
        );
        let mut positions = [0i32; BLOCK];
        let mut slots = [0i32; BLOCK];
        let mut mask = vec![0xfc00u16; BLOCK * RING]; // FP16 negative infinity
        for t in 0..BLOCK {
            let now = self.position + t;
            positions[t] = i32::try_from(now)?;
            slots[t] = (now % RING) as i32;
            for key in (now + 1).saturating_sub(WINDOW)..=now {
                mask[t * RING + key % RING] = 0;
            }
        }
        let mut out = vec![0f32; OUTPUT * BANDS * BLOCK];
        // SAFETY: synchronous evaluation, initialized inputs and exact output size.
        unsafe {
            upload(self.input, input);
            upload(self.positions, &positions);
            upload(self.slots, &slots);
            upload(self.mask, &mask);
            ensure!(
                gg::ggml_backend_graph_compute(self.mem.backend, self.graph)
                    == gg::ggml_status_GGML_STATUS_SUCCESS,
                "GGML isolation evaluation failed"
            );
            let size = std::mem::size_of_val(out.as_slice());
            ensure!(
                gg::ggml_nbytes(self.output) == size,
                "Wrong isolation output size"
            );
            gg::ggml_backend_tensor_get(self.output, out.as_mut_ptr().cast(), 0, size);
        }
        self.position += BLOCK;
        ensure!(
            out.iter().all(|x| x.is_finite()),
            "Nonfinite Inworld output"
        );
        Ok(out)
    }
}

/// The builder never outlives the two contexts held by `Network::new`.
struct Builder<'a> {
    ctx: Ctx,
    storage: Ctx,
    weights: Weights<'a>,
    floats: Vec<(Tensor, Vec<f32>)>,
    indices: Vec<(Tensor, Vec<i32>)>,
    state: Vec<Tensor>,
    updates: Vec<Tensor>,
    positions: Tensor,
    slots: Tensor,
    mask: Tensor,
}

impl Builder<'_> {
    fn tensor(&self, ty: gg::ggml_type, dims: &[i64]) -> Tensor {
        assert!((1..=4).contains(&dims.len()));
        // SAFETY: GGML copies these fixed dimensions into the persistent arena.
        unsafe { gg::ggml_new_tensor(self.storage, ty, dims.len() as i32, dims.as_ptr()) }
    }

    fn state(&mut self, ty: gg::ggml_type, dims: &[i64]) -> Tensor {
        let t = self.tensor(ty, dims);
        self.state.push(t);
        t
    }

    fn value(&mut self, dims: &[i64], data: Vec<f32>) -> Tensor {
        let t = self.tensor(F32, dims);
        self.floats.push((t, data));
        t
    }

    fn weight(&mut self, name: &str, dims: &[i64]) -> Result<Tensor> {
        let shape: Vec<usize> = dims.iter().rev().map(|&n| n as usize).collect();
        let data = self.weights.read(name, &shape)?;
        Ok(self.value(dims, data))
    }

    fn norm(&mut self, x: Tensor, name: &str) -> Result<Tensor> {
        let scale = self.weight(&format!("{name}.weight"), &[WIDTH])?;
        let bias = self.weight(&format!("{name}.bias"), &[WIDTH])?;
        let c = self.ctx;
        // SAFETY: x is a plan tensor with 512 contiguous features per token.
        unsafe {
            Ok(gg::ggml_add(
                c,
                gg::ggml_mul(c, gg::ggml_norm(c, x, 1e-5), scale),
                bias,
            ))
        }
    }

    fn linear(&mut self, x: Tensor, name: &str, output: i64, bias: bool) -> Result<Tensor> {
        let sep = if name.ends_with("in_proj") && name.contains("self_attn") {
            "_"
        } else {
            "."
        };
        // SAFETY: x belongs to this arena and the source dimensions are checked
        // against the pinned checkpoint before constructing the product.
        unsafe {
            let w = self.weight(&format!("{name}{sep}weight"), &[(*x).ne[0], output])?;
            // The same weights apply to each position, unlike the independent
            // band heads. Fold length and batch into one contiguous product
            // without copying activations or waiting for another audio block.
            let [width, length, batch, depth] = (*x).ne;
            let y = if depth == 1 && batch > 1 && gg::ggml_is_contiguous(x) {
                let flat = gg::ggml_reshape_2d(self.ctx, x, width, length * batch);
                let product = gg::ggml_mul_mat(self.ctx, w, flat);
                gg::ggml_reshape_3d(self.ctx, product, output, length, batch)
            } else {
                gg::ggml_mul_mat(self.ctx, w, x)
            };
            if !bias {
                return Ok(y);
            }
            let b = self.weight(&format!("{name}{sep}bias"), &[output])?;
            Ok(gg::ggml_add(self.ctx, y, b))
        }
    }

    fn network(&mut self, input: Tensor) -> Result<Tensor> {
        let mut x = self.encode(input)?;
        for layer in 0..7 {
            for time in [true, false] {
                x = if layer % 2 == 0 {
                    self.attention(x, layer, time)?
                } else {
                    self.mamba(x, layer, time)?
                };
                // SAFETY: alternate [width,time,band] and [width,band,time].
                unsafe {
                    x = gg::ggml_cont(self.ctx, gg::ggml_permute(self.ctx, x, 0, 2, 1, 3));
                }
            }
        }
        self.decode(x)
    }

    // Pack the independently trained heads into batched matrix products.
    // Columns outside each band's actual bin count stay zero.
    fn heads(
        &mut self,
        name: &str,
        rows: usize,
        cols: usize,
        bins_in: usize,
        bins_out: usize,
    ) -> Result<Tensor> {
        let mut data = vec![0.; BANDS * rows * cols];
        for (band, bins) in BINS.into_iter().enumerate() {
            let m = if bins_out == 0 { rows } else { bins * bins_out };
            let n = if bins_in == 0 { cols } else { bins * bins_in };
            let shape = if rows == 1 { vec![n] } else { vec![m, n] };
            let values = self
                .weights
                .read(&name.replace('#', &band.to_string()), &shape)?;
            for (i, row) in values.chunks_exact(n).enumerate() {
                let start = (band * rows + i) * cols;
                data[start..start + n].copy_from_slice(row);
            }
        }
        Ok(self.value(&[cols as i64, rows as i64, B], data))
    }

    fn encode(&mut self, input: Tensor) -> Result<Tensor> {
        // The Rust spectral frontend standardizes each unpadded band.
        let gain = self.heads("encoders.#.0.weight", 1, INPUT, 2, 0)?;
        let shift = self.heads("encoders.#.0.bias", 1, INPUT, 2, 0)?;
        let w = self.heads("encoders.#.1.weight", 512, INPUT, 2, 0)?;
        let b = self.heads("encoders.#.1.bias", 1, 512, 0, 0)?;
        let mut embedding = self.weights.read("band_embedding", &[BANDS, 512])?;
        let delay = self.weights.read("lookahead_embedding.weight", &[3, 512])?;
        for (i, x) in embedding.iter_mut().enumerate() {
            *x += delay[512 + i % 512];
        }
        let e = self.value(&[WIDTH, 1, B], embedding);
        let c = self.ctx;
        // SAFETY: band-major matrices share the input width; bias spans one token.
        unsafe {
            let x = gg::ggml_add(c, gg::ggml_mul(c, input, gain), shift);
            Ok(gg::ggml_add(
                c,
                gg::ggml_mul_mat(c, w, x),
                gg::ggml_add(c, b, e),
            ))
        }
    }

    fn decode(&mut self, x: Tensor) -> Result<Tensor> {
        let w = self
            .weights
            .read("denoise_decoder.condition.weight", &[1024, 2])?;
        let b = self
            .weights
            .read("denoise_decoder.condition.bias", &[1024])?;
        // Foreground mode has fixed controls [1, 0].
        let scale = self.value(&[WIDTH], (0..512).map(|i| 1. + w[2 * i] + b[i]).collect());
        let shift = self.value(&[WIDTH], (512..1024).map(|i| w[2 * i] + b[i]).collect());
        let gain = self.heads("denoise_decoder.heads.#.0.weight", 1, 512, 0, 0)?;
        let bias = self.heads("denoise_decoder.heads.#.0.bias", 1, 512, 0, 0)?;
        let hidden = self.heads("denoise_decoder.heads.#.1.weight", 512, 512, 0, 0)?;
        let hb = self.heads("denoise_decoder.heads.#.1.bias", 1, 512, 0, 0)?;
        let out = self.heads("denoise_decoder.heads.#.3.weight", OUTPUT, 512, 0, 4)?;
        let ob = self.heads("denoise_decoder.heads.#.3.bias", 1, OUTPUT, 4, 0)?;
        let c = self.ctx;
        // SAFETY: all six heads use the same checked band-major layout.
        unsafe {
            let y = gg::ggml_add(c, gg::ggml_mul(c, x, scale), shift);
            let y = gg::ggml_add(c, gg::ggml_mul(c, gg::ggml_norm(c, y, 1e-5), gain), bias);
            let y = gg::ggml_gelu_erf(c, gg::ggml_add(c, gg::ggml_mul_mat(c, hidden, y), hb));
            Ok(gg::ggml_add(c, gg::ggml_mul_mat(c, out, y), ob))
        }
    }

    fn attention(&mut self, x: Tensor, layer: usize, time: bool) -> Result<Tensor> {
        let (axis, length, batch, qkv, proj, up, down) = if time {
            ("time", T, B, "attn.qkv", "attn.proj", "ffn.0", "ffn.3")
        } else {
            (
                "band",
                B,
                T,
                "self_attn.in_proj",
                "self_attn.out_proj",
                "linear1",
                "linear2",
            )
        };
        let p = format!("blocks.{layer}.{axis}_transformer");
        let h = self.norm(x, &format!("{p}.norm1"))?;
        let packed = self.linear(h, &format!("{p}.{qkv}"), 3 * WIDTH, true)?;
        let c = self.ctx;
        // SAFETY: the three 512-wide slices are within each F32 row of the
        // projection. Each token has eight 64-wide heads. The ring mask omits
        // unwritten slots, future keys, and keys older than the 12 s window.
        unsafe {
            let split = |i: usize| {
                gg::ggml_cont(
                    c,
                    gg::ggml_view_4d(
                        c,
                        packed,
                        64,
                        8,
                        length,
                        batch,
                        64 * 4,
                        (*packed).nb[1],
                        (*packed).nb[2],
                        i * 512 * 4,
                    ),
                )
            };
            let mut q = split(0);
            let mut k = split(1);
            let v = split(2);
            if time {
                q = gg::ggml_rope(c, q, self.positions, 64, gg::GGML_ROPE_TYPE_NEOX as i32);
                k = gg::ggml_rope(c, k, self.positions, 64, gg::GGML_ROPE_TYPE_NEOX as i32);
            }
            let heads = |x| gg::ggml_cont(c, gg::ggml_permute(c, x, 0, 2, 1, 3));
            let mut keys = |x| {
                let rows = heads(x);
                if time {
                    let cache = self.state(F16, &[64, RING as i64, 8, B]);
                    gg::ggml_set_rows(c, cache, rows, self.slots)
                } else {
                    gg::ggml_cast(c, rows, F16)
                }
            };
            let k = keys(k);
            let values = keys(v);
            let mask = if time { self.mask } else { null_mut() };
            let mut out = gg::ggml_flash_attn_ext(c, heads(q), k, values, mask, 0.125, 0., 0.);
            if time {
                // Exclusive attention removes the component along this token's value.
                let dot = gg::ggml_sum_rows(c, gg::ggml_mul(c, out, v));
                let norm =
                    gg::ggml_clamp(c, gg::ggml_sum_rows(c, gg::ggml_sqr(c, v)), 1e-6, f32::MAX);
                out = gg::ggml_sub(c, out, gg::ggml_mul(c, v, gg::ggml_div(c, dot, norm)));
            }
            let out = gg::ggml_reshape_3d(c, out, WIDTH, length, batch);
            let out = self.linear(out, &format!("{p}.{proj}"), WIDTH, true)?;
            let residual = gg::ggml_add(c, x, out);
            let y = self.norm(residual, &format!("{p}.norm2"))?;
            let y = self.linear(y, &format!("{p}.{up}"), 4 * WIDTH, true)?;
            let y = self.linear(gg::ggml_gelu_erf(c, y), &format!("{p}.{down}"), WIDTH, true)?;
            Ok(gg::ggml_add(c, residual, y))
        }
    }

    fn mamba(&mut self, x: Tensor, layer: usize, time: bool) -> Result<Tensor> {
        let axis = if time { "time" } else { "freq" };
        let p = format!("blocks.{layer}.{axis}_mamba");
        let forward = self.scan(x, &format!("{p}.forward_blocks"), time)?;
        let c = self.ctx;
        // SAFETY: reverse every independent band sequence, never the time axis.
        // The indices contain exactly B entries per sequence, each in 0..B.
        unsafe {
            let mut joined = gg::ggml_add(c, forward, x);
            if !time {
                let rev = self.tensor(I32, &[B, T]);
                self.indices.push((
                    rev,
                    (0..BLOCK).flat_map(|_| (0..BANDS as i32).rev()).collect(),
                ));
                let backwards = self.scan(
                    gg::ggml_get_rows(c, x, rev),
                    &format!("{p}.backward_blocks"),
                    false,
                )?;
                let backwards = gg::ggml_get_rows(c, backwards, rev);
                joined = gg::ggml_concat(c, joined, gg::ggml_add(c, backwards, x), 0);
            }
            let projected = self.linear(joined, &format!("{p}.output_proj"), WIDTH, true)?;
            let normalized = self.norm(projected, &format!("{p}.norm"))?;
            Ok(gg::ggml_add(c, x, normalized))
        }
    }

    fn scan(&mut self, x: Tensor, p: &str, time: bool) -> Result<Tensor> {
        let (length, batch) = if time { (T, B) } else { (B, T) };
        let c = self.ctx;
        let conv = self
            .weights
            .read(&format!("{p}.conv1d.weight"), &[1024, 1, 4])?;
        let kernel = self.value(&[4, 1024], conv);
        let bias = self.weight(&format!("{p}.conv1d.bias"), &[1024])?;
        let rates = self.weights.read(&format!("{p}.A_log"), &[1024, 16])?;
        let a = self.value(&[16, 1024], rates.into_iter().map(|n| -n.exp()).collect());
        let skip = self.weight(&format!("{p}.D"), &[1024])?;
        let ids = self.tensor(I32, &[batch]);
        self.indices.push((ids, (0..batch as i32).collect()));
        // Frequency scans always begin at zero; only time writes back state.
        let history = self.state(F32, &[3, 1024, batch]);
        let state = self.state(F32, &[16, 1, 1024, batch]);
        let xz = self.linear(x, &format!("{p}.in_proj"), 2048, false)?;
        // SAFETY: each scan has 1024 independent scalar channels, 16 state
        // entries per channel, and a four-tap causal filter. GGML returns
        // contiguous [sequence output, final state] in a single flat tensor.
        unsafe {
            let slice = |x: Tensor, offset: usize, n| {
                gg::ggml_cont(
                    c,
                    gg::ggml_view_3d(c, x, n, length, batch, (*x).nb[1], (*x).nb[2], offset * 4),
                )
            };
            let u = slice(xz, 0, 1024);
            let z = slice(xz, 1024, 1024);
            let padded = gg::ggml_concat(c, history, gg::ggml_cont(c, gg::ggml_transpose(c, u)), 0);
            let u = gg::ggml_silu(
                c,
                gg::ggml_add(c, gg::ggml_ssm_conv(c, padded, kernel), bias),
            );
            let params = self.linear(u, &format!("{p}.x_proj"), 64, false)?;
            let dt = self.linear(slice(params, 0, 32), &format!("{p}.dt_proj"), 1024, true)?;
            let b = gg::ggml_reshape_4d(c, slice(params, 32, 16), 16, 1, length, batch);
            let read = gg::ggml_reshape_4d(c, slice(params, 48, 16), 16, 1, length, batch);
            let signal = gg::ggml_reshape_4d(c, u, 1, 1024, length, batch);
            // ggml_ssm_scan applies softplus to the step logits internally.
            let scan = gg::ggml_ssm_scan(c, state, signal, dt, a, b, read, ids);
            if time {
                let tail = gg::ggml_view_3d(
                    c,
                    padded,
                    3,
                    1024,
                    batch,
                    (*padded).nb[1],
                    (*padded).nb[2],
                    length as usize * 4,
                );
                let next =
                    gg::ggml_view_1d(c, scan, gg::ggml_nelements(state), gg::ggml_nbytes(signal));
                self.updates.push(gg::ggml_cpy(c, tail, history));
                self.updates.push(gg::ggml_cpy(c, next, state));
            }
            let y = gg::ggml_view_1d(c, scan, gg::ggml_nelements(u), 0);
            let y = gg::ggml_reshape_3d(c, y, 1024, length, batch);
            let y = gg::ggml_add(c, y, gg::ggml_mul(c, u, skip));
            let y = gg::ggml_mul(c, y, gg::ggml_silu(c, z));
            self.linear(y, &format!("{p}.out_proj"), WIDTH, false)
        }
    }
}
