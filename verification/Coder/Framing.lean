import Coder.System.Levels
/- One request line on a blocking persistent MCP socket. Each chunk is
   preceded by a bounded wait, including the first. The chunks finish at
   the first newline. EOF and malformed JSON are separate protocol errors. -/
namespace Coder.Framing

@[coder_level 0] abbrev Chunk := Nat × List Char

def read (limit : Nat) : List Chunk → Option (List Char)
  | [] => some []
  | (gap, bytes) :: rest =>
    if gap < limit then (read limit rest).map (bytes ++ ·) else none

theorem assemble (limit : Nat) (chunks : List Chunk)
    (timely : ∀ c ∈ chunks, c.1 < limit) :
    read limit chunks = some (chunks.flatMap Prod.snd) := by
  induction chunks with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨gap, bytes⟩ := c
    simp only [List.forall_mem_cons] at timely
    simp [read, timely.1, ih timely.2]

theorem split (limit delay cut : Nat) (line : List Char) (timely : delay < limit) :
    read limit [(0, line.take cut), (delay, line.drop cut)] = some line := by
  rw [assemble]
  · simp
  · simp; omega

theorem expiry (limit : Nat) (chunks : List Chunk) :
    read limit chunks = none ↔ ∃ c ∈ chunks, limit ≤ c.1 := by
  induction chunks with
  | nil => simp [read]
  | cons c cs ih =>
    obtain ⟨gap, bytes⟩ := c
    by_cases h : gap < limit
    · simp [read, h, ih, Nat.not_le.mpr h]
    · simp [read, h, Nat.le_of_not_lt h]

/- One connection carries one request. With newline framing the worker can
   already have replied and closed when the final write returns. The input
   buffer remains readable, but a separate write shutdown can fail. -/
@[coder_level 0] inductive Op | send | shutdown | receive
@[coder_level 0] def protocol := [Op.send, .receive]

inductive Phase (α : Type) | ready | sent | received (v : α) | failed

def step (reply : Option α) (closed : Bool) : Phase α → Op → Phase α
  | .ready, .send => .sent
  | .sent, .shutdown => if closed then .failed else .sent
  | .sent, .receive => reply.elim .failed .received
  | _, _ => .failed

def run (ops : List Op) (reply : Option α) (closed : Bool) :=
  ops.foldl (step reply closed) .ready

theorem queued (v : α) (closed : Bool) :
    run protocol (some v) closed = .received v := by rfl

theorem invalid_reply (closed : Bool) :
    run protocol (none : Option α) closed = .failed := by rfl

theorem race (v : α) :
    run [.send, .shutdown, .receive] (some v) true = .failed ∧
    run protocol (some v) true = .received v := by exact ⟨rfl,rfl⟩

@[coder_level 0] theorem once : protocol.countP (fun | .send => true | _ => false) = 1 := by rfl

@[coder_level 0] inductive Reply | ok | serverError

def observed :=
  let cases : List (Option Reply) := [some .ok, some .serverError, none, none]
  cases.zipIdx.map fun (reply, n) =>
    match run protocol reply true with
    | .received .ok => [n,1,0]
    | .received .serverError => [n,0,1]
    | _ => [n,0,0]

@[coder_level 0] def Op.rust : Op → String
  | .send => "    writeln!(stream, \"{request}\")?;\n"
  | .shutdown => "    stream.shutdown(std::net::Shutdown::Write)?;\n"
  | .receive => "    read_line(&mut BufReader::new(stream))\n"

@[coder_level 0] def source :=
  "//! Send one newline-delimited request and read the reply, even if the peer closed.\n\n" ++
  "// Rust guideline compliant 2026-08-12\n\n" ++
  "use super::read_line;\nuse anyhow::Result;\nuse serde_json::Value;\n" ++
  "use std::{\n    io::{BufReader, Read, Write},\n    os::unix::net::UnixStream,\n" ++
  "    time::Duration,\n};\n\n" ++
  "pub(super) fn exchange(stream: UnixStream, request: &Value, timeout: Duration) -> Result<Value> {\n" ++
  "    // Allow the worker's deadline to deliver a diagnostic before ours fires.\n" ++
  "    stream.set_read_timeout(Some(timeout + Duration::from_millis(500)))?;\n" ++
  "    stream.set_write_timeout(Some(timeout))?;\n    transfer(stream, request)\n}\n\n" ++
  "pub(super) fn transfer(mut stream: impl Read + Write, request: &Value) -> Result<Value> {\n" ++
  "    // A write shutdown can fail on macOS after a fast reply is already queued.\n" ++
  String.join (protocol.map Op.rust) ++ "}\n"

end Coder.Framing
