/- One request line on a blocking persistent MCP socket. Each chunk is
   preceded by a bounded wait, including the first. The chunks finish at
   the first newline. EOF and malformed JSON are separate protocol errors. -/
namespace Coder.Framing

abbrev Chunk := Nat × List Char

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

end Coder.Framing
