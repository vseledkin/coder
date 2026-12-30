import Coder.System.SocketSlots
import Coder.System.SocketBatch

/-! Join the wire prefix and the posting boundary. On abort, only retained
reports are due (including a normalized unknown refusal). On a successful
release each decoded response is a real turn, including those with no usage.
A validation fault stops the wire, not payment of the already owned prefix. -/
namespace Coder.System.SocketJoin
open SocketSlots
open Session (Receipt)

@[coder_level 3] theorem producer (xs : List Frame) :
    let out := run {} xs
    Valid out.1 ∧ out.1.rows = out.2 ∧ (names out.2).Nodup ∧
    out.2.length = (Steering.run out.1.notes).prior.length + out.1.held.toNat := by
  obtain ⟨v,h,_⟩ := history initial xs
  change (run {} xs).1.rows = (run {} xs).2 at h
  exact ⟨v,h,h ▸ v.1,by rw [← h]; exact v.2⟩

@[coder_level 2] theorem stop_at (xs : List Frame) (bad : Frame) (rest : List Frame)
    (reject : step (run {} xs).1 bad = none) :
    run {} (xs ++ bad :: rest) = run {} xs := by
  suffices ∀ s : State, step (run s xs).1 bad = none →
      run s (xs ++ bad :: rest) = run s xs by exact this {} reject
  clear reject
  induction xs with
  | nil => intro s no; simp only [run] at no; simp [run,no]
  | cons x xs ih =>
    intro s no
    cases eq : step s x with
    | none => simp [run,eq]
    | some t => simp [run,eq] at no ⊢; rw [ih t no]; simp

-- Send the producer's output word to the consumer. Decide whether a bare
-- interruption leaves room for HTTP using the retained state, not the word.
@[coder_level 3] def interrupt (xs : List Frame) (later : List SocketBatch.Input) :=
  let rs := bills (run {} xs).2
  SocketBatch.stream rs ++ .abort :: later

@[coder_level 3] theorem rollback (s : SocketBatch.Frame) (xs : List Frame)
    (later : List SocketBatch.Input) :
    let out := run {} xs
    let c := Steering.run out.1.notes
    let rs := bills out.1.rows
    let inputs := interrupt xs later
    let t := SocketBatch.settle s SocketBatch.start inputs
    (names out.1.rows).Nodup ∧ Steering.returned c false = List.range c.sent ∧
    Steering.consumed c false = [] ∧ SocketBatch.drains SocketBatch.start inputs = [.abort rs] ∧
    SocketBatch.Posted s t rs ∧ t.bill.calls = s.bill.calls + rs.length ∧
    UnitHistory.total t.joint = UnitHistory.total s.joint + PartFuel.units rs ∧
    SocketBatch.settle s SocketBatch.start (inputs ++ [.abort]) = t := by
  obtain ⟨v,h,_⟩ := producer xs
  intro out c rs inputs t
  refine ⟨v.1,Steering.rollback c,rfl,?_⟩
  have align : rs = bills (run {} xs).2 := congrArg bills h
  dsimp only [t]; rw [align]
  obtain ⟨_,drain,_,_,paid,_,sealed⟩ := SocketBatch.abort s (bills (run {} xs).2) later
  exact ⟨drain,paid,paid.counts.1,paid.balance.1,sealed⟩

@[coder_level 3] theorem denied (s : SocketBatch.Frame) (xs : List Frame)
    (later : List SocketBatch.Input) (r : Receipt)
    (owed : r ∈ bills (run {} xs).2) (unknown : r.charge = none) (cap : Nat) :
    let t := SocketBatch.settle s SocketBatch.start (interrupt xs later)
    AccountedGoal.allowed t.joint.meter (some cap) = false := by
  have paid := (rollback s xs later).2.2.2.2.1
  rw [(producer xs).2.1] at paid
  exact (paid.unknown owed unknown cap).2.2.1

@[coder_level 1] def decoded (row : Row) : Receipt :=
  row.report.getD ⟨none,none,none,.progress,none,false⟩

-- The release guard requires a held terminal. Any previous batch was
-- nonempty. The last receipt owns the only eligible goal update.
@[coder_level 3] theorem release (s : SocketBatch.Frame) (xs : List Frame)
    (later : List SocketBatch.Input) (ready : (run {} xs).1.held = true) :
    let out := run {} xs
    let c := Steering.run out.1.notes
    let rs := out.1.rows.map decoded
    let commands := SocketBatch.stream (out.2.map decoded) ++ .handoff :: later
    let t := SocketBatch.settle s SocketBatch.start commands
    Steering.valid c ∧ (Steering.consumed c true).Nodup ∧
    SocketBatch.Posted s t rs ∧ t.bill.calls = s.bill.calls + (c.prior.length + 1) ∧
    SocketBatch.settle s SocketBatch.start (commands ++ [.abort]) = t := by
  obtain ⟨_,eq,_,n⟩ := producer xs
  rw [ready] at n
  intro out c rs commands t
  refine ⟨Steering.history_valid _,Steering.once _ _,?_⟩
  have len : rs.length = c.prior.length + 1 := by
    rw [show rs = _ from congrArg (List.map decoded) eq, List.length_map]; exact n
  have ne : rs ≠ [] := by intro h; simp [h] at len
  let pre := rs.dropLast
  let last := rs.getLast ne
  have split : rs = pre ++ [last] := (List.dropLast_concat_getLast ne).symm
  have align : out.2.map decoded = pre ++ [last] := (congrArg (List.map decoded) eq).symm.trans split
  have body : commands = SocketBatch.stream (pre ++ [last]) ++ .handoff :: later := by
    unfold commands; rw [align]
  obtain ⟨_,_,_,paid,frozen⟩ := SocketBatch.handoff s pre last later
  rw [split] at len ⊢
  dsimp only [t]; rw [body]
  exact ⟨paid,by rw [paid.counts.1,len],frozen⟩
end Coder.System.SocketJoin
