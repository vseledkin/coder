import Coder.System.Levels
import Coder.Sigil.Full

/-! Node visits for the offline, below-threshold Full text scripts in coder.sgl.
Count activations, not edges, graph loading, provider work or elapsed time. -/
namespace Coder.SigilOverhead
open Agent

@[coder_level 0] inductive Site
  | openSession | turn | edit | budget | drain | gate | auto | measure | recheck
  | progress | context | fit | ask | prior | decode | accept | classify | finish
  | tail | final | queue | send
  deriving DecidableEq

@[coder_level 0] def text : Reply → Bool
  | .answer | .empty | .cutoff => true
  | .bash | .incomplete => false

-- gate.probe activates both the composite and its measure.fits child.
-- Return to the parent costs no extra visit. In particular the child's
-- SummarizePart (send) is distinct from the parent's SendAttempt (ask).
@[coder_level 0] def exchange (r : Reply) : List Site :=
  [.turn, .edit, .budget, .drain, .gate, .auto, .measure, .recheck, .progress,
   .context, .fit, .ask, .prior, .decode, .accept, .classify, .finish] ++
  match r with
  | .answer => [.final, .queue]
  | .cutoff => [.tail]
  | _ => []

def graph (limit : Nat) (rs : List Reply) : Turn :=
  rs.foldl (SigilCoder.advance limit false) {}

-- Ignore surplus replies after a terminal edge. Only TurnLimit needs
-- another BeginTurn, with no matching reply in the consumed prefix.
def visits (limit : Nat) (rs : List Reply) : List Site :=
  let t := graph limit rs
  [.openSession] ++ (rs.take t.calls).flatMap exchange ++
    (if t.status = .exhausted then [.turn] else [])

def row (limit : Nat) (rs : List Reply) : List Nat :=
  let v := visits limit rs
  [SigilReplay.status (graph limit rs).status, v.count .ask, v.length,
   v.count .progress, v.count .send]

private theorem calls_le_replies (limit : Nat) (rs : List Reply) (t : Turn) :
    (rs.foldl (Agent.step limit false) t).calls ≤ t.calls + rs.length := by
  induction rs generalizing t with
  | nil => simp
  | cons r rs ih =>
    have step : (Agent.step limit false t r).calls ≤ t.calls + 1 := by
      unfold Agent.step
      split <;> simp
    specialize ih (Agent.step limit false t r)
    simp only [List.foldl_cons, List.length_cons]
    omega

@[coder_level 0] private theorem prefix_counts (rs : List Reply) (h : rs.all text = true) :
    let v := rs.flatMap exchange
    v.length = 17 * rs.length + rs.count .cutoff + 2 * rs.count .answer ∧
    v.count .turn = rs.length ∧ v.count .ask = rs.length ∧
    v.count .progress = rs.length ∧ v.count .send = 0 := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    specialize ih h.2
    have hr := h.1
    cases r <;> simp [text] at hr <;> simp [exchange, -List.length_flatMap] <;> omega

@[coder_level 3] theorem visit_accounting (limit : Nat) (rs : List Reply) (h : rs.all text = true) :
    let t := Agent.run limit false rs
    let used := rs.take t.calls
    let extra := if t.status = .exhausted then 1 else 0
    let v := visits limit rs
    v.length = 1 + 17 * t.calls + used.count .cutoff + 2 * used.count .answer + extra ∧
    v.count .turn = t.calls + extra ∧ v.count .ask = t.calls ∧
    v.count .progress = t.calls ∧ v.count .send = 0 := by
  let t := Agent.run limit false rs
  have bound : t.calls ≤ rs.length := by
    simpa [t, Agent.run] using calls_le_replies limit rs {}
  have ht : (rs.take t.calls).all text = true := by
    rw [List.all_eq_true] at h ⊢
    exact fun r hr => h r (List.mem_of_mem_take hr)
  have counts := prefix_counts _ ht
  rw [List.length_take, Nat.min_eq_left bound] at counts
  unfold t at counts
  simp only [visits, graph, SigilCoder.history_agrees]
  split <;> simp [List.count_append, -List.length_flatMap] <;> omega

@[coder_level 3] theorem native_agreement (limit : Nat) (rs : List Reply) (h : rs.all text = true) :
    let t := Agent.run limit false rs
    row limit rs = [SigilReplay.status t.status, t.calls, (visits limit rs).length, t.calls, 0] := by
  obtain ⟨_, _, ask, progress, send⟩ := visit_accounting limit rs h
  simp only [row, ask, progress, send, graph, SigilCoder.history_agrees]

@[coder_level 3] theorem exhausted_not_request (limit : Nat) (rs : List Reply) (h : rs.all text = true)
    (stop : (Agent.run limit false rs).status = .exhausted) :
    let v := visits limit rs
    v.count .turn = v.count .ask + 1 ∧ v.count .progress = v.count .ask := by
  obtain ⟨_, turns, ask, progress, _⟩ := visit_accounting limit rs h
  simp [turns, stop, ask, progress]

theorem bounded_scripts : ∀ s ∈ SigilFull.scenarios,
    s.2.all text = true ∧ (graph s.1 s.2).status ≠ .running ∧ (visits s.1 s.2).length ≤ 106 := by
  decide

end Coder.SigilOverhead

def Coder.sigilOverhead := SigilFull.scenarios.map fun (n, rs) => SigilOverhead.row n rs
