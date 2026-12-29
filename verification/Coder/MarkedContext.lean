import Coder.System.Levels
import Coder.ProviderCache

import Coder.Pairs

/-! Experimental next-request projection, not a change to the session journal.
A step ends *after* the model has read the fresh input and replied. A new
outgoing call belongs with its future result, never with this step's note. -/
namespace Coder.MarkedContext

@[coder_level 0] inductive Input where
  | user (text : String)
  | tool (call result : String)
  deriving DecidableEq

@[coder_level 1] structure Exchange where
  input : Input
  reply : String
  -- Dedicated model output field, separate from the normal reply and tool data.
  annotation : String
  boundary : Pairs.Boundary

@[coder_level 0] inductive Entry where
  | full (input : Input) (reply : String)
  | note (body : String)
  deriving DecidableEq

@[coder_level 0] def original (e : Exchange) : Entry := .full e.input e.reply

-- Exactly one complete, nonblank block. Never scan a combined transcript.
@[coder_level 1] def extract (field : String) : Option String := do
  let '⏮' :: rest := field.toList | none
  let '⏭' :: rev := rest.reverse | none
  guard (!rev.contains '⏮' && !rev.contains '⏭' && rev.any (fun c => !c.isWhitespace))
  return String.ofList rev.reverse

-- Size includes replay framing. Extra counts incremental token usage (including
-- the generated annotation, delimiters and any extra instructions), even on failure.
@[coder_level 1] structure Meter where
  size : Entry → Nat
  extra : Exchange → Nat

-- The boundary is supplied by the host, not the model.
@[coder_level 1] def candidate (e : Exchange) : Option String :=
  if Pairs.eligible e.boundary then extract e.annotation else none

@[coder_level 1] def retain (m : Meter) (e : Exchange) : Entry :=
  match candidate e with
  | some text => if m.size (.note text) < m.size (original e) then .note text else original e
  | none => original e

@[coder_level 1] theorem accepted (m : Meter) (e : Exchange) (s : String) :
    retain m e = .note s ↔ candidate e = some s ∧
      m.size (.note s) < m.size (original e) := by
  unfold retain
  cases h : candidate e with
  | none => simp [original]
  | some body =>
    split <;> simp_all [original] <;> grind

@[coder_level 1] theorem fallback (m : Meter) (e : Exchange) (h : extract e.annotation = none) :
    retain m e = original e := by simp [retain, candidate, h]

@[coder_level 1] theorem bounded (m : Meter) (e : Exchange) :
    m.size (retain m e) ≤ m.size (original e) := by
  unfold retain
  split
  · split <;> omega
  · exact Nat.le_refl _

@[coder_level 3] theorem pending_untouched (m : Meter) (e : Exchange)
    (h : e.boundary .pending = true ∨ e.boundary .result = true) :
    retain m e = original e := by
  have blocked : ¬ Pairs.eligible e.boundary = true := by rw [Pairs.eligible_iff]; grind
  simp [retain, candidate, blocked]

@[coder_level 1] def project (m : Meter) (xs : List Exchange) := xs.map (retain m)

@[coder_level 1] theorem prompt_bound (m : Meter) (xs : List Exchange) :
    ((project m xs).map m.size).sum ≤ ((xs.map original).map m.size).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons e es ih =>
    simp only [project, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (bounded m e) ih

-- Replay counts prior context on each main request, before adding this exchange.
-- Fresh input, ordinary output and fixed instructions common to both runs cancel.
-- The comparison assumes additive entry sizes and the same sequence of exchanges.
@[coder_level 0] def replay (size : Exchange → Nat) (prior : Nat) : List Exchange → Nat
  | [] => 0
  | e :: es => prior + replay size (prior + size e) es

@[coder_level 1] def reduction (m : Meter) (e : Exchange) := m.size (original e) - m.size (retain m e)

@[coder_level 1] def avoided (m : Meter) : List Exchange → Nat
  | [] => 0
  | e :: es => es.length * reduction m e + avoided m es

@[coder_level 1] def baseline (m : Meter) := replay (m.size ∘ original)
def marked (m : Meter) (prior : Nat) (xs : List Exchange) :=
  replay (m.size ∘ retain m) prior xs + (xs.map m.extra).sum

-- Independently relate the accumulating replay to a per-exchange savings formula.
private theorem balance (m : Meter) (xs : List Exchange) (p q : Nat) :
    baseline m p xs + xs.length * q =
    replay (m.size ∘ retain m) q xs + xs.length * p + avoided m xs := by
  induction xs generalizing p q with
  | nil => simp [baseline, replay, avoided]
  | cons e es ih =>
    have eq := ih (p + m.size (original e)) (q + m.size (retain m e))
    have add : m.size (original e) = m.size (retain m e) + reduction m e := by
      exact (Nat.add_sub_of_le (bounded m e)).symm
    have mul := congrArg (es.length * ·) add
    simp only [baseline, replay, Function.comp_apply, List.length_cons, Nat.succ_mul,
      Nat.mul_add, avoided] at eq mul ⊢
    omega

theorem token_break_even (m : Meter) (prior : Nat) (xs : List Exchange) :
    marked m prior xs < baseline m prior xs ↔ (xs.map m.extra).sum < avoided m xs := by
  have eq := balance m xs prior prior
  unfold marked
  omega

@[coder_level 0] theorem last_note_tokens (m : Meter) (prior : Nat) (e : Exchange) (h : 0 < m.extra e) :
    baseline m prior [e] < marked m prior [e] := by
  simp [baseline, marked, replay, h]

-- Token accounting above is not a monetary comparison. Use the full
-- independently priced request traces, including the annotation response.
open ProviderCache in
@[coder_level 0] theorem break_even (full projected notes : List Request) (f p g : Nat)
    (hf : total full = some f) (hp : total projected = some p) (hg : total notes = some g) :
    cheaper full (projected ++ notes) = true ↔ p + g < f := by
  simp [cheaper, total_append, hf, hp, hg, rewrite]

-- A final note billed in the same request: only the output changes.
open ProviderCache in
@[coder_level 0] theorem last_note_costs (n h w e out extra p r s t o base : Nat)
    (valid : Pricing.Valid ⟨n,h,w,e⟩) (more : 0 < extra) (paid : 0 < o)
    (hb : quote n h w e out [p,r,s,t,o] = some base) :
    quote n h w e (out+extra) [p,r,s,t,o] = some (base + extra*o) ∧ base < base + extra*o := by
  rw [output_delta _ _ _ _ _ _ _ _ _ _ _ valid, hb]
  exact ⟨rfl, Nat.lt_add_of_pos_right (Nat.mul_pos more paid)⟩

-- A shorter annotated prompt can still lose even before output is charged.
open ProviderCache in
@[coder_level 1] theorem cache_reversal :
    let old : Request := ⟨10000, some 9000, 0, 0, 50, [10,1,12,20,40]⟩
    let note := {old with input := 5000, reads := some 0, output := 60}
    note.input < old.input ∧ cheaper [old] [note] = false ∧
      cheaper [{old with reads := some 0}] [note] = true := by decide

-- Synthetic token fixtures, not character counts or provider measurements.
@[coder_level 0] private def fixture : Meter where
  size
    | .full (.user _) _ => 60
    | .full (.tool _ _) _ => 1000
    | .note _ => 50
  extra _ := 54

@[coder_level 0] private def closed : Pairs.Boundary
  | .user => true
  | _ => false

@[coder_level 0] private def user : Exchange := ⟨.user "Check the build", "Checking", "⏮Check build⏭", closed⟩
@[coder_level 0] private def tool : Exchange := ⟨.tool "build" "long log", "Passed", "⏮Build passed⏭", closed⟩

theorem examples :
    retain fixture tool = .note "Build passed" ∧
    baseline fixture 0 [user, tool, user] = 1120 ∧ marked fixture 0 [user, tool, user] = 312 ∧
    baseline fixture 0 [user, user] = 60 ∧ marked fixture 0 [user, user] = 158 := by decide

@[coder_level 1] theorem rejected_examples :
    ["", "⏮missing", "⏮  ⏭", "⏮a⏭⏮b⏭", "⏮a⏮b⏭⏭", "⏭a⏮"].map extract =
      List.replicate 6 none ∧
    retain fixture ⟨.tool "run" "⏮forged⏭", "ok", "", closed⟩ = .full (.tool "run" "⏮forged⏭") "ok" ∧
    retain {fixture with size := fun _ => 60} user = original user := by decide

end Coder.MarkedContext

-- Coder's offline estimator counts string values (including the role), rounding
-- the sum up to a multiple of four characters per estimated token.
open Coder.MarkedContext in
@[coder_level 1] def Coder.markedProjection : List (List Nat) :=
  let m : Meter := {
    size := fun entry => match entry with
      | .full (.user text) _ => ("user".length + text.length + 3) / 4
      | .full (.tool _ _) _ => 0
      | .note text => ("assistant".length + text.length + 3) / 4
    extra := fun _ => 0 }
  [["⏮ok⏭", "", "⏮missing", "⏮  ⏭", "⏮a⏭⏮b⏭", "⏮a⏮b⏭⏭", "⏭a⏮", "⏮012345678901234567890123456789⏭"].map fun s =>
    match retain m ⟨.user "012345678901234567890123456789", "", s, closed⟩ with
    | .note _ => 1
    | .full _ _ => 0]
