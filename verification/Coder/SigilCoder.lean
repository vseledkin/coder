import Coder.System.Levels
import Coder.Sigil
import Coder.Design

/-! A one-reply projection of coder.sgl, not a parser. Same boundary as
Coder.Agent: a single prompt, at most one tool per reply, fixed permission,
no queued tasks, steering, recall or compaction. Compare the observable turn
at each reply boundary, not the number of internal graph transitions. -/
namespace Coder.SigilCoder
open Agent

@[coder_level 0] inductive Target | turn | queue | failEmpty

@[coder_level 0] def threshold : Nat := 3

@[coder_level 1] def emptyEdges : Sigil.Edges Nat Target :=
  ⟨[fun count => if count < threshold then some .turn else none], some .failEmpty⟩

-- The implementation gate checks these two source lines, including the bound.
@[coder_level 0] def source : String :=
  "    finish.empty      -> turn when finish.consecutive_empty < " ++ toString threshold ++
  "\n    finish.empty      -> fail EmptyReply otherwise\n"

@[coder_level 1] theorem empty_route (count : Nat) : Sigil.route emptyEdges count =
    some (if count < 3 then Target.turn else Target.failEmpty) := by
  by_cases h : count < 3 <;> simp [Sigil.route, Sigil.Edges.enabled, emptyEdges, threshold, h]

@[coder_level 1] def finish (r : Reply) (blanks : Nat) : Option Target :=
  match r with
  | .answer => some .queue
  | .empty => Sigil.route emptyEdges blanks
  | .cutoff | .bash | .incomplete => some .turn

@[coder_level 1] def arrive (calls limit : Nat) : Option Target → Status
  | some .queue => .done
  | some .turn => if calls < limit then .running else .exhausted
  | some .failEmpty | none => .error

-- Use the journal's launch semantics for effects, not the agent's run counter.
def advance (limit : Nat) (allow : Bool) (t : Turn) (r : Reply) : Turn :=
  if t.status ≠ .running ∨ t.calls ≥ limit then t else
    let blanks := match r with | .empty => t.blanks + 1 | _ => 0
    let tools := match r with | .bash | .incomplete => t.tools + 1 | _ => t.tools
    ⟨arrive (t.calls + 1) limit (finish r blanks), t.calls + 1, tools,
      t.runs + (Design.slot allow r).executions, blanks⟩

theorem step_agrees (limit : Nat) (allow : Bool) (t : Turn) (r : Reply) :
    advance limit allow t r = Agent.step limit allow t r := by
  unfold advance Agent.step
  split
  · rfl
  · cases r <;> cases allow <;>
      simp [finish, empty_route, arrive, Design.slot, Journal.step, nextStatus] <;>
      grind

theorem history_agrees (limit : Nat) (allow : Bool) (rs : List Reply) :
    rs.foldl (advance limit allow) {} = Agent.run limit allow rs := by
  have eq : advance limit allow = Agent.step limit allow := funext fun t =>
    funext fun r => step_agrees limit allow t r
  rw [eq, Agent.run]

theorem valid_history (limit : Nat) (allow : Bool) (rs : List Reply) :
    Agent.Valid limit allow (rs.foldl (advance limit allow) {}) := by
  rw [history_agrees]
  exact Agent.valid_history limit allow rs

theorem transport_agrees (limit : Nat) (allow live : Bool) (rs : List (Bool × Reply)) :
    ((rs.map fun (reject, r) => Design.Exchange.mk reject (some r)).foldl
      (Design.step limit allow) (Design.start live)).turn =
    (rs.map Prod.snd).foldl (advance limit allow) {} := by
  rw [Design.projection, history_agrees]
  rfl

end Coder.SigilCoder
