import Coder.System.Selection

/-! One interrupted idle desktop feed. The old sender is gone and its queue
has drained; the desktop has not necessarily polled. A replacement with the
same authenticated alias writes just End before admission, base zero, no
visits. One incoming stream, successful spawn, no unrelated UI edits. -/
namespace Coder.System.DrawOrder

@[coder_level 1] inductive Stage
  | absent | ready | buffered | refused | listening | queued | ended
  deriving DecidableEq, Repr

@[coder_level 1] structure Cut where
  stage : Stage := .absent
  disconnected : Bool := false
  deriving DecidableEq, Repr

-- An earlier poll precedes admission only on a *previous* draw. Taking
-- the incoming stream is not itself a poll of the new update channel.
@[coder_level 1] inductive Event
  | ready | writeEnd | take | poll | receiveEnd
  deriving DecidableEq, Repr

@[coder_level 1] def candidate (i n : Nat) (s : Cut) :=
  ScopeHub.admit (if s.disconnected then .interrupted i else .occupied) n none

@[coder_level 2] def step (i n : Nat) (s : Cut) : Event → Option Cut
  | .ready => if s.stage = .absent then some {s with stage := .ready} else none
  | .writeEnd => if s.stage = .ready then some {s with stage := .buffered} else none
  | .take => if s.stage ≠ .buffered then none else
      if candidate i n s = some i then some ⟨.listening,false⟩ else some {s with stage := .refused}
  | .receiveEnd => if s.stage = .listening then some {s with stage := .queued} else none
  | .poll => some (match s.stage with
    | .absent | .ready | .buffered | .refused => {s with disconnected := true}
    | .listening | .ended => s
    | .queued => {s with stage := .ended})

@[coder_level 1] def newChannel (s : Cut) : Prop :=
  s.stage = .listening ∨ s.stage = .queued ∨ s.stage = .ended

@[coder_invariant, coder_level 2] def Sound (s : Cut) := newChannel s → s.disconnected = false

@[coder_level 2] def Permit (s : Cut) (e : Event) (t : Cut) : Prop :=
  (e = .take → s.stage = .buffered ∧ (newChannel t ↔ s.disconnected = true)) ∧
  (e = .receiveEnd → s.stage = .listening) ∧
  (t.stage = .ended → s.stage = .ended ∨ e = .poll ∧ s.stage = .queued) ∧
  (s.stage = .refused → t.stage = .refused)

@[coder_level 1] def mode (s : Cut) := if s.disconnected then ScopeStream.Mode.offline
  else if s.stage = .listening ∨ s.stage = .queued ∨ s.stage = .ended then .snapshot else .current

@[coder_level 1] def command (g : ScopeAttach.Guard) (s : Cut) : Event → Option Observe.Command
  | .take => if s.disconnected then some (.reconnect g) else none
  | .poll => if s.disconnected || s.stage = .listening || s.stage = .queued || s.stage = .ended
             then none else some .disconnect
  | _ => none

@[coder_level 2] theorem policy {i n s e t} (ok : Sound s) (h : step i n s e = some t) :
    Sound t ∧ Permit s e t := by
  rcases s with ⟨a,b⟩
  cases e <;> cases a <;> cases b <;>
    simp [step,candidate,ScopeHub.admit,Sound,newChannel] at ok h <;>
    subst t <;> simp [Permit,Sound,newChannel]

@[coder_level 2] theorem change {i n s e t} (g : ScopeAttach.Guard)
    (ok : Sound s) (h : step i n s e = some t) :
    match command g s e with
    | none => mode t = mode s
    | some .disconnect => mode t = .offline
    | some (.reconnect g') => g' = g ∧ mode s = .offline ∧ mode t = .snapshot
    | _ => False := by
  rcases s with ⟨a,b⟩
  cases e <;> cases a <;> cases b <;>
    simp [step,candidate,ScopeHub.admit,Sound,newChannel] at ok h <;>
    subst t <;> simp [command,mode]

-- Equal arrival and write order. Only the relative poll differs.
@[coder_level 2] def run (i n : Nat) (es : List Event) := es.foldlM (step i n) ({} : Cut)

@[coder_level 2] theorem race (i n : Nat) :
    run i n [.ready,.writeEnd,.take,.poll] = some ⟨.refused,true⟩ ∧
    run i n [.ready,.writeEnd,.take,.poll,.receiveEnd] = none ∧
    run i n [.poll,.ready,.writeEnd,.take,.poll] = some ⟨.listening,false⟩ ∧
    run i n [.poll,.ready,.writeEnd,.take,.receiveEnd,.poll] = some ⟨.ended,false⟩ := by
  simp [run,List.foldlM,step,candidate,ScopeHub.admit]

end Coder.System.DrawOrder
