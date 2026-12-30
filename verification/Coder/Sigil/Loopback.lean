import Coder.System.Levels
import Coder.Sigil.Full

/-! Text-only loopback. One provider response is admitted at a time. Its
usage remains owed until settlement, even on an early graph exit. The
numbers below count observations, not dollars or inferred prices. -/
namespace Coder.SigilLoopback

@[coder_level 1] structure Ledger where
  received : Nat := 0
  settled : Nat := 0
  pending : Bool := false
  deriving DecidableEq

@[coder_invariant, coder_level 1] def valid (l : Ledger) := l.settled + l.pending.toNat = l.received

@[coder_level 1] def receive (l : Ledger) : Option Ledger :=
  if l.pending then none else some {l with received := l.received + 1, pending := true}

@[coder_level 1] def settle (l : Ledger) : Ledger :=
  if l.pending then {l with settled := l.settled + 1, pending := false} else l

@[coder_level 1] theorem admit (l n : Ledger) (h : valid l) (ok : receive l = some n) :
    valid n ∧ receive n = none := by
  cases l with | mk r s p => cases p <;> simp [receive] at ok <;> subst n <;> simp_all [valid, receive]

@[coder_level 1] theorem close_once (l : Ledger) (h : valid l) :
    (settle l).settled = l.received ∧ settle (settle l) = settle l := by
  cases l with | mk r s p => cases p <;> simp_all [settle, valid]

-- Native Full and the interpreter must expose the same transcript length
-- at every request. Empty replies add nothing; a cutoff appends its partial
-- answer and a developer continuation note. A fresh user input costs one item.
@[coder_level 0] def added : Agent.Reply → Nat
  | .empty => 0
  | .cutoff => 2
  | .answer => 1
  | _ => 0 -- tools are rejected by this host

@[coder_level 0] def history (n : Nat) : List Agent.Reply → List Nat
  | [] => [n]
  | r :: rs => n :: history (n + added r) rs

@[coder_level 0] theorem history_count (n : Nat) (rs : List Agent.Reply) :
    (history n rs).length = rs.length + 1 := by
  induction rs generalizing n with
  | nil => rfl
  | cons r rs ih => simp [history, ih]

-- Exit, observed HTTP requests, accounted calls, input lengths and final
-- transcript length. A second process resumes case 0 with one more prompt.
@[coder_level 2] def row (limit : Nat) (rs : List Agent.Reply) :=
  let t := Agent.run limit false rs
  [SigilReplay.status t.status, t.calls, t.calls] ++ history 1 (rs.take t.calls)

-- A failed visit need not return a ProviderReply. A terminal usage report
-- is still a receipt. A genuinely unreported interruption is not.
@[coder_level 2] def stopped (code : Nat) (reported : Bool) :=
  let ledger := if reported then (receive {}).getD {} else {}
  [code, 1, (settle ledger).settled, 1, 1]

-- A failed visit cannot justify either writing off a known charge or
-- fabricating a debit. Settlement composes with any idle valid prefix.
@[coder_level 1] theorem failure (l : Ledger) (ok : valid l) (idle : l.pending = false)
    (reported : Bool) :
    let hold := if reported then (receive l).getD l else l
    let done := settle hold
    valid done ∧ done.received = l.received + reported.toNat ∧
    done.settled = l.settled + reported.toNat ∧ done.pending = false ∧ settle done = done := by
  simp [valid,idle] at ok
  cases reported <;> simp [receive,settle,valid,idle,ok]

end Coder.SigilLoopback

@[coder_level 2] def Coder.sigilLoopback := (SigilFull.scenarios.map fun (limit,rs) => SigilLoopback.row limit rs) ++
  [[0,1,2,3,4], SigilLoopback.stopped 3 true, SigilLoopback.stopped 4 true,
    SigilLoopback.stopped 4 true, SigilLoopback.stopped 5 false,
    SigilLoopback.stopped 5 true, SigilLoopback.stopped 4 true]
