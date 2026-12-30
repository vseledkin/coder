import Coder.System.Levels
import Init

/-! A summary attempt cannot reach transport before its intent is durable.
A later metadata save must not resurrect a rejected write. A different,
already uncertain submission is retained across either outcome. -/
namespace Coder.SigilIntent

structure Ledger where
  pending : Option Nat := none
  uncertain : List Nat := []
  sent : List Nat := []
  deriving DecidableEq

def attempt (s : Ledger) (id : Nat) (saved : Bool) : Ledger :=
  if saved then {s with pending := some id, sent := s.sent ++ [id]} else s

def reopen (s : Ledger) : Ledger :=
  match s.pending with
  | none => s
  | some id => {s with pending := none, uncertain := s.uncertain ++ [id]}

@[coder_level 2] theorem unsaved (s : Ledger) (id : Nat) (clean : s.pending = none) :
    attempt s id false = s ∧ reopen (attempt s id false) = s := by
  simp [attempt, reopen, clean]

@[coder_level 2] theorem sent_once (s : Ledger) (id : Nat) :
    let t := attempt s id true
    t.sent = s.sent ++ [id] ∧ (reopen t).uncertain = s.uncertain ++ [id] ∧
      reopen (reopen t) = reopen t := by simp [attempt, reopen]

-- Earlier posted IDs, attempted new sends, pending before later save,
-- posted charges after reopen, retained old ID and invented new ID.
@[coder_level 2] def row (prior : Bool) : List Nat :=
  let start : Ledger := { uncertain := if prior then [1] else [] }
  let t := attempt start 2 false
  let r := reopen t
  [start.uncertain.length, t.sent.length, t.pending.isSome.toNat, r.uncertain.length,
    (r.uncertain.contains 1).toNat, (r.uncertain.contains 2).toNat]
end Coder.SigilIntent

@[coder_level 2] def Coder.sigilIntent := [SigilIntent.row false, SigilIntent.row true]


/-! Completing the transcript and publishing a terminal result are distinct
operations. Reopening a committed turn is not another publish. -/
namespace Coder.SigilPublication

@[coder_level 0] inductive Event | charge | append | publish | reopen deriving DecidableEq

@[coder_level 0] def row (events : List Event) :=
  [events.count .charge, events.count .append, events.count .publish]

@[coder_level 0] theorem reopen_keeps_commit (events : List Event) :
    row (events ++ [.reopen]) = row events := by simp [row]

@[coder_level 0] def interrupted : List Event := [.charge,.append]

@[coder_level 0] theorem missing_result : row interrupted = [1,1,0] ∧
    row (interrupted ++ [.publish]) = [1,1,1] := by decide
end Coder.SigilPublication

open Coder.SigilPublication in
@[coder_level 0] def Coder.sigilPublication := [0,1,2].map fun n => row (interrupted ++ List.replicate n .reopen)
