import Coder.System.Admission
import Coder.System.Common

/-! Tie both observation tracks to the same execution. Admission samples
carry the last delivery-clock tick (zero before Open/Begin). Reconstruct
that clock from the model route. Raw order is never sorted by event kind. -/
namespace Coder.System.Chronology
open Common VisitReplay

-- Number of additional observations immediately following this callback.
-- Native checks twice at Begin. The graph enters budget and recheck.
@[coder_level 1] def width (graph : Bool) (r : List Nat) (next : Nat) :=
  match phase r with
  | 1 => (graph && [4,9].contains (r[4]?.getD 0)).toNat
  | 5 => if graph then 0 else 2
  | 7 | 18 | 9 => 1
  | 14 => (next == 16).toNat
  | _ => 0

-- A pair of views of the same cut: raw rows and controller-neutral events.
@[coder_level 2] def weave (graph bound : Bool) (k : Nat) (a : Rows) : Rows → Rows × Rows
  | [] => ([],[])
  | r :: rs =>
    let next := phase (rs.headD [])
    let n := width graph r next
    let part := a.take n
    let seen := pick graph bound k next r
    let visible := seen.toList.map fun e => 0 :: e.phase :: e.result :: e.state
    let (raw,shared) := weave graph bound (if phase r = 5 then k+1 else k) (a.drop n) rs
    (r :: (part.map fun x => x ++ [r[2]?.getD 0]) ++ raw,
      visible ++ (part.map fun x => 1 :: x.drop 1) ++ shared)

@[coder_level 4] def pair (g : Bool) (i : Nat) (p : Schedule) : Rows × Rows :=
  let a := Admission.history g i p
  let (raw,shared) := weave g (p.limit == 1) 0 (a.drop 3) (history g i p)
  ((a.take 3).map (· ++ [0]) ++ raw, (a.take 3).map (fun x => 1 :: x.drop 1) ++ shared)

-- Reject a truncated merge in either track. The marker on a common event
-- distinguishes the two schemas; only the controller bit and clock anchor
-- are removed from an admission row.
@[coder_level 3] def lossless (d a : Rows) (es : List Event) (xs : Rows × Rows) :=
  xs.1.filter (fun r => r.length == 23) = d ∧
  (xs.1.filter (fun r => r.length == 24)).map List.dropLast = a ∧
  xs.1.length = d.length + a.length ∧
  xs.2.filter (fun r => r.head? == some 0) = es.map (fun e => 0 :: e.phase :: e.result :: e.state) ∧
  xs.2.filter (fun r => r.head? == some 1) = a.map (fun x => 1 :: x.drop 1) ∧
  xs.2.length = es.length + a.length

@[coder_level 4] def complete (g : Bool) (i : Nat) (p : Schedule) :=
  let d := history g i p
  lossless d (Admission.history g i p) (trace g p d) (pair g i p)

@[coder_level 4] theorem joined : ∀ i : Fin 6,
    let p := schedules[i.val]?.getD {budget := 0}
    complete false i p ∧ complete true i p ∧ (pair false i p).2 = (pair true i p).2 := by
  unfold complete lossless
  decide +kernel

end Coder.System.Chronology

open Coder.System in
@[coder_level 4] def Coder.foregroundAdmission := [false,true].flatMap fun graph =>
  (VisitReplay.schedules.mapIdx (fun i p => (Chronology.pair graph i p).1)).flatten
