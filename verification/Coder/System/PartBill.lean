import Coder.System.PartFuel

/-! Charges for a completed summary followed by zero, one or two text
replies. This projection requires a successful settlement for each returned
reply. In particular, it is not an abort model for an unposted response. -/
namespace Coder.System.PartFuel
open VisitBridge Activation Session

@[coder_level 1] def settled (xs : List Entry) := (xs.filter child).map Entry.id

@[coder_level 1] theorem pre_stamps (p : Nat) :
    settled ((pre p).flatMap Block.items) = (List.range p).map (fun j => 14+5*j) := by
  unfold settled
  simp only [pre,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    Block.items,compact,List.filter_append,List.map_append]
  change ([] ++ ((children 11 p).filter child).map Entry.id) ++ [] = _
  rw [stamps,List.append_nil]; rfl

@[coder_level 2] theorem all_stamps (p n : Nat) (done : queue p - 8 ≤ n) :
    settled (run p n) = (List.range p).map (fun j => 14+5*j) := by
  let a := pre p
  let b := leaves (root (queue p-7) "ask" "returned" :: after (queue p-6) false ++ closeView (queue p-1) true) ++
    prepare (queue p+1) false ++ leaves (root (queue p+12) "ask" "returned" :: after (queue p+13) false ++ closeView (queue p+18) false)
  have eq : route p = a ++ b := by simp only [a,b,route,List.append_assoc]
  let pick := fun e : Nat × Nat × String => if e.2.1 = 7 ∧ e.2.2 = "settle" then some e.1 else none
  have convert (xs : List Entry) : settled xs = (xs.map address).filterMap pick := by
    induction xs with
    | nil => rfl
    | cons e es ih =>
      unfold settled at *
      by_cases h : e.frame = 7 ∧ e.site = "settle" <;>
        simp [child,address,pick,h] at *
      all_goals assumption
  have safe : ((b.flatMap Block.items).map address).filterMap pick = [] := by
    rw [← convert]; simp [settled,b,leaves,after,closeView,prepare,before,Block.items,child,root]
  have length : (a.flatMap Block.items).length ≤ n := by rw [pre_size];unfold queue at done;omega
  have none (j : Nat) : (((b.flatMap Block.items).take j).map address).filterMap pick = [] := by
    have h := congrArg (fun xs : List Entry => (xs.map address).filterMap pick) (List.take_append_drop j (b.flatMap Block.items))
    simp only [List.map_append,List.filterMap_append,safe] at h
    exact (List.append_eq_nil_iff.mp h).1
  rw [convert,run,Activation.projection,eq,List.flatMap_append,List.take_append,List.take_of_length_le length,
    List.map_append,List.filterMap_append,none,List.append_nil,← convert,pre_stamps]

@[coder_level 1] def ledger (seed : Accounting.Ledger) (rs : List Receipt) :=
  (rs.map Receipt.call).foldl Accounting.record seed

@[coder_level 1] def units (rs : List Receipt) := (rs.map fun r => r.amount.getD 0).sum

-- Only the post-seed suffix belongs to the active goal.
@[coder_level 3] theorem offset (seed : Accounting.Ledger) (rs : List Receipt) :
    let b := ledger seed rs
    b.calls = seed.calls + rs.length ∧
    (b.complete → units rs + b.cached + seed.input + seed.output = b.input + b.output + seed.cached) := by
  induction rs generalizing seed with
  | nil => simp [ledger,units]; omega
  | cons r rs ih =>
    let next := Accounting.record seed r.call
    obtain ⟨count,bal⟩ := ih next
    change (ledger next rs).calls = _ ∧ ((ledger next rs).complete → _)
    constructor
    · rw [count,List.length_cons]; change seed.calls + 1 + _ = _; omega
    intro complete
    have counted : r.call.counted = true := by
      have h := (Accounting.complete_iff next (rs.map Receipt.call)).mp complete
      exact (Bool.and_eq_true_iff.mp h.1).2
    have h := bal complete
    have rbal := r.balance.2 counted
    change units rs + (ledger next rs).cached + (seed.input + r.call.input) + (seed.output + r.call.output) =
      (ledger next rs).input + (ledger next rs).output + (seed.cached + r.call.cached) at h
    change r.amount.getD 0 + units rs + (ledger next rs).cached + seed.input + seed.output =
      (ledger next rs).input + (ledger next rs).output + seed.cached
    omega

@[coder_level 1] def ids (p n : Nat) := settled (run p n) ++ asks (run p n)

@[coder_level 3] theorem charged (p n : Nat) (done : queue p - 8 ≤ n) (seed : Accounting.Ledger)
    (reply : Nat → Receipt) :
    let rs := (ids p n).map reply
    let b := ledger seed rs
    b.calls = seed.calls + p + (if queue p - 7 ≤ n then 1 else 0) +
      (if queue p + 12 ≤ n then 1 else 0) ∧
    (b.complete → units rs + b.cached + seed.input + seed.output = b.input + b.output + seed.cached) := by
  intro rs b
  refine ⟨(offset seed rs).1.trans ?_,(offset seed rs).2⟩
  simp only [rs,ids,all_stamps p n done,sends,List.length_map,List.length_append,List.length_range]
  split <;> split <;> simp <;> omega

end Coder.System.PartFuel
