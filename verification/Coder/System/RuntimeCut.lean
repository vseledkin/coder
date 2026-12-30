import Coder.System.LiveBudget

/-! Activation exhaustion occurs before allocating the next visit. A cut
inside a nested measurement can fail the parent but cannot fabricate a
child. The adapter accepts every action it actually receives. No host
failure, transport uncertainty or product limit override is modeled here. -/
namespace Coder.System.RuntimeCut
open Session VisitBridge VisitSettlement Activation

@[coder_level 2] def blocks : List Block :=
  leaves [root 1 "open" "ready"] ++ prepare 2 false ++
  leaves ([root 13 "ask" "returned"] ++ after 14 false ++ closeView 19 true) ++
  prepare 21 false ++ leaves ([root 32 "ask" "returned"] ++ after 33 true ++ closeView 40 false)

@[coder_level 2] theorem layout : blocks.flatMap Block.items = report := by rfl

@[coder_level 1] def cut (n : Nat) := Activation.admit blocks n

-- The observer starts visits in global order. We can project on addresses
-- because the only possible admitted failure is a childless `auto` at EOF;
-- this is not a rule for projecting arbitrary failed host actions.
@[coder_level 2] theorem boundary (n : Nat) :
    (cut n).map address = (report.take n).map address ∧ (cut n).length = min n 41 ∧
    (VisitFuel.denied n 0 report = none ↔ 41 ≤ n) ∧
    (cut n = report ↔ 41 ≤ n) ∧
    ∀ e, report[n]? = some e → VisitFuel.denied n 0 report = some e := by
  have len : report.length = 41 := rfl
  have size : (cut n).length = min n 41 := by rw [cut, exact_length,layout,len]
  refine ⟨by rw [cut,Activation.projection,layout],size,?_,?_,?_⟩
  · rw [VisitFuel.free_iff (Nat.zero_le _), Nat.zero_add,len]
  · refine ⟨fun h => ?_,fun h => ?_⟩
    · rw [h,len] at size; omega
    · rw [cut,full _ _ (by rw [layout,len];exact h),layout]
  · intro e eq
    obtain ⟨h,rfl⟩ := List.getElem?_eq_some_iff.mp eq
    have split : report = report.take n ++ report[n] :: report.drop (n+1) := by
      rw [← List.drop_eq_getElem_cons h,List.take_append_drop]
    apply Eq.trans (congrArg (VisitFuel.denied n 0) split)
    exact VisitFuel.first_denied (xs := report.take n)
      (used := 0) (limit := n) (e := report[n]) (by simp [List.length_take,Nat.le_of_lt h])
      (report.drop (n+1))

@[coder_level 1] def visits (c : Config) (xs : List Entry) :=
  xs.map fun e => (VisitLink.row c e).visit

@[coder_level 2] theorem visits_prefix (c : Config) (n : Nat) :
    visits c (cut n) ++ visits c (report.drop n) = visits c report := by
  let f := fun x : Nat × Nat × String =>
    (VisitLink.row c ⟨x.1,x.2.1,x.2.2,""⟩).visit
  have project (xs : List Entry) : visits c xs = (xs.map address).map f := by rw [List.map_map];rfl
  rw [project,(boundary n).1,← project,visits,visits,← List.map_append,List.take_append_drop]
  rfl

@[coder_level 3] def ledger (c : Config) (o : Lineage.Origin) (r u : Receipt) (xs : List Entry) :=
  (visits c xs).filterMap (participant c o r u)

-- A hypothetical third request is a challenge in the proof, not an
-- observed callback. Even at full capacity it stays outside the prefix.
@[coder_level 3] theorem split (c : Config) (o : Lineage.Origin) (r u : Receipt) (n : Nat) :
    ledger c o r u (cut n) ++ (ledger c o r u (report.drop n) ++
      [.run (.reject (.send (key c 3)))]) = actions c o r u := by
  rw [ledger,ledger,← List.append_assoc,← List.filterMap_append,visits_prefix]
  rfl

@[coder_level 4] theorem safe_cut {c : Config} {r u : Receipt} (o : Lineage.Origin)
    (ok : Admissible c) (grant : (ticket c (initial c)).isSome = true)
    (text : Selective.Ordinary .text r) (tool : Selective.Tool Selective.singleton u)
    (route : Sigil.route SigilGoal.edges (SigilGoal.signal (first c r).goal (gate c (first c r))) = some .turn)
    (n : Nat) :
    let tail := ledger c o r u (report.drop n) ++ [.run (.reject (.send (key c 3)))]
    ∃ p, Lineage.Trace c o (.live (initial c),[]) (ledger c o r u (cut n)) p ∧
      Reachable (Lineage.system c o) p ∧ Lineage.Valid c o p ∧ p.2 <+: book o r u ∧
      (p.2.map Lineage.Entry.stamp).Nodup ∧
      ∀ a rest, tail = a :: rest → Lineage.Guard c o p.2 p.1 a := by
  intro tail
  have active := (SigilGoal.native_agreement _ _ ((SigilGoal.routes ..).mp route).1).mp route
  have host := Turns.enabled c _ 0 u active
  have run := (VisitSettlement.execute o ok grant text.2 tool.2 host).1
  rw [← split c o r u n] at run
  have start : Reachable (Lineage.system c o) (.live (initial c),[]) :=
    .start ⟨⟨_,⟨rfl,ok⟩,rfl⟩,rfl⟩
  obtain ⟨p,head,_,valid,_,pre,permit⟩ := Lineage.prefixes c o start run
  refine ⟨p,head,head.reachable start,valid,pre,?_,permit⟩
  exact (Lineage.unique o ((Lineage.safe c o).reachable (run.reachable start)).2).sublist
    (pre.sublist.map _)

-- Only a measurement can be omitted while its caller is open. All
-- participants selected by `ledger` have therefore returned successfully.
@[coder_level 2] theorem unwind_only (n : Nat) :
    cut n = (report.take n).map fun e =>
      if e.id = n ∧ e.site = "auto" then {e with outcome := "failed"} else e := by
  have small : ∀ k : Fin 42, cut k.val = (report.take k.val).map fun e =>
      if e.id = k.val ∧ e.site = "auto" then {e with outcome := "failed"} else e := by decide
  by_cases h : n < 42
  · exact small ⟨n,h⟩
  have enough : report.length ≤ n := by change 41 ≤ n;omega
  rw [(boundary n).2.2.2.1.mpr (by omega),List.take_of_length_le enough]
  symm
  refine Eq.trans (b := report.map id) (List.map_congr_left ?_) (by simp)
  intro e he
  have all : ∀ a ∈ report, a.id ≤ 41 := by decide
  have := all e he
  simp [show e.id ≠ n by omega]

@[coder_level 2] theorem posted (n : Nat) :
    count (cut n) "ask" "returned" = (decide (13 ≤ n)).toNat + (decide (32 ≤ n)).toNat ∧
    count (cut n) "finish" "final" = (decide (18 ≤ n)).toNat + (decide (39 ≤ n)).toNat ∧
    count (cut n) "queue" "delivered" = (decide (20 ≤ n)).toNat ∧
    count (cut n) "reserve" "durable" = (decide (37 ≤ n)).toNat ∧
    count (cut n) "tools" "completed" = (decide (38 ≤ n)).toNat := by
  have small : ∀ k : Fin 42,
      count (cut k.val) "ask" "returned" = (decide (13 ≤ k.val)).toNat + (decide (32 ≤ k.val)).toNat ∧
      count (cut k.val) "finish" "final" = (decide (18 ≤ k.val)).toNat + (decide (39 ≤ k.val)).toNat ∧
      count (cut k.val) "queue" "delivered" = (decide (20 ≤ k.val)).toNat ∧
      count (cut k.val) "reserve" "durable" = (decide (37 ≤ k.val)).toNat ∧
      count (cut k.val) "tools" "completed" = (decide (38 ≤ k.val)).toNat := by decide
  by_cases h : n < 42
  · exact small ⟨n,h⟩
  rw [(boundary n).2.2.2.1.mpr (by omega)]
  simp only [show 13 ≤ n by omega,show 18 ≤ n by omega,show 20 ≤ n by omega,
    show 32 ≤ n by omega,show 37 ≤ n by omega,show 38 ≤ n by omega,show 39 ≤ n by omega]
  decide

@[coder_level 0] def sites := ["open","turn","edit","budget","drain","gate","auto","measure","recheck",
  "progress","context","fit","ask","prior","decode","accept","classify","finish","tail","final","queue",
  "reserve","tools"]

@[coder_level 0] def labels := ["ready","allowed","skip","returned","drained","valid","final","delivered",
  "done","failed","probe","fits","tools","durable","completed"]

@[coder_level 1] def action (e : Entry) :=
  if e.site == "recheck" then 4 else
  ["open","turn","edit","budget","drain","gate","progress","context","fit","ask","prior","decode",
    "accept","finish","final","queue","measure","reserve","tools"].idxOf? e.site |>.map (·+1) |>.getD 0

@[coder_level 0] def encode (e : Entry) := [e.id,sites.idxOf e.site + 1,e.frame,
  labels.idxOf e.outcome + 1,action e,(action e != 0).toNat]

@[coder_level 2] def row (n : Nat) :=
  let xs := cut n
  let failed := (VisitFuel.denied n 0 report).isSome
  let calls := (asks xs).length
  let parent := xs.find? fun e => e.outcome == "failed"
  let actions := xs.map action |>.filter (· != 0)
  let sends := actions.count 10
  let done := count xs "queue" "delivered"
  [n,failed.toNat,(!failed).toNat,calls,xs.length,
    (parent.map Entry.id).getD 0,(parent.map fun e => sites.idxOf e.site + 1).getD 0,
    actions.length,actions.length,sends,
    actions.count 14,actions.count 15,actions.count 16,done,actions.count 18,actions.count 19,0]
    ++ xs.flatMap encode

end Coder.System.RuntimeCut

open Coder.System.RuntimeCut in
@[coder_level 2] def Coder.mixedRuntime := (List.range 42 ++ [384]).map row
