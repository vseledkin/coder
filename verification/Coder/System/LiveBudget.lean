import Coder.System.Activation
import Coder.System.VisitFuel
import Coder.System.VisitSettlement

/-! Two different causes of refusal. Sufficient interpreter capacity is not
permission to begin a new model call. The caller provides the effective
turn limit and the successful response classes, not a visit allowance. -/
namespace Coder.System.LiveBudget
open Session VisitBridge VisitFuel

/-- The finite scripted cut and the prospective live guard agree on whether
all required visits fit, even for a partly open nested invocation. -/
@[coder_level 2] theorem fits (bs : List Activation.Block) (n : Nat) :
    let xs := bs.flatMap Activation.Block.items
    denied n 0 xs = none ↔ Activation.admit bs n = xs := by
  intro xs
  rw [free_iff (Nat.zero_le n),Nat.zero_add]
  refine ⟨Activation.full bs n,fun h => ?_⟩
  have len := Activation.exact_length bs n
  rw [h] at len
  rw [len]; exact Nat.min_le_left _ _

open VisitSettlement in
@[coder_level 4] theorem joined {c : Config} {r u : Receipt} {events : List VisitTrail.Event}
    (o : Lineage.Origin) (limits : Range c) (admit : Admissible c)
    (grant : (ticket c (initial c)).isSome = true)
    (text : Selective.Ordinary .text r) (tool : Selective.Tool Selective.singleton u)
    (route : Sigil.route SigilGoal.edges (SigilGoal.signal (first c r).goal (gate c (first c r))) = some .turn)
    (checked : VisitLink.accepts c report events = true) :
    let s := first c r
    let t := Turns.next c s (delivered c s 0 u)
    Certificate c t 2 true report ∧ denied (cap c.limit) 0 report = none ∧
    Lineage.Trace c o (.live (initial c),[]) (proposed events c o r u) (.live t,book o r u) ∧
    Lineage.Valid c o (.live t,book o r u) ∧ t.bill.calls = (starts events "ask").length ∧
    report.length < cap c.limit ∧ ticket c t = none ∧ nativeTicket c t = none := by
  intro s t
  have shape : Report c r [delivered c s 0 u] true report :=
    .ordinary text.2 (.last route tool.2)
  have cert : Certificate c t 2 true report := (certified limits admit grant shape).2
  have small := cert.2.2.2.2.2.2.2.1
  have room : report.length < cap c.limit := by
    rw [(exact_cap limits).1]; have := limits.1; omega
  obtain ⟨_,_,trace,valid,_,calls,_,_,no,native⟩ :=
    VisitSettlement.joined o admit grant text tool route checked
  exact ⟨cert,(free_iff (Nat.zero_le _)).mpr (by rw [Nat.zero_add]; exact Nat.le_of_lt room),
    trace,valid,calls,room,no,native⟩

open VisitSettlement in
@[coder_level 4] theorem witness :
    let c := {fixture 100 with limit := 3}
    let r := measured .progress
    let u := measured .complete
    let t := Turns.next c (first c r) (delivered c (first c r) 0 u)
    let events := VisitLink.notifications c report
    (VisitReplay.history true 4 plan).filterMap callback = events.map encode ∧
    Certificate c t 2 true report ∧ report.length = 41 ∧ cap c.limit = 384 ∧
    denied 40 0 report = some (root 41 "queue" "done") ∧ t.tickets.left = 1 ∧
    ticket c t = none ∧ nativeTicket c t = none := by
  intro c r u t events
  have h := joined (c := c) (r := r) (u := u) (events := events) Mixed.origin
    ⟨by decide,by decide⟩ (by simp [c,fixture,Admissible,Option.mem_def]) rfl
    ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ rfl VisitSettlement.witness.1
  exact ⟨captures.1,h.1,rfl,rfl,rfl,rfl,h.2.2.2.2.2.2⟩

end Coder.System.LiveBudget
