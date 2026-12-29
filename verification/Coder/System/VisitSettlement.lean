import Coder.System.VisitReplay
import Coder.System.VisitLink
import Coder.System.Mixed

/-! A clean Full report with one ordinary progress answer followed by a
singleton completion. The report proves visit order, not the truth of the
normalized responses. Admission is checked independently on the same ledger.
No inferred Sigil handles for native, and no successful report assumed on crash. -/
namespace Coder.System.VisitSettlement
open Session VisitBridge

@[coder_level 1] def report :=
  submission ++ closeView 19 true ++ before 21 ++ after 33 true ++ closeView 40 false

@[coder_level 1] def starts (events : List VisitTrail.Event) (site : String) :=
  VisitTrail.select "Coder" site (events.filterMap VisitTrail.Event.start)

variable {c : Config} {events : List VisitTrail.Event}

@[coder_level 2] theorem positions (checked : VisitLink.accepts c report events = true) :
    starts events "turn" = [2,21] ∧ starts events "ask" = [13,32] ∧
    starts events "reserve" = [37] ∧ starts events "tools" = [38] ∧
    starts events "finish" = [18,39] ∧ starts events "final" = [19,40] ∧
    starts events "queue" = [20,41] := by
  obtain ⟨t,run,paired⟩ := (VisitLink.accepts_iff ..).mp checked
  obtain ⟨_,order,_⟩ := VisitTrail.history (VisitTrail.initial _) run
  change t.started = events.filterMap VisitTrail.Event.start at order
  unfold starts
  rw [← order,← (VisitTrail.pair_spec.mp paired).2.1]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

@[coder_level 2] theorem inactive (c : Config) (s : State) {r : Receipt}
    (tool : r.update = .complete) : (posted c s r).goal.status ≠ .active := by
  simp only [posted,Goal.settle,tool]
  split
  · assumption
  · dsimp; split <;> simp_all <;> split <;> simp

@[coder_level 1] def book (o : Lineage.Origin) (r u : Receipt) : Lineage.Book :=
  [⟨o.stamp 0,r.call⟩,⟨o.stamp 1,u.call⟩]

@[coder_level 2] def actions (c : Config) (o : Lineage.Origin) (r u : Receipt) : List Lineage.Action :=
  let b := Selective.bind o.supply (first c r) (key c 2) u
  [.run (.accept (.send (key c 1))), .run (.direct .text (key c 1) r),
   .run (.accept (.send (key c 2))), .run (.reserve Selective.singleton b), .run (.settle b),
   .run (.reject (.send (key c 3)))]

variable {r u : Receipt}

@[coder_level 4] theorem execute (o : Lineage.Origin) (admit : Admissible c)
    (grant : (ticket c (initial c)).isSome = true)
    (text : r.update = .progress) (tool : u.update = .complete)
    (host : Turns.Delivered c (first c r) (delivered c (first c r) 0 u)) :
    let s := first c r
    let t := Turns.next c s (delivered c s 0 u)
    Lineage.Trace c o (.live (initial c),[]) (actions c o r u) (.live t,book o r u) ∧
    Reachable (Lineage.system c o) (.live t,book o r u) ∧
    t.bill.calls = 2 ∧ Balanced t ∧ t.goal.status ≠ .active ∧
    ticket c t = none ∧ nativeTicket c t = none := by
  intro s t
  obtain ⟨_,⟨p,send,post⟩,ready,one⟩ := submit (r := r) admit grant
  have head : Selective.Step c o.supply (.live (initial c)) (.accept (.send (key c 1))) (.live p) :=
    .accept trivial send
  have direct : Selective.Step c o.supply (.live p) (.direct .text (key c 1) r) (.live s) :=
    .direct ⟨rfl,text⟩ post
  have start : Reachable (Lineage.system c o) (.live (initial c),[]) :=
    .start ⟨⟨_,⟨rfl,admit⟩,rfl⟩,rfl⟩
  obtain ⟨_,_,l,hit,_,ask,accept,settled⟩ := Turns.admitted c s (delivered c s 0 u) ready host
  let pending := dispatched s l
  have id : fresh c s = key c 2 := by unfold fresh s; rw [one]
  have dispatch : Selective.Step c o.supply (.live s) (.accept (.send (key c 2))) (.live pending) :=
    .accept trivial (id ▸ ask)
  let b := Selective.bind o.supply s (key c 2) u
  have reserve : Selective.Step c o.supply (.live pending) (.reserve Selective.singleton b)
      (.held pending b (Image.capture (b.job c pending))) :=
    .reserve ⟨⟨rfl,tool⟩,⟨rfl,rfl⟩,rfl,id.symm⟩
  have eq : t = posted c pending u := by
    simp only [t,Turns.next,advance,hit,ite_true,accept]
    rfl
  have stop : t.goal.status ≠ .active := eq.symm ▸ inactive c pending tool
  have none := blocked c t (.inr (.inr (.inr (.inl stop))))
  have refuse : Selective.Step c o.supply (.live t) (.reject (.send (key c 3))) (.live t) :=
    .reject (by simp [step,none])
  have done : Selective.Step c o.supply (.held pending b (Image.capture (b.job c pending)))
      (.settle b) (.live t) := by rw [eq]; exact .settle
  have stamp : b.stamp = o.stamp 1 := congrArg o.stamp one
  have run : Lineage.Trace c o (.live (initial c),[]) (actions c o r u) (.live t,book o r u) := by
    unfold book; rw [← stamp]
    exact .cons (Lineage.Step.run head) (.cons (Lineage.Step.run direct)
      (.cons (Lineage.Step.run dispatch) (.cons (Lineage.Step.run reserve)
        (.cons (Lineage.Step.run done) (.cons (Lineage.Step.run refuse) .nil)))))
  have reached := run.reachable start
  have linked : Lineage.Linked o (book o r u) t := ((Lineage.safe c o).reachable reached).2
  have live : Reachable (machine c) t := by rw [eq]; exact settled.1
  exact ⟨run,reached,linked.1,balanced c live,stop,none,(native_agrees c live).symm.trans none⟩

/-- Participant projection within the checked report only. Each visit that
returns successfully contributes its local action in dispatch order. This
is not a parser for arbitrary rows. The extra denied proposal is a model
challenge after the report, not a third physical attempt. -/
@[coder_level 2] def participant (c : Config) (o : Lineage.Origin) (r u : Receipt)
    (v : VisitTrail.Visit) : Option Lineage.Action :=
  let b := Selective.bind o.supply (first c r) (key c 2) u
  if v.agent != "Coder" then none else match v.site with
  | "ask" => some (.run (.accept (.send (key c (if v.id = 13 then 1 else 2)))))
  | "finish" => some (.run (if v.id = 18 then .direct .text (key c 1) r else .settle b))
  | "reserve" => some (.run (.reserve Selective.singleton b))
  | _ => none

@[coder_level 2] def proposed (events : List VisitTrail.Event) (c : Config) (o : Lineage.Origin)
    (r u : Receipt) :=
  (events.filterMap VisitTrail.Event.start).filterMap (participant c o r u) ++
    [.run (.reject (.send (key c 3)))]

@[coder_level 3] theorem projection (o : Lineage.Origin) (r u : Receipt)
    (checked : VisitLink.accepts c report events = true) :
    proposed events c o r u = actions c o r u := by
  obtain ⟨t,run,paired⟩ := (VisitLink.accepts_iff ..).mp checked
  obtain ⟨_,order,_⟩ := VisitTrail.history (VisitTrail.initial _) run
  change t.started = events.filterMap VisitTrail.Event.start at order
  unfold proposed
  rw [← order,← (VisitTrail.pair_spec.mp paired).2.1]
  rfl

/-- No free route or independent host authorization bit: derive it from the
first posted state, using the same normalized reply and run. -/
@[coder_level 4] theorem joined (o : Lineage.Origin) (admit : Admissible c)
    (grant : (ticket c (initial c)).isSome = true)
    (text : Selective.Ordinary .text r) (tool : Selective.Tool Selective.singleton u)
    (route : Sigil.route SigilGoal.edges (SigilGoal.signal (first c r).goal (gate c (first c r))) = some .turn)
    (checked : VisitLink.accepts c report events = true) :
    let s := first c r
    let t := Turns.next c s (delivered c s 0 u)
    starts events "ask" = [13,32] ∧ starts events "reserve" = [37] ∧
    Lineage.Trace c o (.live (initial c),[]) (proposed events c o r u) (.live t,book o r u) ∧
    Lineage.Valid c o (.live t,book o r u) ∧
    (book o r u |>.map Lineage.Entry.stamp).Nodup ∧
    t.bill.calls = (starts events "ask").length ∧ Balanced t ∧ t.goal.status ≠ .active ∧
    ticket c t = none ∧ nativeTicket c t = none := by
  have owner := ((SigilGoal.routes ..).mp route).1
  have ok := (SigilGoal.native_agreement _ _ owner).mp route
  have host := Turns.enabled c _ 0 u ok
  obtain ⟨run,reach,count,rest⟩ := execute o admit grant text.2 tool.2 host
  have valid := (Lineage.safe c o).reachable reach
  obtain ⟨_,asks,reserve,_⟩ := positions checked
  rw [projection o r u checked,asks]
  exact ⟨rfl,reserve,run,valid,Lineage.unique o valid.2,count,rest⟩

@[coder_level 4] theorem witness :
    let cfg := {fixture 100 with limit := 3}
    let r := measured .progress
    let u := measured .complete
    let events := VisitLink.notifications cfg report
    let t := Turns.next cfg (first cfg r) (delivered cfg (first cfg r) 0 u)
    VisitLink.accepts cfg report events = true ∧
    Lineage.Trace cfg Mixed.origin (.live (initial cfg),[]) (proposed events cfg Mixed.origin r u)
      (.live t,book Mixed.origin r u) ∧ t.goal.used = 54 ∧ t.goal.status = .complete ∧
    VisitLink.accepts cfg report (VisitLink.notifications cfg VisitLink.sample) = false := by
  intro cfg r u events t
  have ok : VisitLink.accepts cfg report events = true := by decide
  have h := joined (r := r) (u := u) Mixed.origin
    (by simp [Admissible,cfg,fixture,Option.mem_def]) rfl ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ rfl ok
  exact ⟨ok,h.2.2.1,rfl,rfl,by decide⟩

/-- Keep all nested opens and returns in callback order, including outcome
codes on return. Other rows remain in the full replay comparison. -/
@[coder_level 1] def callback (row : List Nat) : Option (List Nat) :=
  match row with
  | _ :: _ :: _ :: phase :: site :: id :: parent :: result :: _ =>
    if phase = 1 ∨ phase = 2 then some [phase,site,id,parent,result] else none
  | _ => none

@[coder_level 1] def code (v : VisitTrail.Visit) (phase outcome : Nat) :=
  [phase,VisitReplay.sites.idxOf v.site + 1,v.id,v.frame,outcome]

@[coder_level 2] def encode : VisitTrail.Event → List Nat
  | .running v => code v 1 0
  | .finish d =>
    let result := (report.find? (·.id == d.visit.id)).map (·.outcome)
    code d.visit 2 (if d.phase = .returned then VisitReplay.outcomes.idxOf (result.getD "") + 1 else 0)

/-- Peer status, logical posts and usage on the saved ledger. Physical
attempt, accepted attempt and billed attempt remain separate positions. -/
@[coder_level 1] def sample (row : List Nat) : Option (List Nat) := do
  let phase ← row[3]?
  if phase = 18 ∨ phase = 9 then
    return [phase,← row[7]?,← row[13]?,← row[16]?,← row[20]?,← row[21]?,← row[22]?]
  else none

@[coder_level 1] def plan : VisitReplay.Schedule := {budget := 100,completeAt := some 2}

@[coder_level 4] theorem captures :
    let cfg := {fixture 100 with limit := 3}
    let graph := VisitReplay.history true 4 plan
    let native := VisitReplay.history false 4 plan
    let events := VisitLink.notifications cfg report
    graph.filterMap callback = events.map encode ∧
    native.filterMap callback = [] ∧
    graph.filterMap sample = [[18,200,0,0,1,0,0],[9,1,1,27,1,1,1],
      [18,200,1,27,2,1,1],[9,2,2,54,2,2,2]] ∧
    native.filterMap sample = graph.filterMap sample := by
  decide

end Coder.System.VisitSettlement
