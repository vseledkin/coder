import Coder.System.InputSource

/-! Three physical requests, two admitted logical calls. Derive occurrence
numbers from the visit/peer schedule, not an assumed shift of request IDs.
The stamp aliases are assigned in order of first custody: first debit,
then pending reservation. They are not the UUIDs on disk. -/
namespace Coder.System.Producer
open SecondWriter

@[coder_level 0] abbrev Row := List Nat
@[coder_level 0] def field (r : Row) (n : Nat) := r[n]?.getD 0
@[coder_level 4] def timeline := VisitReplay.history true 4
  {budget := 100,completeAt := some 2,retry := true}

@[coder_level 1] def summary (rows : List Row) (peer : Row) : Row :=
  let n := field peer 20
  let turn := field peer 12
  let ask := field peer 5
  let find (k : Nat) (f : Row → Bool) :=
    (rows.find? fun r => field r 3 == k && f r).getD []
  let send := find 7 fun r => field r 5 == ask
  let source := if turn == 1 then 0 else field (find 16 fun _ => true) 5
  let beginId := field (find 5 fun r => field r 12 + 1 == turn) 5
  let head := [n,turn,field peer 7,field peer 8,source,beginId,field peer 11,ask,field send 2,field peer 2]
  if field peer 7 != 200 then head ++ List.replicate 11 0 else
  let received := find 8 fun r => field r 21 == n
  let posted := find 9 fun r => field r 22 == n
  let stamp := field posted 15
  let reserved := field posted 7 == 2
  let visit (site : Nat) := if reserved then field (find 1 fun r => field r 4 == site) 5 else 0
  head ++ [field received 2,visit 18,visit 19,field posted 5,field posted 2,
    if reserved then stamp else 0,stamp,field received 21,stamp,field posted 22,field posted 16]

@[coder_level 4] def rows := (timeline.filter (fun r => field r 3 == 18)).map (summary timeline)

-- The typed observer projection is unchanged by a retry *inside* ask.
-- The settled peer request numbers, unlike the stamp aliases, skip 1.
@[coder_level 4] theorem captured :
    let p := SecondWriter.Example.profile true
    let q := WriterVisits.Controls.plan 17 MixedJoin.tool
    let a := {PairAuthority.Controls.registered with view := 17}
    let i := InputSource.start false
    let l := WriterVisits.Controls.second
    let report := VisitLink.notifications p.cfg VisitSettlement.report
    let cuts := report.take 74
    let t := final p q l
    let debits := rows.filter fun r => field r 16 != 0
    ∃ d, WriterVisits.Joined p q d l cuts ∧
      WriterGate.Send p q a d [some a,some a] true i l ∧
      Posted p q d l ∧
      timeline.filterMap VisitSettlement.callback = report.map VisitSettlement.encode ∧
      rows.map (fun r => (field r 0,field r 1,field r 5,field r 7)) = [(1,1,2,13),(2,1,2,13),(3,2,21,32)] ∧
      debits.map (fun r => (field r 16,field r 17)) = [(1,2),(2,3)] ∧
      debits.map (fun r => (field r 18,field r 19)) = [(1,2),(2,3)] ∧
      debits.map (fun r => p.origin.stamp (field r 16 - 1)) =
        ((front p q (.done l)).2.map Lineage.Entry.stamp) ∧
      debits.map (fun r => field r 20) = [(middle p q).goal.used,t.goal.used] ∧
      t.goal.used = 54 ∧ t.goal.status = .complete := by
  intro p q a i l report cuts t debits
  obtain ⟨d,init⟩ := acquire p q rfl rfl
  have policy : PairAuthority.Enrolled p q a := by
    simp [PairAuthority.Enrolled,PairAuthority.request,p,q,a,PairAuthority.Controls.registered,
      WriterVisits.Controls.plan,SecondWriter.Example.profile,Mixed.cfg,Mixed.origin,
      Session.fixture,SigilSession.admit]
  have beginRun : Reachable (PairAuthority.system p q a) ⟨(d,.first),[some a],false⟩ :=
    .start ⟨policy,⟨init,rfl⟩,rfl,rfl⟩
  have edge : PairAuthority.Step p q a ⟨(d,.first),[some a],false⟩ (.act (answer p q))
      ⟨(d,.paid),[some a],false⟩ := .act (.answer init.2.1 rfl)
        (by simp [PairAuthority.needs]) (by simp [PairAuthority.needs])
  have pre : Reachable (PairAuthority.system p q a) ⟨(d,.paid),[some a,some a],true⟩ :=
    .next (.next beginRun edge) (PairAuthority.Step.sample _ (some a))
  obtain ⟨m,hit⟩ := (InputSource.admission p q a pre false true []).mpr ⟨rfl,rfl,by simp,rfl⟩
  have same : m = l := Option.some.inj ((WriterGate.send p q a pre hit).2.2.1.symm.trans rfl)
  subst m
  have check : VisitLink.accepts Mixed.cfg WriterVisits.slice WriterVisits.Controls.trace = true := by decide
  have path := (WriterGate.saved p q a pre hit rfl check (n := 6) (by decide)
    (by simp [p,SecondWriter.Example.profile,Mixed.cfg,Session.fixture,Option.mem_def])).1
  have cutEq : WriterVisits.Controls.trace = cuts := by
    obtain ⟨_,_,h,_⟩ := WriterVisits.Controls.witness
    exact h
  refine ⟨d,cutEq ▸ path,hit,(finish p q path.held).2.1,?_,?_,?_,?_,?_,?_,rfl,rfl⟩
  · change timeline.filterMap VisitSettlement.callback = MixedJoin.events.map VisitSettlement.encode
    decide
  · decide
  · decide +revert
  · decide +revert
  · rfl
  · rfl

end Coder.System.Producer

@[coder_level 4] def Coder.foregroundProducer := Coder.System.Producer.rows
