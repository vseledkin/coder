import Coder.System.PairPaths
import Coder.System.PairReplay

/-! Specialize to the Sigil row of writerPair, not the synthetic 55-unit
retry example. The authority observations and save channel are ghost cuts;
only the independent Rust row fields are compared to the implementation. -/
namespace Coder.System.PairMatch
open PairJoin PairAudit PairPaths
open PairReplay (profile plan ledger row)

@[coder_level 1] def scope := {PairAuthority.Controls.registered with view := 17}
@[coder_level 1] def plain := PairProof.inputs false []

@[coder_level 4] theorem enter :
    let p := profile true
    let d := WriterStop.desk p
    let xs := [some scope,some scope]
    Reachable (PairAuthority.system p plan scope) ⟨(d,.paid),xs,true⟩ ∧
    WriterGate.Send p plan scope d xs true plain ledger := by
  intro p d xs
  have held := (PairReplay.example_run true).1
  have start : SecondWriter.Launch p plan d := ((SecondWriter.safe p plan).reachable held).1
  have eligible : PairAuthority.Enrolled p plan scope := by
    refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,by decide,rfl,rfl,rfl,rfl,?_⟩
    decide
  have initial : Reachable (PairAuthority.system p plan scope) ⟨(d,.first),[some scope],false⟩ :=
    .start ⟨eligible,⟨start,rfl⟩,rfl,rfl⟩
  have paid : Reachable (PairAuthority.system p plan scope) ⟨(d,.paid),[some scope],false⟩ :=
    .next initial (PairAuthority.Step.act (.answer start.2.1 rfl) (by simp [PairAuthority.needs])
      (by simp [PairAuthority.needs]))
  have pre : Reachable (PairAuthority.system p plan scope) ⟨(d,.paid),xs,true⟩ :=
    .next paid (PairAuthority.Step.sample _ (some scope))
  have grant : Session.ticket p.cfg (SecondWriter.middle p plan) = some ledger :=
    ((SecondWriter.safe p plan).reachable held).2.2.2.1.2
  have admitted := (Session.ticket_spec p.cfg (SecondWriter.middle p plan) ledger grant).1
  obtain ⟨_,_,_,_,active,_,_,_,cap⟩ := admitted
  obtain ⟨l,hit⟩ := (WriterGate.criterion p plan scope pre plain).mpr
    ⟨rfl,by simp [xs],rfl,active,by decide,rfl,rfl,cap⟩
  obtain ⟨same,_,ticket,_⟩ := WriterGate.send p plan scope pre hit
  rw [same] at ticket
  have eq : l = ledger := Option.some.inj (ticket.symm.trans grant)
  subst l; exact ⟨pre,hit⟩

@[coder_level 4] theorem published (dst : Fence.Address) :
    let p := profile true
    let d := WriterStop.desk p
    let k := PairPort.key p plan dst ledger 0
    let xs := [some scope,some scope]
    let s := node (d,.paid) xs true
    let u := node (d,.done ledger) (none :: some scope :: xs) false
    let t : State := ⟨u.auth,PairPort.closed d k⟩
    let saved := PairPort.Result.saved k.payload
    let fs := PairPort.stage k saved ++ [Coupled.Event.operation (.consume k saved)]
    let es := prefixPath p plan scope ledger ++ fs.map Event.writer
    let disk := (PairPort.desk t.io.host).lock.core.disk
    Init p plan scope s ∧ Trace p plan scope dst plain s es t ∧
    PairProof.PrivatePath p plan false [] ledger ∧
    (row true)[10]? = some (100 - (SecondWriter.middle p plan).goal.used) ∧
    (row true)[24]? = some disk.state.goal.used ∧ (row true)[29]? = some disk.state.bill.calls ∧
    (row true)[30]? = some disk.state.goal.used ∧ disk.state.goal.used = 38 ∧
    disk.state.goal.status = .complete ∧ disk.state.bill.calls = 2 := by
  intro p d k xs s u t saved fs es disk
  obtain ⟨pre,hit⟩ := enter
  obtain ⟨start,run⟩ := prefixRun p plan scope dst plain pre hit rfl
  have shape : PairPort.Shape p plan dst (d,.done ledger) k := ⟨rfl,rfl,ledger,rfl,rfl⟩
  have stage := PairPort.delay p plan dst (r := saved) shape rfl
  have confirm : Coupled.Step (PairPort.profile p plan dst)
      (PairPort.queued (d,.done ledger) k saved) (.operation (.consume k saved)) t.io :=
    ⟨trivial,PairPort.Move.saved (PairReplay.example_run true).2.1,Port.Step.consume rfl⟩
  have suffix : PairPort.Trace p plan dst u.io fs t.io :=
    PairPort.append p plan dst stage (PairPort.tick p plan dst confirm .nil)
  have tail := lift p plan scope dst plain u.auth suffix (by simp [fs,PairPort.stage,authEvent])
  have proof := PairProof.approved p plan scope false [] (d := d) (l := ledger) ⟨xs,pre,hit⟩
  exact ⟨start,append p plan scope dst plain run tail,proof.1,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Coder.System.PairMatch
