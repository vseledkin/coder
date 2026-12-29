import Coder.System.PairProof

/-! Construct a common prefix, then branch only at the persistence result.
A loss sample after reservation cannot undo settlement. Confirmation here
is for the already owed journal; no fresh provider work follows the loss. -/
namespace Coder.System.PairPaths
open PairJoin PairAudit
open SecondWriter (Plan deliver reserve settle)

variable (p : Bridge.Profile) (q : Plan) (a : PairAuthority.Scope) (dst : Fence.Address)
  (i : WriterGate.Inputs)

@[coder_level 2] theorem append {s us t vs u} (left : Trace p q a dst i s us t)
    (right : Trace p q a dst i t vs u) : Trace p q a dst i s (us ++ vs) u := by
  induction left with
  | nil => exact right
  | cons step _ ih => exact .cons step (ih right)

@[coder_level 3] theorem lift (w : PairAuthority.State) {s es t} (path : PairPort.Trace p q dst s es t)
    (quiet : ∀ e ∈ es, authEvent (.writer e) = none) :
    Trace p q a dst i ⟨w,s⟩ (es.map Event.writer) ⟨w,t⟩ := by
  induction path with
  | nil => exact .nil
  | @cons x e y ys z step _ ih =>
    have silent := quiet e (by simp)
    have join : Step p q a dst i ⟨w,x⟩ (.writer e) ⟨w,y⟩ := by
      refine ⟨?_,?_,step⟩
      · simp [Screen,silent]
      · rw [silent]; rfl
    exact .cons join (ih fun f mem => quiet f (by simp [mem]))

@[coder_level 1] def node (x : SecondWriter.Node) (xs : PairAuthority.Samples) (b : Bool) : State :=
  ⟨⟨x,xs,b⟩,PairPort.idle x 0⟩

@[coder_level 1] def prefixPath (l : Sigil.Ledger) : List Event :=
  [.writer (.localStep (.advance (deliver p q))),.sample (some a),
   .writer (.localStep (.advance (reserve p q l))),.sample none,
   .writer (.localStep (.advance (settle p q l)))]

@[coder_level 3] theorem prefixRun {d xs b l}
    (pre : Reachable (PairAuthority.system p q a) ⟨(d,.paid),xs,b⟩)
    (hit : WriterGate.Send p q a d xs b i l) (tool : q.turn.receipt.update = .complete) :
    let s := node (d,.paid) xs b
    let t := node (d,.done l) (none :: some a :: xs) false
    Init p q a s ∧ Trace p q a dst i s (prefixPath p q a l) t := by
  intro s t
  have ready := ((PairAuthority.safe p q a).reachable pre).2.1.1.2.1
  have dispatch : SecondWriter.Step p q (d,.paid) (deliver p q) (d,.sent l) :=
    (PairAuthority.project p q a).simulate _ _ _ hit.2
  have fresh := ((PairAuthority.delivery p q a pre).2.mpr ⟨l,hit.2⟩).2.1
  have book : SecondWriter.Step p q (d,.sent l) (reserve p q l) (d,.held l) := .reserve ready tool
  have pay : SecondWriter.Step p q (d,.held l) (settle p q l) (d,.done l) := .settle ready
  let y := node (d,.sent l) xs false
  let z := node (d,.sent l) (some a :: xs) true
  let h := node (d,.held l) (some a :: xs) false
  let j := node (d,.held l) (none :: some a :: xs) true
  have send : Step p q a dst i s (.writer (.localStep (.advance (deliver p q)))) y :=
    ⟨fun _ _ => hit.1,hit.2,trivial,PairPort.Move.advance dispatch,rfl⟩
  have sample : Step p q a dst i y (.sample (some a)) z :=
    ⟨by simp [Screen,authEvent],PairAuthority.Step.sample _ _,rfl⟩
  have reserveStep : Step p q a dst i z (.writer (.localStep (.advance (reserve p q l)))) h :=
    ⟨by simp [Screen,z,node],PairAuthority.Step.act book
      (by intro _; simpa [PairAuthority.intact] using fresh) (fun _ => rfl),trivial,PairPort.Move.advance book,rfl⟩
  have revoke : Step p q a dst i h (.sample none) j :=
    ⟨by simp [Screen,authEvent],PairAuthority.Step.sample _ _,rfl⟩
  have settleStep : Step p q a dst i j (.writer (.localStep (.advance (settle p q l)))) t :=
    ⟨by simp [Screen,j,node],PairAuthority.Step.act pay (by simp [PairAuthority.needs])
      (by simp [PairAuthority.needs]),trivial,PairPort.Move.advance pay,rfl⟩
  exact ⟨⟨pre,rfl,rfl⟩,.cons send (.cons sample (.cons reserveStep (.cons revoke (.cons settleStep .nil))))⟩

@[coder_level 3] theorem branches {d xs b l}
    (pre : Reachable (PairAuthority.system p q a) ⟨(d,.paid),xs,b⟩)
    (hit : WriterGate.Send p q a d xs b i l) (tool : q.turn.receipt.update = .complete) :
    let s := node (d,.paid) xs b
    let t := node (d,.done l) (none :: some a :: xs) false
    let k := PairPort.key p q dst l 0
    let j := PairPort.key p q dst l 1
    let stop : State := ⟨t.auth,⟨.unknown (d,.done l) k,{issued := 1,retired := 1}⟩⟩
    Init p q a s ∧ Trace p q a dst i s (prefixPath p q a l) t ∧
    Trace p q a dst i t ((PairPort.retryPath k j).map Event.writer) ⟨t.auth,PairPort.closed d j⟩ ∧
    Trace p q a dst i t ((PairPort.stage k .uncertain ++
      [Coupled.Event.operation (.consume k PairPort.Result.uncertain)]).map Event.writer) stop ∧
    (∀ fs z, Trace p q a dst i stop fs z → z.io = stop.io) := by
  intro s t k j stop
  obtain ⟨init,run⟩ := prefixRun p q a dst i pre hit tool
  have reach := ((safe p q a dst i).reachable (run.reachable (.start init))).1
  have done : Reachable (SecondWriter.system p q) (d,.done l) := (PairAuthority.project p q a).reachable reach
  have retry := (PairPort.publish_retry p q dst done).1
  obtain ⟨uncertain,freeze,_⟩ := PairPort.unknown_path p q dst done
  refine ⟨init,run,lift p q a dst i _ retry ?_,lift p q a dst i _ uncertain ?_,?_⟩
  · simp [PairPort.retryPath,PairPort.stage,authEvent]
  · simp [PairPort.stage,authEvent]
  · intro fs z tail
    exact freeze _ _ (Coupled.project (port p q a dst i) tail)

@[coder_level 4] theorem witness (addr : Fence.Address) :
    let p := PairAuthority.Controls.profile
    let q := PairAuthority.Controls.plan
    let a := PairAuthority.Controls.registered
    let xs := [some a,some a]
    let l := WriterVisits.Controls.second
    let i := PairProof.inputs true InputSource.Controls.edits
    let k := PairPort.key p q addr l 0
    let j := PairPort.key p q addr l 1
    let ys := prefixPath p q a l ++ (PairPort.retryPath k j).map Event.writer
    ∃ d, let s := node (d,.paid) xs true
         let t := node (d,.done l) (none :: some a :: xs) false
         let u : State := ⟨t.auth,PairPort.closed d j⟩
         Init p q a s ∧ Trace p q a addr i s ys u ∧
         PairProof.PrivatePath p q true InputSource.Controls.edits l ∧
         (PairPort.desk u.io.host).lock.core.disk.state.goal.used = 55 ∧
         (∀ fs z, Trace p q a addr (PairProof.inputs false InputSource.Controls.edits) s fs z →
            z.auth.writer.2 = .paid ∧ fs.filterMap entry = []) ∧
         ∃ fs stop, Trace p q a addr i t fs stop ∧ stop.io.host = .unknown (d,.done l) k ∧
           ∀ gs z, Trace p q a addr i stop gs z → z.io = stop.io := by
  intro p q a xs l i k j ys
  obtain ⟨d,_,pre,send,_⟩ := WriterGate.Controls.challenge
  have hit : WriterGate.Send p q a d xs true i l := send
  obtain ⟨init,run,retry,unknown,freeze⟩ := branches p q a addr i pre hit rfl
  have path := append p q a addr i run retry
  have approval := PairProof.approved p q a true InputSource.Controls.edits (d := d) (l := l) ⟨xs,pre,hit⟩
  refine ⟨d,init,path,approval.1,rfl,?_,_,_,unknown,rfl,freeze⟩
  intro fs z tail
  have no := PairProof.denied p q a addr false InputSource.Controls.edits init tail
    (.inl (by intro h; cases h))
  exact ⟨no.1,no.2.1⟩

end Coder.System.PairPaths
