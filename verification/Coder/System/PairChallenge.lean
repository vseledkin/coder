import Coder.System.PairPaths

/-! The same ordered samples and the same writer/port projection, but
not the same interleaving. A good reservation certificate for this exact
desk and ledger cannot be borrowed by a later contaminated cut. -/
namespace Coder.System.PairChallenge
open PairJoin PairAudit PairPaths
open SecondWriter (Plan deliver reserve settle)

@[coder_level 0] def act (e : SecondWriter.Event) : Event := .writer (.localStep (.advance e))
@[coder_level 0] def draw : Event → Option (Option PairAuthority.Scope)
  | .sample x => some x
  | .writer _ => none

variable (p : Bridge.Profile) (q : Plan) (a : PairAuthority.Scope) (dst : Fence.Address)
  (i : WriterGate.Inputs)

-- Prove a suffix statement on the full parent. This includes all port
-- traffic, not just the action projection of PairAuthority.invalidated.
@[coder_level 3] theorem trapped {d l xs b es t} {bad : Option PairAuthority.Scope}
    (seen : bad ∈ xs) (lost : bad ≠ some a)
    (run : Trace p q a dst i (node (d,.sent l) xs b) es t) :
    t.auth.writer = (d,.sent l) ∧ t.io = PairPort.idle (d,.sent l) 0 ∧
    es.filterMap entry = [] ∧
    (∀ f, ¬Allowed p q a dst i t (act f)) ∧
    ∀ e ∈ es, (∃ x, e = .sample x) ∨ ∃ k r, e = .writer (.operation (.reject k r)) := by
  generalize eq : node (d,.sent l) xs b = start at run
  induction run generalizing xs b with
  | @nil s =>
    subst s
    refine ⟨rfl,rfl,rfl,fun f allowed => ?_,by simp⟩
    exact (PairAuthority.invalidated p q a (s := ⟨(d,.sent l),xs,b⟩) .nil seen lost rfl f).1
      allowed.2.1
  | @cons s e u fs z hit _ ih =>
    subst s
    have next : (∃ ys c, bad ∈ ys ∧ node (d,.sent l) ys c = u) ∧
        ((∃ x, e = .sample x) ∨ ∃ k r, e = .writer (.operation (.reject k r))) := by
      obtain ⟨_,auth,port⟩ := hit
      obtain ⟨w,⟨h,g⟩⟩ := u
      cases e with
      | sample x =>
        change PairAuthority.Step p q a _ (.sample x) w at auth
        change Coupled.State.mk h g = PairPort.idle (d,.sent l) 0 at port
        cases auth; cases port
        exact ⟨⟨_,_,List.mem_cons_of_mem _ seen,rfl⟩,.inl ⟨_,rfl⟩⟩
      | writer f =>
        change Coupled.Step (PairPort.profile p q dst) (PairPort.idle (d,.sent l) 0) f ⟨h,g⟩ at port
        obtain ⟨chk,mv,ch⟩ := port
        cases f with
        | localStep j =>
          cases j with
          | advance f =>
            exact ((PairAuthority.invalidated p q a (s := ⟨(d,.sent l),xs,b⟩)
              .nil seen lost rfl f).2 w auth).elim
          | _ => contradiction
        | operation op =>
          change w = PairAuthority.State.mk (d,.sent l) xs b at auth
          subst w
          change Port.Step {} op g at ch
          cases ch with
          | issue =>
            change PairPort.Move p q dst (.idle (d,.sent l) 0) (.write _) h at mv
            generalize (0 : Nat) = n at mv
            cases mv with
            | issue shape => obtain ⟨_,_,_,falseEq,_⟩ := shape; cases falseEq
          | reject =>
            change h = PairPort.Host.idle (d,.sent l) 0 at mv; subst h
            exact ⟨⟨_,_,seen,rfl⟩,.inr ⟨_,_,rfl⟩⟩
          | _ => contradiction
    obtain ⟨⟨_,_,mem,eq⟩,quiet⟩ := next
    obtain ⟨endNode,endPort,log,no,rest⟩ := ih mem eq
    refine ⟨endNode,endPort,?_,no,?_⟩
    · rcases quiet with ⟨_,rfl⟩|⟨_,_,rfl⟩ <;> exact log
    · intro f h; rcases List.mem_cons.mp h with rfl|inTail
      · exact quiet
      · exact rest f inTail

-- A necessary test on the actual prefix, not an existential Access
-- witness for another schedule on the same desk.
@[coder_level 3] theorem prior {s t before after l}
    (path : PairAuthority.Trace p q a s (before ++ .act (reserve p q l) :: after) t) :
    (∀ x ∈ s.observed, x = some a) ∧ ∀ x, .sample x ∈ before → x = some a := by
  induction before generalizing s with
  | nil =>
    cases path with
    | cons step =>
      change PairAuthority.Step p q a _ (.act (reserve p q l)) _ at step
      cases step with
      | act edge intact =>
        cases edge
        exact ⟨(PairAuthority.intact_iff a _).mp (intact rfl),by simp⟩
  | cons e es ih =>
    cases path with
    | cons step rest =>
      obtain ⟨ok,more⟩ := ih rest
      refine ⟨fun x mem => ok _ ((PairAuthority.frame p q a step).2.1 x mem),?_⟩
      intro x mem
      rcases List.mem_cons.mp mem with rfl|mem
      · change PairAuthority.Step p q a _ (.sample x) _ at step
        cases step; exact ok _ (by simp)
      · exact more x mem

-- Move reserve across two samples. The port order, sample order, desk,
-- ticket, final observation list and successful raw publication all agree.
-- Only the joint order relative to the irreversible booking changes.
@[coder_level 3] theorem reorder {d l xs b bad}
    (pre : Reachable (PairAuthority.system p q a) ⟨(d,.paid),xs,b⟩)
    (send : WriterGate.Send p q a d xs b i l) (tool : q.turn.receipt.update = .complete)
    (lost : bad ≠ some a) :
    let s := node (d,.paid) xs b
    let cut := node (d,.sent l) (some a :: bad :: some a :: xs) true
    let ready := node (d,.done l) cut.auth.observed false
    let k := PairPort.key p q dst l 0
    let j := PairPort.key p q dst l 1
    let finish : State := ⟨ready.auth,PairPort.closed d j⟩
    let publish := (PairPort.retryPath k j).map Event.writer
    let first := [act (deliver p q),.sample (some a)]
    let draws := [Event.sample bad,.sample (some a)]
    let book := act (reserve p q l)
    let good := first ++ book :: draws ++ [act (settle p q l)] ++ publish
    let early := first ++ draws
    let tail := book :: act (settle p q l) :: publish
    Init p q a s ∧ Trace p q a dst i s good finish ∧ Trace p q a dst i s early cut ∧
    good.filterMap draw = (early ++ tail).filterMap draw ∧
    good.filterMap portEvent = (early ++ tail).filterMap portEvent ∧
    Record p q a i ((early ++ tail).filterMap entry) finish.auth.writer ∧
    Reserved p q a d l ∧ Screen p q i cut book ∧ cut.auth.sampled = true ∧
    PairPort.Trace p q dst cut.io (tail.filterMap portEvent) finish.io ∧
    (∀ u, ¬ Trace p q a dst i s (early ++ tail) u) ∧
    (∀ u, ¬ Step p q a dst i cut book u) ∧
    ∀ fs u, Trace p q a dst i cut fs u →
      u.io = cut.io ∧ fs.filterMap entry = [] ∧ ¬ Allowed p q a dst i u book := by
  intro s cut ready k j finish publish first draws book good early tail
  have init : Init p q a s := ⟨pre,rfl,rfl⟩
  let y := node (d,.sent l) xs false
  let z := node (d,.sent l) (some a :: xs) true
  let h := node (d,.held l) (some a :: xs) false
  let restored := node (d,.held l) cut.auth.observed true
  have dispatch : SecondWriter.Step p q (d,.paid) (deliver p q) (d,.sent l) :=
    (PairAuthority.project p q a).simulate _ _ _ send.2
  have gate := ((PairAuthority.safe p q a).reachable pre).2.1.1.2.1
  have reserveEdge : SecondWriter.Step p q (d,.sent l) (reserve p q l) (d,.held l) :=
    .reserve gate tool
  have settleEdge : SecondWriter.Step p q (d,.held l) (settle p q l) (d,.done l) := .settle gate
  have sample (x : State) (v) : Step p q a dst i x (.sample v)
      ⟨{x.auth with observed := v :: x.auth.observed, sampled := true},x.io⟩ :=
    ⟨by simp [Screen,authEvent],PairAuthority.Step.sample _ _,rfl⟩
  have common : Trace p q a dst i s first z := by
    have start : Step p q a dst i s (act (deliver p q)) y :=
      ⟨fun _ _ => send.1,send.2,trivial,PairPort.Move.advance dispatch,rfl⟩
    exact .cons start (.cons (sample y (some a)) .nil)
  have drift (x : State) : Trace p q a dst i x draws
      ⟨{x.auth with observed := some a :: bad :: x.auth.observed, sampled := true},x.io⟩ :=
    .cons (sample x bad) (.cons (sample _ (some a)) .nil)
  have dirty : Trace p q a dst i s early cut := append p q a dst i common (drift z)
  have clean := ((PairAuthority.delivery p q a pre).2.mpr ⟨l,send.2⟩).2.1
  have booking : Step p q a dst i z book h :=
    ⟨by simp [Screen,z,node],PairAuthority.Step.act reserveEdge
      (by intro _; simpa [PairAuthority.intact] using clean) (fun _ => rfl),
      trivial,PairPort.Move.advance reserveEdge,rfl⟩
  have payment : Step p q a dst i restored (act (settle p q l)) ready :=
    ⟨by simp [Screen,restored,node],PairAuthority.Step.act settleEdge (by simp [PairAuthority.needs])
      (by simp [PairAuthority.needs]),trivial,PairPort.Move.advance settleEdge,rfl⟩
  have prefixOk : Trace p q a dst i s (first ++ book :: draws ++ [act (settle p q l)]) ready :=
    append p q a dst i (append p q a dst i common (.cons booking (drift h))) (.cons payment .nil)
  have cert := ((safe p q a dst i).reachable (prefixOk.reachable (.start init))).1
  have done : Reachable (SecondWriter.system p q) (d,.done l) := (PairAuthority.project p q a).reachable cert
  have io := (PairPort.publish_retry p q dst done).1
  have cleanRun : Trace p q a dst i s good finish := append p q a dst i prefixOk
    (lift p q a dst i ready.auth io (by simp [PairPort.retryPath,PairPort.stage,authEvent]))
  have record := (history p q a dst i init cleanRun).1
  have raw : SecondWriter.Trace p q (d,.sent l) [reserve p q l,settle p q l] (d,.done l) :=
    .cons reserveEdge (.cons settleEdge .nil)
  have forged : PairPort.Trace p q dst cut.io (tail.filterMap portEvent) finish.io :=
    PairPort.append p q dst (PairPort.lift p q dst raw) io
  refine ⟨init,cleanRun,dirty,rfl,rfl,record,record.2.2,by simp [Screen,cut,node],rfl,forged,?_,?_,?_⟩
  · intro u fake
    have wrong := (history p q a dst i init fake).2.1
    rw [List.filterMap_append] at wrong
    exact lost ((prior p q a (before := early.filterMap authEvent) (l := l)
      (after := (act (settle p q l) :: publish).filterMap authEvent) wrong).2 bad
      (by simp [early,first,draws,authEvent,act]))
  · intro u edge
    exact (PairAuthority.invalidated p q a (s := cut.auth) .nil (by simp [cut,node]) lost rfl _).2
      u.auth edge.2.1
  · intro fs u run
    obtain ⟨_,same,quiet,off,_⟩ := trapped p q a dst i (xs := some a :: bad :: some a :: xs)
      (by simp) lost run
    exact ⟨same,quiet,off _⟩

-- Terminal linkage is not an attempt provenance check. Changing only
-- the ordinal preserves the component checks and linkage, but not the joined clock.
@[coder_level 3] theorem relabel {w d k c}
    (real : Reachable (system p q a dst i) ⟨w,⟨.published d k,c⟩⟩) :
    let fake : State := ⟨w,⟨.published d {k with attempt := k.attempt+1},c⟩⟩
    (Reachable (PairAuthority.system p q a) fake.auth ∧ (PairPort.system p q dst).valid fake.io ∧
      Linked p q fake.auth.writer fake.io.host) ∧ ¬ Valid p q a dst fake ∧ ¬Reachable (system p q a dst i) fake := by
  intro fake
  obtain ⟨reach,⟨v,portOk,j⟩,link,clock⟩ := (safe p q a dst i).reachable real
  change PairPort.Joined ⟨.published d k,c⟩ at j
  have invalid : ¬Valid p q a dst fake := by
    intro altered
    have n : k.attempt+1 = c.retired := clock
    have m : k.attempt+1+1 = c.retired := altered.2.2.2
    omega
  refine ⟨⟨reach,⟨v,portOk,?_⟩,link⟩,invalid,fun h => invalid ((safe p q a dst i).reachable h)⟩
  · change PairPort.Joined fake.io
    cases eq : c.slot <;> simp [fake,PairPort.Joined,eq] at j ⊢

-- In contrast to attempt substitution, a foreign address survives
-- Linked alone, but not the combination with the port's Shape.
@[coder_level 3] theorem destination {w d k c} (other : Fence.Address)
    (v : Valid p q a dst ⟨w,⟨.published d k,c⟩⟩) :
    let moved : State := ⟨w,⟨.published d {k with address := other},c⟩⟩
    Linked p q w.writer moved.io.host ∧ (Valid p q a dst moved ↔ other = dst) := by
  intro moved
  refine ⟨v.2.2.1,?_,?_⟩
  · intro ok
    have host : PairPort.Valid p q dst moved.io.host := ok.2.1.1
    obtain ⟨_,_,shape,_⟩ := host
    exact shape.1
  · intro same
    have host : PairPort.Valid p q dst (.published d k) := v.2.1.1
    obtain ⟨_,_,shape,_⟩ := host
    have eq : other = k.address := same.trans shape.1.symm
    unfold moved; rw [eq]; exact v

open PairAuthority.Controls (profile plan registered)

@[coder_level 4] theorem witness (addr : Fence.Address) :
    let p := profile
    let q := plan
    let a := registered
    let xs := [some a,some a]
    let bad := some {a with grantEpoch := a.grantEpoch+1}
    let i := PairProof.inputs true InputSource.Controls.edits
    let l := WriterVisits.Controls.second
    let j := PairPort.key p q addr l 1
    ∃ d, let cut := node (d,.sent l) (some a :: bad :: some a :: xs) true
         let w := (node (d,.done l) cut.auth.observed false).auth
         let finish : State := ⟨w,PairPort.closed d j⟩
         Reachable (system p q a addr i) cut ∧ Reserved p q a d l ∧
         Reachable (system p q a addr i) finish ∧
         (∃ es, PairPort.Trace p q addr cut.io es finish.io) ∧
         (∀ es t, Trace p q a addr i cut es t → t.io = cut.io ∧
           ¬Allowed p q a addr i t (act (reserve p q l))) ∧
         let fake : State := ⟨w,⟨.published (PairPort.desk finish.io.host)
           {j with attempt := 2},finish.io.channel⟩⟩
         (Reachable (PairAuthority.system p q a) fake.auth ∧ (PairPort.system p q addr).valid fake.io ∧
      Linked p q fake.auth.writer fake.io.host) ∧ ¬ Valid p q a addr fake ∧ ¬Reachable (system p q a addr i) fake := by
  intro p q a xs bad i l j
  obtain ⟨d,_,pre,send,_⟩ := WriterGate.Controls.challenge
  have hit : WriterGate.Send p q a d xs true i l := send
  obtain ⟨init,good,early,_,_,_,reserved,_,_,raw,_,_,deny⟩ :=
    reorder p q a addr i pre hit rfl (bad := bad) (by decide)
  have done := good.reachable (.start init)
  exact ⟨d,early.reachable (.start init),reserved,done,⟨_,raw⟩,
    fun fs t run => ⟨(deny fs t run).1,(deny fs t run).2.2⟩,
    relabel p q a addr i (k := j) (d := PublishPair.close d j.writer j.payload)
      (c := {issued := 2,retired := 2}) done⟩

end Coder.System.PairChallenge
