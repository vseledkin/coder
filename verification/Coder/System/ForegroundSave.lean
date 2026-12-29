import Coder.System.ForegroundSpine
import Coder.System.PairCuts

/-! The same logical send belongs to two views, not two executions.
Every suffix begins at the synchronized post-send node and keeps the
source history of the paid cut. -/
namespace Coder.System.ForegroundSave
open PairJoin PairAudit
open SecondWriter (Plan deliver reserve settle)
open ForegroundSpine (cut)

variable (p : Bridge.Profile) (q : Plan) (a : PairAuthority.Scope) (dst : Fence.Address)
  (screen : Bool)

@[coder_level 1] def send : Event := .writer (.localStep (.advance (deliver p q)))

@[coder_level 3] structure Through (s t : ForegroundSpine.State) (es : List Event) (u : State) : Prop where
  before : Reachable (ForegroundSpine.system p q a screen) s
  edge : ForegroundSpine.next p q a screen s .send = some t
  tail : Trace p q a dst (PairProof.inputs screen s.edits) (cut t.auth) es u

variable {s t : ForegroundSpine.State} {es fs : List Event} {u v : State}

@[coder_level 3] theorem anchor (run : Through p q a dst screen s t es u) :
    let i := PairProof.inputs screen s.edits
    Init p q a (cut s.auth) ∧ Trace p q a dst i (cut s.auth) (send p q :: es) u ∧
    t.edits = s.edits ∧ s.auth.writer.2 = .paid ∧ s.auth.sampled = true ∧
    t.auth = ⟨(s.auth.writer.1,.sent t.live.tickets),s.auth.observed,false⟩ ∧
    Session.ticket p.cfg (SecondWriter.middle p q) = some t.live.tickets ∧
    WriterGate.Send p q a s.auth.writer.1 s.auth.observed s.auth.sampled i t.live.tickets := by
  intro i
  have ok := (ForegroundSpine.safe p q a screen).reachable run.before
  obtain ⟨init,freeze,first,l,point,ticket,hit⟩ := ForegroundSpine.splice p q a screen dst ok run.edge
  subst l
  have pre : Reachable (PairAuthority.system p q a)
      ⟨(s.auth.writer.1,.paid),s.auth.observed,s.auth.sampled⟩ := by
    rw [← init.2.1]; exact ok.1
  have fresh := ((PairAuthority.delivery p q a pre).2.mpr ⟨_,hit.2⟩).1
  obtain ⟨same,_,grant,_⟩ := WriterGate.send p q a pre hit
  rw [same] at grant
  have act : PairAuthority.Step p q a s.auth (.act (deliver p q)) t.auth := first.2.1
  obtain ⟨desk,_,observed,spent⟩ := PairAuthority.frame p q a act
  have eq : t.auth = ⟨(s.auth.writer.1,.sent t.live.tickets),s.auth.observed,false⟩ := by
    rw [← desk,← point,← observed,← spent]
  exact ⟨init,.cons first run.tail,freeze,init.2.1,fresh,eq,grant,hit⟩

@[coder_level 3] theorem live (run : Through p q a dst screen s t es u) :
    Reachable (system p q a dst (PairProof.inputs screen s.edits)) u := by
  obtain ⟨init,path,_⟩ := anchor p q a dst screen run
  exact path.reachable (.start init)

@[coder_level 0] def edit : ForegroundSpine.Event → Option InputSource.Event
  | .input x => some x
  | _ => none

@[coder_level 2] theorem edits {xs}
    (path : Execution (ForegroundSpine.system p q a screen) (fun e => [e]) s xs t) :
    t.edits = s.edits ++ xs.filterMap edit := by
  induction path with
  | nil => simp
  | @cons x e y fs z step _ ih =>
    have h : ForegroundSpine.next p q a screen x e = some y := step
    cases e with
    | input k =>
      simp only [ForegroundSpine.next] at h
      split at h <;> try contradiction
      obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp h
      simpa [edit] using ih
    | sample | answer | send =>
      have eq : x.edits = y.edits := ForegroundSpine.frame p q a screen h .edits (by simp [ForegroundSpine.writes])
      simpa [List.filterMap_cons,edit,eq] using ih

@[coder_level 2] theorem concat {S E : Type} {m : Machine S E} {b c d : S} {us vs : List E}
      (left : Execution m (fun e => [e]) b us c) (right : Execution m (fun e => [e]) c vs d) :
      Execution m (fun e => [e]) b (us ++ vs) d := by
    induction left with
    | nil => exact right
    | cons step _ ih => exact .cons step (ih right)

-- Any supplied concrete prefix ending here can be used without a
-- reorder. Include its entire source word, then count the shared send
-- once in each projection, even if the tail contains further samples.
@[coder_level 3] theorem from_root {root xs}
    (init : ForegroundSpine.Init p q a root)
    (path : Execution (ForegroundSpine.system p q a screen) (fun e => [e]) root xs s)
    (run : Through p q a dst screen s t es u) :
    s.edits = xs.filterMap edit ∧ t.edits = xs.filterMap edit ∧
    Execution (ForegroundSpine.system p q a screen) (fun e => [e]) root (xs ++ [.send]) t ∧
    Execution (Session.machine p.cfg) (fun e => [e]) root.live
      (xs.filterMap (ForegroundSpine.front p q screen) ++ [.send (SecondWriter.two p q)]) t.live ∧
    PairAuthority.Trace p q a root.auth (xs.filterMap (ForegroundSpine.writer p q) ++
      .act (deliver p q) :: es.filterMap authEvent) u.auth := by
  obtain ⟨beginning,full,frozen,_⟩ := anchor p q a dst screen run
  have source := edits p q a screen path
  rw [init.2.1,List.nil_append] at source
  have valid := (ForegroundSpine.safe p q a screen).initial _ init
  obtain ⟨front,writer⟩ := ForegroundSpine.traces p q a screen valid path
  have actual := (ForegroundSpine.simulate p q a screen ((ForegroundSpine.safe p q a screen).reachable run.before)
    (e := .send) run.edge).1
  have acts := (history p q a dst _ beginning full).2.1
  exact ⟨source,frozen.trans source,concat (vs := [.send]) (d := t) path (.cons (e := ForegroundSpine.Event.send) run.edge .nil),
    concat (vs := [.send (SecondWriter.two p q)]) (d := t.live) front
      (.cons (e := Session.Event.send (SecondWriter.two p q)) actual .nil), concat writer acts⟩

@[coder_level 3] theorem origin (run : Through p q a dst screen s t es u) :
    ∃ root xs, ForegroundSpine.Init p q a root ∧
      Execution (ForegroundSpine.system p q a screen) (fun e => [e]) root xs s := by
  have pre := run.before
  clear run
  induction pre with
  | start h => exact ⟨_,[],h,.nil⟩
  | @next x e y _ hit ih =>
    obtain ⟨root,xs,init,path⟩ := ih
    exact ⟨root,xs ++ [e],init,concat (vs := [e]) (d := y) path (.cons hit .nil)⟩

@[coder_level 3] theorem split (run : Through p q a dst screen s t (es ++ fs) u) :
    ∃ v, Through p q a dst screen s t es v ∧
      Trace p q a dst (PairProof.inputs screen s.edits) v fs u := by
  have aux {x y : State} (h : Trace p q a dst (PairProof.inputs screen s.edits) x (es ++ fs) y) :
      ∃ z, Trace p q a dst (PairProof.inputs screen s.edits) x es z ∧
        Trace p q a dst (PairProof.inputs screen s.edits) z fs y := by
    clear run
    induction es generalizing x with
    | nil => exact ⟨x,.nil,h⟩
    | cons e es ih =>
      cases h with
      | cons hit rest =>
        obtain ⟨z,left,right⟩ := ih rest
        exact ⟨z,.cons hit left,right⟩
  obtain ⟨z,left,right⟩ := aux run.tail
  exact ⟨z,⟨run.before,run.edge,left⟩,right⟩

-- Conservation on the actual joined endpoint, not a separately chosen
-- channel state with the same issue/retirement counts.
@[coder_level 3] theorem balance (run : Through p q a dst screen s t es u) :
    PortHistory.Trace {} (PairCuts.channel es) u.io.channel ∧
    PortHistory.Balance {} (PairCuts.channel es) u.io.channel ∧
    PairPort.Clock u.io ∧ u.auth.writer.1 = s.auth.writer.1 ∧
    ∀ k, PortHistory.issuedAt k (PairCuts.channel es) =
      PortHistory.retiredAt k (PairCuts.channel es) + PortHistory.outstanding k u.io.channel := by
  obtain ⟨init,path,_⟩ := anchor p q a dst screen run
  obtain ⟨_,acts,portRun⟩ := history p q a dst _ init path
  have ch : PortHistory.Trace {} (PairCuts.channel es) u.io.channel :=
    (PairPort.project p q dst portRun).1
  have b := PortHistory.balance PortHistory.empty ch
  have ok := (safe p q a dst _).reachable (live p q a dst screen run)
  refine ⟨ch,b,ok.2.2.2,(PairAuthority.retained p q a acts).1,fun k => ?_⟩
  simpa [PortHistory.outstanding] using b.per_key k

-- The historical writer's completed ledger must be the ticket installed
-- by this live session. Do not equate two opaque ledgers by call count.
@[coder_level 3] theorem ledger (run : Through p q a dst screen s t es u) {l}
    (done : u.auth.writer.2 = .done l) : l = t.live.tickets := by
  have ok := (safe p q a dst _).reachable (live p q a dst screen run)
  have past : SecondWriter.History p q u.auth.writer.2 :=
    ((PairAuthority.safe p q a).reachable ok.1).2.1.2.2
  rw [done] at past
  obtain ⟨_,_,_,_,_,_,ticket,_⟩ := anchor p q a dst screen run
  exact Option.some.inj (past.2.1.2.symm.trans ticket)

@[coder_level 3] theorem held (run : Through p q a dst screen s t es u) {k f}
    (slot : u.io.channel.slot = some (k,f)) :
    u.auth.writer = (s.auth.writer.1,.done t.live.tickets) ∧
    u.io.host = .writing u.auth.writer k ∧
    k = PairPort.key p q dst t.live.tickets u.io.channel.retired ∧
    Bridge.Owns p s.auth.writer.1 k.writer ∧
    (∀ r, f = .answered r → PairPort.fits k r) ∧
    (∀ r, u.io.channel.queue = some (k,r) → f = .answered r) := by
  have ok := (safe p q a dst _).reachable (live p q a dst screen run)
  obtain ⟨⟨x,writing,addr,key,owns,l,atDone,payload⟩,fits⟩ :=
    PairPort.occupied p q dst ok.2.1.1 ok.2.1.2.2 slot
  have link := ok.2.2.1
  rw [writing] at link
  change u.auth.writer = x at link
  subst x
  have same := ledger p q a dst screen run atDone
  subst l
  have desk := (balance p q a dst screen run).2.2.2.1
  have clock := ok.2.2.2
  unfold PairPort.Clock at clock; rw [writing] at clock
  change k.attempt = u.io.channel.retired at clock
  refine ⟨Prod.ext desk atDone,writing,?_,by rw [← desk]; exact owns,fits,?_⟩
  · cases k; simp_all only [PairPort.key]
  · intro r h
    exact (Prod.mk.inj (Option.some.inj (slot.symm.trans (ok.2.1.2.1.2 k r h)))).2

-- Split before projecting. The right-hand segment starts with every
-- residual of the left, including the producer result and queued mail.
@[coder_level 3] theorem prefixes (run : Through p q a dst screen s t (es ++ fs) u) :
    ∃ v, Through p q a dst screen s t es v ∧
      Trace p q a dst (PairProof.inputs screen s.edits) v fs u ∧
      PortHistory.Balance {} (PairCuts.channel es) v.io.channel ∧
      PortHistory.Balance v.io.channel (PairCuts.channel fs) u.io.channel ∧
      PairPort.Clock v.io ∧
      (∀ k f, v.io.channel.slot = some (k,f) →
        v.io.host = .writing (s.auth.writer.1,.done t.live.tickets) k ∧
        Bridge.Owns p s.auth.writer.1 k.writer ∧
        k = PairPort.key p q dst t.live.tickets v.io.channel.retired ∧
        (∀ r, f = .answered r → PairPort.fits k r) ∧
        (∀ r, v.io.channel.queue = some (k,r) → f = .answered r)) := by
  obtain ⟨v,left,right⟩ := split p q a dst screen run
  obtain ⟨_,b,clock,_⟩ := balance p q a dst screen left
  have io := Coupled.project (port p q a dst _) right
  have ch : PortHistory.Trace v.io.channel (PairCuts.channel fs) u.io.channel :=
    (PairPort.project p q dst io).1
  refine ⟨v,left,right,b,PortHistory.balance b.valid ch,clock,?_⟩
  intro k f slot
  obtain ⟨atDone,writing,key,owner,fits,mail⟩ := held p q a dst screen left slot
  rw [atDone] at writing
  exact ⟨writing,owner,key,fits,mail⟩

-- A single synchronized advance is functional even though neither
-- arbitrary authority steps nor the channel are assumed deterministic.
@[coder_level 3] theorem unique_send {i : WriterGate.Inputs} {x : State}
    (left : Step p q a dst i x (send p q) u) (right : Step p q a dst i x (send p q) v) : u = v := by
  obtain ⟨⟨w,xs,b⟩,⟨host,ch⟩⟩ := x
  obtain ⟨⟨m,ys,c⟩,⟨h,r⟩⟩ := u
  obtain ⟨⟨n,zs,f⟩,⟨j,g⟩⟩ := v
  obtain ⟨_,l,_,lp,lc⟩ := left
  obtain ⟨_,k,_,kp,kc⟩ := right
  change PairAuthority.Step p q a _ (.act (deliver p q)) _ at l k
  change PairPort.Move p q dst host (.advance (deliver p q)) h at lp
  change PairPort.Move p q dst host (.advance (deliver p q)) j at kp
  change r = ch at lc; change g = ch at kc
  subst r; subst g
  cases l with
  | act first =>
    cases k with
    | act second =>
      have eq := deterministic p q first second
      subst n
      cases lp with
      | advance first =>
        cases kp with
        | advance second => rw [deterministic p q first second]

-- Samples are observed on the unfiltered parent word. A true bit at
-- the destination after a spent bit requires a new occurrence.
@[coder_level 3] theorem samples {i : WriterGate.Inputs} (path : Trace p q a dst i u es v) :
    (∀ x ∈ u.auth.observed, x ∈ v.auth.observed) ∧
    (∀ x, .sample x ∈ es → x ∈ v.auth.observed) ∧
    (u.auth.sampled = false → v.auth.sampled = true → ∃ x, .sample x ∈ es) := by
  induction path with
  | nil => exact ⟨fun _ m => m,by simp,by simp⟩
  | @cons x e y fs z h _ ih =>
    have edge := h.2.1
    cases e with
    | sample r =>
      have eq := (PairAuthority.frame p q a (e := .sample r) (s := x.auth) (t := y.auth) edge).2.2.2.1
      refine ⟨fun k m => ih.1 k (by rw [eq]; exact List.mem_cons_of_mem _ m),?_,
        fun _ _ => ⟨r,by simp⟩⟩
      intro k mem
      simp only [List.singleton_append,List.mem_cons,Event.sample.injEq] at mem
      rcases mem with rfl|later
      · exact ih.1 k (by rw [eq]; simp)
      · exact ih.2.1 _ later
    | writer op =>
      have transfer : y.auth.observed = x.auth.observed ∧ (x.auth.sampled = false → y.auth.sampled = false) := by
        cases ev : authEvent (.writer op) with
        | none => rw [ev] at edge; change y.auth = x.auth at edge; simp [edge]
        | some act =>
          rw [ev] at edge
          cases act with
          | sample => cases op with
            | operation => contradiction
            | localStep j => cases j <;> simp [authEvent] at ev
          | act f =>
            have fr := (PairAuthority.frame p q a (e := .act f) (s := x.auth) (t := y.auth) edge).2.2
            exact ⟨fr.1,fun _ => fr.2⟩
      refine ⟨fun k m => ih.1 k (by rwa [transfer.1]),fun k m => ih.2.1 k (by simpa using m),?_⟩
      intro empty full
      obtain ⟨r,mem⟩ := ih.2.2 (transfer.2 empty) full
      exact ⟨r,List.mem_cons_of_mem _ mem⟩

-- A reserve cut in the actual suffix, including an intervening good
-- sample and no bad samples before this reservation. Later ones are free.
@[coder_level 3] theorem fresh (run : Through p q a dst screen s t es u)
    (done : u.auth.writer.2 = .done t.live.tickets) :
    ∃ xs ys m e n, es = xs ++ e :: ys ∧ entry e = some (reserve p q t.live.tickets) ∧
      Through p q a dst screen s t xs m ∧
      Step p q a dst (PairProof.inputs screen s.edits) m e n ∧
      Trace p q a dst (PairProof.inputs screen s.edits) n ys u ∧
      m.auth.writer = (s.auth.writer.1,.sent t.live.tickets) ∧ m.auth.sampled = true ∧
      PairAuthority.Access p q a s.auth.writer.1 m.auth.observed ∧
      n.auth.writer = (s.auth.writer.1,.held t.live.tickets) ∧ n.auth.sampled = false ∧
      xs.filterMap entry = [] ∧ .sample (some a) ∈ xs ∧ (∀ r, .sample r ∈ xs → r = some a) := by
  obtain ⟨init,path,_,_,_,sent,_⟩ := anchor p q a dst screen run
  obtain ⟨xs,ys,m,e,n,word,label,pre,hit,post,before,bit,access,held,spent,order⟩ :=
    PairCuts.locate p q a dst _ init path done
  cases xs with
  | nil => contradiction
  | cons f xs =>
    obtain ⟨rfl,rest⟩ := List.cons.inj word
    cases pre with
    | @cons _ _ mid xs _ first left =>
      have edge := (ForegroundSpine.splice p q a screen dst
        ((ForegroundSpine.safe p q a screen).reachable run.before) run.edge).2.2.1
      have eq := unique_send p q a dst first edge
      subst mid
      have info := samples p q a dst left
      have off : (cut t.auth).auth.sampled = false := by rw [sent]; rfl
      obtain ⟨r,mem⟩ := info.2.2 off bit
      have all : ∀ r, Event.sample r ∈ xs → r = some a := fun r h => access.same _ (info.2.1 r h)
      have only : entry (send p q) = some (deliver p q) := rfl
      simp [only] at order
      exact ⟨xs,ys,m,e,n,rest,label,⟨run.before,run.edge,left⟩,hit,post,before,bit,access,
        held,spent,by simpa using order,by rw [← all r mem]; exact mem,all⟩

-- Locate the first publication in a joined word. Once the successful
-- consumption happens the port is frozen, but samples may still change.
@[coder_level 1] def saved (k : PairPort.Key) : Event :=
  .writer (.operation (.consume k (.saved k.payload)))

@[coder_level 3] theorem crossing {i : WriterGate.Inputs} {e : Event} {d k}
    (off : ∀ j r, u.io.host ≠ .published j r) (hit : Step p q a dst i u e v)
    (pub : v.io.host = .published d k) : e = saved k := by
  have h := hit.2.2
  cases e with
  | sample => change v.io = u.io at h; rw [h] at pub; exact (off _ _ pub).elim
  | writer op =>
    have check : PairPort.check op := h.1
    have mv := h.2.1
    rw [pub] at mv
    cases op with
    | localStep act =>
      change PairPort.Move p q dst u.io.host act (.published d k) at mv
      generalize u.io.host = j at mv
      cases mv; contradiction
    | operation ev =>
      cases ev with
      | issue r =>
        change PairPort.Move p q dst u.io.host (.write r) (.published d k) at mv
        generalize u.io.host = x at mv
        cases mv
      | consume j r =>
        change PairPort.Move p q dst u.io.host (.consume j r) (.published d k) at mv
        generalize u.io.host = x at mv
        cases mv; rfl
      | _ => exact (off _ _ (Eq.symm mv)).elim

@[coder_level 3] theorem last_save {i : WriterGate.Inputs} {d k}
    (path : Trace p q a dst i u es v) (off : ∀ j r, u.io.host ≠ .published j r)
    (pub : v.io.host = .published d k) :
    ∃ xs ys m n, es = xs ++ saved k :: ys ∧ Trace p q a dst i u xs m ∧
      Step p q a dst i m (saved k) n ∧ Trace p q a dst i n ys v ∧ v.io = n.io := by
  induction path with
  | nil => exact (off _ _ pub).elim
  | @cons x e y fs z hit tail ih =>
    by_cases old : ∀ j r, y.io.host ≠ .published j r
    · obtain ⟨xs,ys,m,n,rfl,left,finish,right,same⟩ := ih old pub
      exact ⟨e :: xs,ys,m,n,rfl,.cons hit left,finish,right,same⟩
    · have ex : ∃ j r, y.io.host = .published j r := by
        apply Classical.byContradiction; intro bad
        exact old (fun j r eq => bad ⟨j,r,eq⟩)
      obtain ⟨j,r,early⟩ := ex
      have eq := crossing p q a dst off hit early
      subst e
      have consumed : Coupled.Step (PairPort.profile p q dst) x.io
          (.operation (.consume r (.saved r.payload))) y.io := hit.2.2
      have rest := Coupled.project (port p q a dst i) tail
      have fixed : z.io = y.io := (PairPort.final_suffix p q dst consumed (by simp) rest).1
      rw [fixed,early] at pub
      cases pub
      exact ⟨[],fs,x,y,rfl,.nil,hit,tail,fixed⟩

-- The pre-consumption channel cut carries the actual envelope, and the
-- producer, launch and issue must precede it in the same channel word.
@[coder_level 3] theorem publication (run : Through p q a dst screen s t es u) {d k}
    (pub : u.io.host = .published d k) :
    ∃ xs ys m n, es = xs ++ saved k :: ys ∧ Through p q a dst screen s t xs m ∧
      Step p q a dst (PairProof.inputs screen s.edits) m (saved k) n ∧
      Trace p q a dst (PairProof.inputs screen s.edits) n ys u ∧ u.io = n.io ∧
      m.io.channel.queue = some (k,.saved k.payload) ∧
      m.io.host = .writing (s.auth.writer.1,.done t.live.tickets) k ∧
      Bridge.Owns p s.auth.writer.1 k.writer ∧
      k = PairPort.key p q dst t.live.tickets m.io.channel.retired ∧
      u.io.channel.retired = k.attempt + 1 ∧
      ∃ past w x y z, PairCuts.channel xs = past ++ .issue k :: (w ++ .launch k :: (x ++
        .produce k (.saved k.payload) :: (y ++ .enqueue k (.saved k.payload) :: z))) ∧
        past.filter PortHistory.effect = ((PairCuts.channel xs).filterMap PortHistory.receipt).flatMap PortHistory.cycle ∧
        w.filter PortHistory.effect = [] ∧ x.filter PortHistory.effect = [] ∧
        y.filter PortHistory.effect = [] ∧ z.filter PortHistory.effect = [] := by
  obtain ⟨xs,ys,m,n,word,left,hit,right,fixed⟩ := last_save p q a dst run.tail (by intros; simp [cut]) pub
  have pre : Through p q a dst screen s t xs m := ⟨run.before,run.edge,left⟩
  obtain ⟨init,path,_⟩ := anchor p q a dst screen pre
  obtain ⟨queued,num,order⟩ := PairCuts.result_cut p q a dst _ init path hit
  have slot := (balance p q a dst screen pre).2.1.valid.2 _ _ queued
  obtain ⟨atDone,writing,key,owns,_⟩ := held p q a dst screen pre slot
  rw [atDone] at writing
  have clock := (balance p q a dst screen run).2.2.1
  unfold PairPort.Clock at clock; rw [pub] at clock
  exact ⟨xs,ys,m,n,word,pre,hit,right,fixed,queued,writing,owns,key,clock.symm,order⟩

-- A final observation, NOT a final permission sample. Every conclusion
-- refers to the ledger passed by the actual executable send.
@[coder_level 3] theorem confirmed (run : Through p q a dst screen s t es u) {d k}
    (pub : u.io.host = .published d k) :
    let i := PairProof.inputs screen s.edits
    let l := t.live.tickets
    u.auth.writer = (s.auth.writer.1,.done l) ∧
    es.filterMap entry = [reserve p q l,settle p q l] ∧
    PairProof.PrivatePath p q screen s.edits l ∧ i.latched = [] ∧ WriterGate.lines i = [] ∧
    Reserved p q a s.auth.writer.1 l ∧ k.writer = q.key ∧ k.payload = PublishPair.image p q l ∧
    WriterStop.Retired p d k.writer ∧ d.lock.core.disk = k.payload.saved ∧
    d.lock.core.disk.state.bill = Accounting.record (Accounting.record {} q.text.call) q.turn.receipt.call ∧
    d.lock.core.disk.state.goal.used = q.text.amount.getD 0 + q.turn.receipt.amount.getD 0 ∧
    (k.payload.journal.map Lineage.Entry.stamp).Nodup ∧ k.address = dst ∧
    u.io.channel.slot = none ∧ u.io.channel.queue = none ∧
    u.io.channel.issued = u.io.channel.retired ∧ u.io.channel.retired = k.attempt + 1 ∧
    PortHistory.Balance {} (PairCuts.channel es) u.io.channel := by
  intro i l
  obtain ⟨init,path,_⟩ := anchor p q a dst screen run
  obtain ⟨j,writer,order,privatePath,empty,quiet,book,key,payload,retired,disk,bill,units,stamps⟩ :=
    PairProof.confirmed p q a dst screen s.edits init path pub
  have eq : j = t.live.tickets := ledger p q a dst screen run (congrArg Prod.snd writer)
  subst j
  have log : es.filterMap entry = [reserve p q l,settle p q l] :=
    (List.cons.inj (show deliver p q :: es.filterMap entry = _ from order)).2
  obtain ⟨_,b,clock,_⟩ := balance p q a dst screen run
  have ok := (safe p q a dst _).reachable (live p q a dst screen run)
  have host : PairPort.Valid p q dst u.io.host := ok.2.1.1
  rw [pub] at host
  obtain ⟨_,_,shape,_⟩ := host
  have free : u.io.channel.slot = none := by
    cases g : u.io.channel.slot with
    | none => rfl
    | some x =>
      obtain ⟨_,writing,_⟩ := held p q a dst screen run g
      rw [pub] at writing; contradiction
  have noMail : u.io.channel.queue = none := by
    cases g : u.io.channel.queue with
    | none => rfl
    | some m =>
      have bad := b.valid.2 _ _ g
      rw [free] at bad; contradiction
  unfold PairPort.Clock at clock; rw [pub] at clock
  exact ⟨writer,log,privatePath,empty,quiet,book,key,payload,retired,disk,bill,units,stamps,
    shape.1,free,noMail,by simpa [free] using b.valid.1,clock.symm,b⟩

-- Session simulation across the publication boundary: the durable
-- state is exactly the result of posting the pending second response,
-- not a separately consistent state with matching totals.
@[coder_level 3] theorem settlement (run : Through p q a dst screen s t es u) {d k}
    (pub : u.io.host = .published d k) :
    let id := SecondWriter.two p q
    let disk := d.lock.core.disk.state
    Session.step p.cfg s.live (.send id) = some t.live ∧
    Session.step p.cfg t.live (.post id q.turn.receipt) = some disk ∧
    Reachable (Session.machine p.cfg) disk ∧
    Session.Permit p.cfg t.live (.post id q.turn.receipt) ∧
    (∀ other extra, Session.step p.cfg disk (.post other extra) = none) ∧
    (∀ wrong, wrong ≠ id → Session.step p.cfg t.live (.post wrong q.turn.receipt) = none) := by
  intro id disk
  have valid := (ForegroundSpine.safe p q a screen).reachable run.before
  have move : Session.step p.cfg s.live (.send id) = some t.live :=
    (ForegroundSpine.simulate p q a screen valid (e := .send) run.edge).1
  obtain ⟨_,_,_,_,_,sent,_⟩ := anchor p q a dst screen run
  have after := (ForegroundSpine.safe p q a screen).transition _ .send _ valid run.edge
  have linked : ForegroundSpine.Link p q screen t := after.2.2.2
  unfold ForegroundSpine.Link at linked
  rw [sent] at linked
  have actual : t.live = SecondWriter.pending p q t.live.tickets := linked.1
  obtain ⟨_,_,_,_,_,_,_,payload,_,saved,_⟩ := confirmed p q a dst screen run pub
  have post : Session.step p.cfg t.live (.post id q.turn.receipt) = some disk := by
    unfold disk
    rw [saved,payload,actual]
    simp [PublishPair.image,SecondWriter.snapshot,SecondWriter.final,SecondWriter.pending,
      Session.step,Session.dispatched,Session.fresh,id,SecondWriter.two]
  have edge : (Session.machine p.cfg).step t.live (.post id q.turn.receipt) disk := post
  have pending : Reachable (Session.machine p.cfg) t.live := after.2.2.1
  refine ⟨move,post,.next pending edge,(Session.safe p.cfg).dispatch pending edge,
    Session.no_duplicate_post p.cfg post,?_⟩
  intro wrong bad
  rw [actual]
  simp [Session.step,SecondWriter.pending,Session.dispatched,Session.fresh,id,SecondWriter.two] at bad ⊢
  exact bad

-- The first event of PairPaths.prefixPath is precisely the synchronized
-- edge. Remove it by determinism; never run it again on the suffix.
@[coder_level 2] def retryWord (l : Sigil.Ledger) : List Event :=
  (PairPaths.prefixPath p q a l).tail ++
    (PairPort.retryPath (PairPort.key p q dst l 0) (PairPort.key p q dst l 1)).map Event.writer

@[coder_level 3] theorem success (pre : Reachable (ForegroundSpine.system p q a screen) s)
    (edge : ForegroundSpine.next p q a screen s .send = some t) (tool : q.turn.receipt.update = .complete) :
    let l := t.live.tickets
    let j := PairPort.key p q dst l 1
    let d := PublishPair.close s.auth.writer.1 j.writer j.payload
    ∃ endState, Through p q a dst screen s t (retryWord p q a dst l) endState ∧
      endState.io.host = .published d j ∧ endState.io.channel.issued = 2 ∧
      endState.io.channel.retired = 2 ∧ endState.auth.sampled = false ∧
      endState.auth.observed = none :: some a :: s.auth.observed ∧
      PairAuthority.intact a endState.auth.observed = false := by
  intro l j d
  have empty : Through p q a dst screen s t [] (cut t.auth) := ⟨pre,edge,.nil⟩
  obtain ⟨init,_,_,paid,_,_,_,go⟩ := anchor p q a dst screen empty
  have authPre : Reachable (PairAuthority.system p q a)
      ⟨(s.auth.writer.1,.paid),s.auth.observed,s.auth.sampled⟩ := by
    rw [← paid]; exact init.1
  let i := PairProof.inputs screen s.edits
  obtain ⟨_,start,finish,_⟩ := PairPaths.branches p q a dst i authPre go tool
  have spine := (ForegroundSpine.splice p q a screen dst ((ForegroundSpine.safe p q a screen).reachable pre) edge).2.2.1
  have root : PairPaths.node (s.auth.writer.1,.paid) s.auth.observed s.auth.sampled = cut s.auth := by
    rw [← paid]; rfl
  rw [root] at start
  cases start with
  | @cons _ _ mid _ _ first rest =>
    have eq := unique_send p q a dst first spine
    subst mid
    have path := PairPaths.append p q a dst i rest finish
    exact ⟨_,⟨pre,edge,path⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- A missing or foreign probe between send and reserve cannot be cured
-- by a later good one. No final-state freshness premise is needed.
@[coder_level 3] theorem poisoned {x : Option PairAuthority.Scope} {ys}
    (run : Through p q a dst screen s t (.sample x :: ys) u) (bad : x ≠ some a) :
    ∀ d k, u.io.host ≠ .published d k := by
  intro d k pub
  have done := (confirmed p q a dst screen run pub).1
  obtain ⟨xs,fs,m,e,n,word,entryEq,_,_,_,_,_,_,_,_,_,_,all⟩ :=
    fresh p q a dst screen run (congrArg Prod.snd done)
  cases xs with
  | nil =>
    have head : Event.sample x = e := (List.cons.inj word).1
    subst e; contradiction
  | cons f xs =>
    have head := (List.cons.inj word).1
    exact bad (all x (by rw [← head]; simp))

-- Synthetic, executable start. Obtain the writer from acquisition rather
-- than assuming an independently successful publication or a paid cut.
@[coder_level 4] theorem witness (addr : Fence.Address) :
    let p := PairAuthority.Controls.profile
    let q := PairAuthority.Controls.plan
    let a := PairAuthority.Controls.registered
    ∃ s t u d k, Through p q a addr true s t (retryWord p q a addr t.live.tickets) u ∧
      s.edits = [] ∧ u.io.host = .published d k ∧ k.attempt = 1 ∧
      u.io.channel.issued = 2 ∧ u.io.channel.retired = 2 ∧
      PairAuthority.intact a u.auth.observed = false ∧ WriterStop.Retired p d k.writer ∧
      d.lock.core.disk.state.bill.calls = 2 ∧ d.lock.core.disk.state.goal.used = 55 ∧
      (k.payload.journal.map Lineage.Entry.stamp).Nodup ∧
      ∃ xs ys m, retryWord p q a addr t.live.tickets = xs ++ saved k :: ys ∧
        Through p q a addr true s t xs m ∧ m.io.channel.issued = 2 ∧ m.io.channel.retired = 1 ∧
        m.io.channel.queue = some (k,.saved k.payload) ∧
        m.io.host = .writing (s.auth.writer.1,.done t.live.tickets) k ∧
        Bridge.Owns p s.auth.writer.1 k.writer := by
  intro p q a
  obtain ⟨desk,launch⟩ := SecondWriter.acquire p q rfl rfl
  obtain ⟨s,_,t,pre,_,edits,_,_,_,edge,_⟩ := ForegroundSpine.competing p q a
    PairAuthority.Controls.eligible launch rfl rfl (by decide) rfl rfl 52
  obtain ⟨u,run,pub,i,r,_,_,lost⟩ := success p q a addr true pre edge rfl
  obtain ⟨_,_,_,_,_,_,_,_,retired,_,bill,units,nodup,_⟩ := confirmed p q a addr true run pub
  obtain ⟨xs,ys,m,_,word,left,_,_,_,mail,writing,owner,key,_⟩ := publication p q a addr true run pub
  have idx : m.io.channel.retired = 1 := (congrArg PairPort.Key.attempt key).symm
  have valid := (balance p q a addr true left).2.1.valid
  have count := valid.1
  rw [valid.2 _ _ mail,idx] at count
  exact ⟨s,t,u,_,_,run,edits,pub,rfl,i,r,lost,retired,by rw [bill]; rfl,
    by rw [units]; rfl,nodup,xs,ys,m,word,left,count,idx,mail,writing,owner⟩

end Coder.System.ForegroundSave
