import Coder.System.WriterVisits
import Coder.System.Reentry
import Coder.System.PairAuthority
import Coder.System.FreshPair

/-! Intersect two independent permissions at the paid writer. The handle
sees latched input and the queue at the sample. The writer sees its scope
history and the proposed callback list. A clean decision alone is not an
emitted request. Neither check consults the second reply or its booking. -/
namespace Coder.System.WriterGate
open SecondWriter PairAuthority

@[coder_level 1] structure Inputs where
  latched : List PendingInputs.Input
  inbox : Sample.Inbox
  changes : List Sample.Change

@[coder_level 1] def lines (i : Inputs) :=
  i.changes.foldl (Sample.update (Sample.visible i.inbox)) (Sample.contents i.inbox)

variable (p : Bridge.Profile) (q : Plan)

@[coder_level 3] def observed (i : Inputs) :=
  Sample.sampled (i.changes.foldl Sample.apply i.inbox)
    (Session.posted p.cfg (PendingInputs.latched (waiting p q) i.latched) q.text)

@[coder_level 3] def result (i : Inputs) :=
  let f := Handles.expected p.cfg.limit 0
  Handles.queue p.cfg (observed p q i) {f.host with pendingView := none} f.obj.value

-- The caller supplies signals, not a gate, allow bit or activation.
@[coder_level 3] theorem test {d} (start : Launch p q d) (i : Inputs) :
    let s := observed p q i
    let out := result p q i
    let f := Handles.expected p.cfg.limit 0
    let go := out.2 = .delivered
    Handles.start p.cfg.limit = some f ∧ Handles.close p.cfg s f = some out ∧
    (go ↔ (middle p q).goal.status = .active ∧ 0 < q.first.left ∧
      i.latched = [] ∧ lines i = [] ∧ Spending.policy p.cfg.cap (Session.spent (middle p q)) = .allow) ∧
    (go ↔ (Session.nativeTicket p.cfg s).isSome = true) ∧
    (go → s = middle p q ∧ Handles.resume p.cfg s f = some (Handles.expected p.cfg.limit 1)) ∧
    (∀ (tries : List Reentry.Try) x, Reentry.apply p.cfg (tries.foldl (Reentry.attempt p.cfg) out.1) x = none) := by
  intro s out f go
  have live : Reachable (Session.machine p.cfg) (Session.initial p.cfg) := .start ⟨rfl,p.admissible⟩
  have sent : Session.step p.cfg (Session.initial p.cfg) (.send (one p)) = some (waiting p q) := by
    simp [Session.step,one,start.2.2,waiting]
  obtain ⟨closed,dead,ok,native,resume,_⟩ := Reentry.single p.cfg live sent i.latched q.text i.inbox i.changes
  have fuel : 0 < p.cfg.limit := (enter p q start).2.2.2.2.2.2.2.2.2.2.1
  refine ⟨Handles.opened _ fuel,closed,ok,native,?_,fun tries => (Reentry.suffix p.cfg dead tries).2⟩
  intro yes
  obtain ⟨_,_,nil,empty,_⟩ := ok.mp yes
  refine ⟨?_,resume yes⟩
  have clear := (Sample.history i.inbox i.changes).2.2.2
  rw [empty] at clear
  simp [s,observed,nil,Sample.sampled,clear,PendingInputs.latched,middle]

variable (a : Scope)
variable {d : Refresh.State} {xs : Samples} {b : Bool}

@[coder_level 3] def Send (d : Refresh.State) (xs : Samples) (b : Bool) (i : Inputs) (l : Sigil.Ledger) :=
  (result p q i).2 = .delivered ∧
  PairAuthority.Step p q a ⟨(d,.paid),xs,b⟩ (.act (deliver p q)) ⟨(d,.sent l),xs,false⟩

@[coder_level 3] theorem criterion (pre : Reachable (PairAuthority.system p q a) ⟨(d,.paid),xs,b⟩)
    (i : Inputs) :
    (∃ l, Send p q a d xs b i l) ↔
    b = true ∧ (∀ x ∈ xs, x = some a) ∧
    q.turn.events = Delivery.success p.cfg ⟨middle p q,a.view⟩ ∧
    (middle p q).goal.status = .active ∧ 0 < q.first.left ∧ i.latched = [] ∧ lines i = [] ∧
      Spending.policy p.cfg.cap (Session.spent (middle p q)) = .allow := by
  have start : Launch p q d := ((PairAuthority.safe p q a).reachable pre).2.1.1
  obtain ⟨_,_,ok,native,next,_⟩ := test p q start i
  have can := (PairAuthority.delivery p q a pre).2
  constructor
  · rintro ⟨l,yes,hit⟩
    obtain ⟨fresh,all,_,order⟩ := can.mpr ⟨l,hit⟩
    exact ⟨fresh,(intact_iff a xs).mp all,order,ok.mp yes⟩
  · rintro ⟨fresh,all,order,allow⟩
    have yes := ok.mpr allow
    have permit := native.mp yes
    rw [(next yes).1] at permit
    obtain ⟨l,grant⟩ := Option.isSome_iff_exists.mp permit
    have session := (SecondWriter.progress p q start ((PairAuthority.safe p q a).reachable pre).2.1.2.2).2
    rw [← Session.native_agrees p.cfg session.1] at grant
    change Session.ticket p.cfg (middle p q) = some l at grant
    obtain ⟨_,_,_,_,active,room,idle,run,cap⟩ := (Session.ticket_spec _ _ _ grant).1
    have sig : SigilGoal.allowed (middle p q).goal (Session.gate p.cfg (middle p q)) = true := by
      simp [SigilGoal.allowed,Session.gate,active,room,idle,run,cap]
    obtain ⟨m,hit⟩ := can.mp ⟨fresh,(intact_iff a xs).mpr all,sig,order⟩
    exact ⟨m,yes,hit⟩

-- A second send cannot be spliced into the same paid history. Sampling
-- again cannot restore a paid source, even after the second post.
@[coder_level 1] def past : Point → Prop
  | .sent _ | .held _ | .done _ => True
  | _ => False

@[coder_level 2] theorem once {s t} {es} (run : PairAuthority.Trace p q a s es t)
    (advanced : past s.writer.2) :
    past t.writer.2 ∧ Event.act (deliver p q) ∉ es := by
  induction run with
  | nil => exact ⟨advanced,by simp⟩
  | @cons s e u es t edge rest ih =>
    have hit : PairAuthority.Step p q a s e u := edge
    have h : past u.writer.2 ∧ e ≠ Event.act (deliver p q) := by
      cases hit with
      | sample => exact ⟨advanced,by simp⟩
      | act next => cases next <;> first | contradiction | exact ⟨trivial,by simp [deliver,reserve,settle]⟩
    obtain ⟨last,absent⟩ := ih h.1
    exact ⟨last,by simpa [Ne.symm h.2] using absent⟩

variable {l : Sigil.Ledger} {i : Inputs}

@[coder_level 3] theorem send (pre : Reachable (PairAuthority.system p q a) ⟨(d,.paid),xs,b⟩)
    (hit : Send p q a d xs b i l) :
    let s := observed p q i
    let t : PairAuthority.State := ⟨(d,.sent l),xs,false⟩
    s = middle p q ∧ PairAuthority.EffectAllowed p q a ⟨(d,.paid),xs,b⟩ (.act (deliver p q)) ∧
    Session.ticket p.cfg s = some l ∧ Session.nativeTicket p.cfg s = some l ∧
    q.turn.events = [(.finish 1 q.turn.view,.sealed),(.deliver p.cfg.owner,.reminder),
      (.beginTurn,.began),(.ask,.sent)] ∧
    Session.fresh p.cfg s ∉ s.tickets.used ∧ l.left + 1 = s.tickets.left ∧
    (∀ other, Session.step p.cfg (pending p q l) (.send other) = none) ∧
    (∀ m, Send p q a d xs b i m → m = l) ∧
    (∀ es u, PairAuthority.Trace p q a t es u → Event.act (deliver p q) ∉ es) := by
  intro s t
  have start : Launch p q d := ((PairAuthority.safe p q a).reachable pre).2.1.1
  have clean : s = middle p q := ((test p q start i).2.2.2.2.1 hit.1).1
  have after : Reachable (PairAuthority.system p q a) t := .next pre hit.2
  obtain ⟨_,_,text,host,grant⟩ := (SecondWriter.safe p q).reachable ((project p q a).reachable after)
  have ready := (SecondWriter.progress p q start text).2
  obtain ⟨order,_,_⟩ := Turns.admitted p.cfg _ _ ready host
  obtain ⟨_,fresh,used,_⟩ := Session.ticket_spec _ _ _ grant
  have both : Session.ticket p.cfg (middle p q) = Session.nativeTicket p.cfg (middle p q) :=
    Session.native_agrees p.cfg ready.1
  refine ⟨clean,(PairAuthority.safe p q a).dispatch pre hit.2,by rw [clean]; exact grant,
    by rw [clean,← both]; exact grant,order,by rw [clean]; exact fresh,
    by rw [clean]; exact used,?_,?_,fun _ _ run => (once p q a run trivial).2⟩
  · intro other; simp [pending,Session.step,Session.ticket,Session.dispatched]
  · intro m alt
    have more : Reachable (PairAuthority.system p q a) ⟨(d,.sent m),xs,false⟩ := .next pre alt.2
    have eq := ((SecondWriter.safe p q).reachable ((project p q a).reachable more)).2.2.2.2
    exact Option.some.inj (eq.symm.trans grant)

-- The report is evidence for the reserved path, NOT an input to Send.
-- At reserve a new positive sample is needed. Only the frozen settlement
-- survives a later negative one. Publication below is a confirmed save.
@[coder_level 4] theorem saved (pre : Reachable (PairAuthority.system p q a) ⟨(d,.paid),xs,b⟩)
    (hit : Send p q a d xs b i l) (tool : q.turn.receipt.update = .complete)
    {events} (check : VisitLink.accepts p.cfg WriterVisits.slice events = true)
    {n : Nat} (text : 0 < n ∧ n ≤ 4000) (size : ∀ k ∈ p.cfg.budget, k < 2^64) :
    let t := PublishPair.close d q.key (PublishPair.image p q l)
    let u := FreshPair.joint p (final p q l)
    WriterVisits.Joined p q d l events ∧
    PairAuthority.Trace p q a ⟨(d,.paid),xs,b⟩
      [.act (deliver p q),.sample (some a),.act (reserve p q l),.sample none,.act (settle p q l)]
      ⟨(d,.done l),none :: some a :: xs,false⟩ ∧
    PublishPair.Submit p q (d,.done l) q.key (PublishPair.image p q l) true t ∧
    WriterStop.Retired p t q.key ∧
    [FreshPair.create p n,FreshPair.ask p,FreshPair.post p 1 q.text,
      FreshPair.ask p,FreshPair.post p 2 q.turn.receipt].foldl AccountedGoal.advance
      (AccountedGoal.start p.cfg.owner) = u ∧
    AccountedGoal.Valid p.cfg.owner u ∧ u.localState.goal = some t.lock.core.disk.state.goal ∧
    u.meter.bill = t.lock.core.disk.state.bill ∧
    ∀ j ∈ [1,2], ∀ (ys : List AccountedGoal.Proposal) r,
      let later := ys.foldl AccountedGoal.advance u
      AccountedGoal.advance later (FreshPair.post p j r) = later := by
  intro t u
  have valid : PairAuthority.Valid p q a ⟨(d,.paid),xs,b⟩ := (PairAuthority.safe p q a).reachable pre
  have clean := ((PairAuthority.delivery p q a pre).2.mpr ⟨l,hit.2⟩).2.1
  have book : PairAuthority.Step p q a ⟨(d,.sent l),some a :: xs,true⟩ (.act (reserve p q l))
      ⟨(d,.held l),some a :: xs,false⟩ :=
    .act (.reserve valid.2.1.1.2.1 tool) (by intro _; simpa [intact] using clean) (fun _ => rfl)
  have loss : Reachable (PairAuthority.system p q a) ⟨(d,.held l),none :: some a :: xs,true⟩ :=
    .next (.next (.next (.next pre hit.2) (PairAuthority.Step.sample _ (some a))) book)
      (PairAuthority.Step.sample _ none)
  have held : Reachable (SecondWriter.system p q) (d,.held l) := (project p q a).reachable loss
  have joined := WriterVisits.joined p q valid.1.1 held check
  have pay := (debt p q a loss).1
  have done : Reachable (SecondWriter.system p q) (d,.done l) :=
    (project p q a).reachable (.next loss pay)
  have commit : PublishPair.Submit p q (d,.done l) q.key (PublishPair.image p q l) true t :=
    .saved ⟨rfl,joined.owned.owner,l,rfl,rfl⟩
  obtain ⟨hist,_,ok,goal,bill,stale⟩ := FreshPair.joined p q held text size commit
  exact ⟨joined,.cons hit.2 (.cons (PairAuthority.Step.sample _ (some a))
    (.cons book (.cons (PairAuthority.Step.sample _ none) (.cons pay .nil)))),commit,
    (PublishPair.published p q done commit).2.1,hist,ok,goal,bill,
    fun j mem ys r => (stale j mem ys r).2⟩

namespace Controls
open PairAuthority.Controls (plan profile registered eligible)

@[coder_level 1] def cleared : Inputs := ⟨[],.screen [],[.arrive 31,.sample,.withdrawn 0]⟩
@[coder_level 1] def blocked : List Inputs := [⟨[.cancel],.screen [],[]⟩,
  ⟨[.enqueue],.plain [] [],[]⟩,{cleared with inbox := .plain [] []},⟨[],.screen [31],[]⟩]

-- Keep the desk, owner and paid reply fixed. Screen withdrawal clears a
-- draft; the same change cannot remove a pending plain-channel input.
@[coder_level 4] theorem challenge :
    let p := profile
    let q := plan
    let a := registered
    let xs := [some a,some a]
    let l := WriterVisits.Controls.second
    let pending := fun d => (PairAuthority.system p q a).init ⟨(d,.first),[some a],false⟩
    ∃ d, pending d ∧ Reachable (PairAuthority.system p q a) ⟨(d,.paid),xs,true⟩ ∧
      Send p q a d xs true cleared l ∧
      WriterVisits.Joined p q d l WriterVisits.Controls.trace ∧
      WriterStop.Retired p (PublishPair.close d q.key (PublishPair.image p q l)) q.key ∧
      (∀ i ∈ blocked, ¬ ∃ m, Send p q a d xs true i m) ∧
      (∀ x, x ≠ some a →
        Reachable (PairAuthority.system p q a) ⟨(d,.paid),some a :: x :: xs,true⟩ ∧
        ¬ ∃ m, Send p q a d (some a :: x :: xs) true cleared m) ∧
      ¬ ∃ m, Send p q a d [some a] false cleared m := by
  intro p q a xs l pending
  obtain ⟨d,start⟩ := acquire p q rfl rfl
  have init : pending d := ⟨eligible,⟨start,rfl⟩,rfl,rfl⟩
  have edge : PairAuthority.Step p q a ⟨(d,.first),[some a],false⟩ (.act (answer p q))
      ⟨(d,.paid),[some a],false⟩ := .act (.answer start.2.1 rfl) (by simp [needs]) (by simp [needs])
  have paid : Reachable (PairAuthority.system p q a) ⟨(d,.paid),[some a],false⟩ :=
    .next (.start init) edge
  have pre : Reachable (PairAuthority.system p q a) ⟨(d,.paid),xs,true⟩ :=
    .next paid (PairAuthority.Step.sample _ (some a))
  obtain ⟨m,ok⟩ := (criterion p q a pre cleared).mpr
    ⟨rfl,by simp [xs],rfl,rfl,by decide,rfl,rfl,rfl⟩
  have eq : m = l := Option.some.inj ((send p q a pre ok).2.2.1.symm.trans rfl)
  subst m
  have checked : VisitLink.accepts Mixed.cfg WriterVisits.slice WriterVisits.Controls.trace = true := by decide
  obtain ⟨joined,_,_,gone,_⟩ := saved p q a pre ok rfl checked (n := 6) (by decide)
    (by simp [p,profile,Example.profile,Mixed.cfg,Session.fixture,Option.mem_def])
  refine ⟨d,init,pre,ok,joined,gone,?_,?_,?_⟩
  · intro i mem more
    have impossible : ∀ j ∈ blocked, ¬ (j.latched = [] ∧ lines j = []) := by decide
    obtain ⟨_,_,_,_,_,empty,nil,_⟩ := (criterion p q a pre i).mp more
    exact impossible i mem ⟨empty,nil⟩
  · intro x ne
    have stale : Reachable (PairAuthority.system p q a) ⟨(d,.paid),some a :: x :: xs,true⟩ :=
      .next (.next pre (PairAuthority.Step.sample _ x)) (PairAuthority.Step.sample _ (some a))
    exact ⟨stale,fun more => ne (((criterion p q a stale cleared).mp more).2.1 x (by simp))⟩
  · intro more
    exact Bool.false_ne_true ((criterion p q a paid cleared).mp more).1

end Controls
end Coder.System.WriterGate
