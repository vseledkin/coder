import Coder.System.AttemptScope
import Coder.System.Producer
import Coder.System.RuntimeCut

/-! The physical projection consumes retry room, not additional VM visits.
For a pair of successful logical flights, derive the activation range, paid
frame and ending from the same acquired desk. Scope probes between attempts
are model obligations; they are not part of the live observer receipt. -/
namespace Coder.System.Flight
open SecondWriter AttemptScope VisitBridge VisitSettlement
variable (p : Bridge.Profile) (q : Plan) (a : PairAuthority.Scope)
variable {d : Refresh.State} {l : Sigil.Ledger} {budget m n : Nat}
variable {us vs : PairAuthority.Samples} {xs ys : List AttemptScope.Event}

@[coder_level 3] theorem range (enrolled : PairAuthority.Enrolled p q a) (start : Launch p q d) :
    VisitFuel.Range p.cfg ∧ ∀ k ∈ p.cfg.cap, 0 < k := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,admit⟩ := enrolled
  obtain ⟨_,_,_,_,lo,hi,_⟩ := SigilSession.restricted _ admit
  obtain ⟨_,_,_,_,_,_,_,_,cost⟩ := (enter p q start).2.2.2.2.2
  refine ⟨⟨lo,hi⟩,fun k mem => ?_⟩
  obtain ⟨t,_,lt⟩ := (Spending.allowed_iff ..).mp cost k mem
  exact Nat.lt_of_le_of_lt (Nat.zero_le t) lt

-- Recover the exact intermediate authority state; do not rebuild a fresh
-- writer and assume a clean sample list after the first POSTs.
@[coder_level 3] theorem atPaid (h : Pair p q a d l budget m n us vs xs ys) :
    Reachable (PairAuthority.system p q a) ⟨(d,.paid),some a :: us,true⟩ ∧
    WriterGate.Send p q a d (some a :: us) true (InputSource.start false) l ∧
    ¬ Progress.Denial p.cfg (VisitBridge.first p.cfg q.text) := by
  obtain ⟨_,init,_,_,_,_,bound,_⟩ := AttemptScope.joined p q a h []
  have returned := (AttemptScope.project p q h.left).1.reachable init
  have paid : PairAuthority.Step p q a ⟨(d,.first),us,true⟩ (.act (answer p q))
      ⟨(d,.paid),us,false⟩ := .act (.answer h.launch.2.1 h.progress)
        (by simp [PairAuthority.needs]) (by simp [PairAuthority.needs])
  have ready : Reachable (PairAuthority.system p q a) ⟨(d,.paid),some a :: us,true⟩ :=
    .next (.next returned paid) (PairAuthority.Step.sample _ (some a))
  obtain ⟨_,_,_,_,active,room,idle,clear,cost⟩ := bound.launch
  have live : 0 < q.first.left := by
    have ok : Session.ticket p.cfg (middle p q) = some l :=
      ((PairAuthority.safe p q a).reachable ((AttemptScope.joined p q a h []).2.2.2.1)).2.1.2.2.2.1.2
    have debit := (Session.ticket_spec _ _ _ ok).2.2.1
    change l.left + 1 = q.first.left at debit
    omega
  refine ⟨ready,⟨(WriterGate.test p q h.launch _).2.2.1.mpr ⟨active,live,rfl,rfl,cost⟩,h.delivery⟩,?_⟩
  rw [(WriterVisits.align p q h.launch).1]
  intro denied
  cases denied with
  | goal bad => exact bad active
  | turns bad => exact Nat.not_le.mpr room bad
  | queued bad => exact Bool.false_ne_true (idle.symm.trans bad)
  | cancelled bad => exact Bool.false_ne_true (clear.symm.trans bad)
  | spending bad => exact bad cost

open Handles Handles.Completion in
@[coder_level 4] theorem activation (h : Pair p q a d l budget m n us vs xs ys)
    {events : List VisitTrail.Event} (check : VisitLink.accepts p.cfg report events = true) :
    let s := middle p q
    let t := final p q l
    let f := expected p.cfg.limit 0
    let g := ending p.cfg.limit
    let shut := {g.host with pendingView := none, delivery := none}
    let capacity := VisitFuel.cap p.cfg.limit
    WriterGate.Send p q a d (some a :: us) true (InputSource.start false) l ∧
    start p.cfg.limit = some f ∧ Aligned p.cfg s 0 f ∧
    close p.cfg s f = some (idle 1 p.cfg.limit,.delivered) ∧
    last p.cfg s t f = some (g,⟨g.result.visit,.calls 2⟩) ∧
    starts events "ask" = [f.ask.visit,g.ask.visit] ∧
    starts events "finish" = [f.answer.visit,g.answer.visit] ∧
    starts events "queue" = [f.answer.visit+2,g.answer.visit+2] ∧
    close p.cfg t g = some (shut,if p.cfg.limit ≤ 2 then .limit else .skip) ∧
    (∀ obj, (queue p.cfg t shut obj).2 = .invalid) ∧
    VisitFuel.Certificate p.cfg t 2 true report ∧ RuntimeCut.cut capacity = report ∧
    (∀ j, VisitFuel.denied capacity 0 (report.take j) = none) ∧
    ((xs ++ ys).filterMap sent).length = m + n + 2 ∧
    ((xs ++ ys).filterMap receipt).map (fun v => v.1.wire) = [m+1,m+1+n+1] ∧
    ((xs ++ ys).filterMap receipt).map (fun v => v.1.request.stamp) =
      (front p q (.done l)).2.map Lineage.Entry.stamp := by
  intro s t f g shut capacity
  obtain ⟨ok,cap⟩ := range p q a h.enrolled h.launch
  obtain ⟨_,send,allow⟩ := atPaid p q a h
  have held := (AttemptScope.joined p q a h []).2.2.2.1
  have tool := ((PairAuthority.safe p q a).reachable held).2.1.2.2.2.2
  have joint := Handles.Completion.joint p.origin ok p.admissible cap ⟨rfl,h.progress⟩ ⟨rfl,tool⟩ allow check
  have mid := (WriterVisits.align p q h.launch).1
  rw [mid] at joint
  obtain ⟨_,_,_,paid,done,_,_,stamps⟩ := posting p q a h
  let onePaid := Admission.settle p.cfg true {state := Session.initial p.cfg} m false q.text
  change Turns.next p.cfg onePaid.state (delivered p.cfg (middle p q) 0 q.turn.receipt) = _ at done
  change onePaid.state = _ at paid
  rw [paid] at done
  change Turns.next p.cfg (middle p q) (delivered p.cfg (middle p q) 0 q.turn.receipt) = _ at done
  simp only [done] at joint
  obtain ⟨openRun,aligned,closeRun,_,finish,asks,_,_,_,ends,_,queues,_,fuel,_,_,closed,_,invalid,_⟩ := joint
  have room : report.length ≤ capacity := fuel.2.2.2.2.2.2.2.2.1
  have full : RuntimeCut.cut capacity = report := (RuntimeCut.boundary capacity).2.2.2.1.mpr room
  obtain ⟨_,_,_,_,left,right,_,wins⟩ := identities p q a h
  refine ⟨send,openRun,aligned,closeRun,finish,asks,ends,queues,closed,invalid,fuel,full,?_,?_,?_,stamps⟩
  · intro j
    apply (VisitFuel.free_iff (Nat.zero_le _)).mpr
    rw [Nat.zero_add,List.length_take]
    exact Nat.le_trans (Nat.min_le_right _ _) room
  · rw [List.filterMap_append,left,right]
    simp only [List.length_append,List.length_map,List.length_range']
    omega
  · rw [wins]; rfl

-- Same three-attempt projection as the independent wire fixture. Inserted
-- probes are ghost evidence, not extra reads attested by that fixture.
open Producer in
@[coder_level 4] theorem three :
    let p := SecondWriter.Example.profile true
    let q := WriterVisits.Controls.plan 17 MixedJoin.tool
    let a := {PairAuthority.Controls.registered with view := 17}
    let l := WriterVisits.Controls.second
    let debits := rows.filter fun r => field r 16 != 0
    ∃ d us vs xs ys, Pair p q a d l 1 1 0 us vs xs ys ∧
      WriterVisits.Joined p q d l WriterVisits.Controls.trace ∧
      ((xs ++ ys).filterMap sent).map Tag.wire = rows.map (fun r => field r 0) ∧
      ((xs ++ ys).filterMap receipt).map (fun v => (v.1.wire,v.1.request.stamp)) =
        debits.map (fun row => (field row 19,p.origin.stamp (field row 18 - 1))) ∧
      VisitFuel.Certificate p.cfg (final p q l) 2 true report ∧
      RuntimeCut.cut (VisitFuel.cap p.cfg.limit) = report ∧
      VisitFuel.denied 20 0 report = some (root 21 "turn" "ready") ∧
      (∀ obj, (Handles.queue p.cfg (final p q l)
        { (Handles.Completion.ending p.cfg.limit).host with pendingView := none, delivery := none }
        obj).2 = .invalid) := by
  intro p q a l debits
  obtain ⟨d,start⟩ := acquire p q rfl rfl
  have policy : PairAuthority.Enrolled p q a := by
    simp [PairAuthority.Enrolled,PairAuthority.request,p,q,a,PairAuthority.Controls.registered,
      WriterVisits.Controls.plan,SecondWriter.Example.profile,Mixed.cfg,Mixed.origin,
      Session.fixture,SigilSession.admit]
  let left := [some a,some a,some a]
  let right := some a :: some a :: left
  obtain ⟨xs,x⟩ := twice (AttemptScope.first p q a) 0 (d,.first) q.text (us := [some a]) (by decide)
  let r := second p q a l
  let ys := [Event.probe (some a),.send ⟨r,3⟩ true,.receive ⟨r,3⟩ q.turn.receipt]
  have y : Run r 2 1 ⟨⟨(d,.sent l),some a :: left,false⟩,2,.waiting⟩ ys
      ⟨⟨(d,.sent l),right,true⟩,3,.returned q.turn.receipt⟩ :=
    .cons (.probe _ _) (.cons (.send rfl (by change PairAuthority.intact a right = true; decide) (.inl rfl)) (.cons (.got _ rfl) .nil))
  have host : Turns.Delivered p.cfg (middle p q) q.turn :=
    Turns.enabled p.cfg (middle p q) 17 MixedJoin.tool rfl
  have h : Pair p q a d l 1 1 0 left right xs ys :=
    ⟨policy,start,x,rfl,.act (.deliver start.2.1 host rfl) (fun _ => by decide) (fun _ => rfl),
      y,.act (.reserve start.2.1 rfl) (fun _ => by decide) (fun _ => rfl)⟩
  have check : VisitLink.accepts Mixed.cfg report MixedJoin.events = true := by decide
  obtain ⟨_,_,_,_,_,_,_,_,_,closed,cert,full,_⟩ := activation p q a h check
  have reach := (PairAuthority.project p q a).reachable (AttemptScope.joined p q a h []).2.2.2.1
  have slice : VisitLink.accepts Mixed.cfg WriterVisits.slice WriterVisits.Controls.trace = true := by decide
  obtain ⟨_,_,_,_,firsts,seconds,_,win⟩ := identities p q a h
  refine ⟨d,left,right,xs,ys,h,WriterVisits.joined p q rfl reach slice,?_,?_,cert,full,by decide,closed⟩
  · rw [List.filterMap_append,firsts,seconds]; rfl
  · rw [win]; rfl

end Coder.System.Flight
