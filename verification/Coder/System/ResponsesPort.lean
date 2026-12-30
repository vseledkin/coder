import Coder.System.PortHistory
import Coder.System.Coupled
import Coder.System.Replay
import Coder.Retry

/-! One ordinary nonstreaming Responses request. Only explicit advised
HTTP 503 and a complete normalized measured answer are in this alphabet.
Attempts are one-based within this operation. No accounting inference
about server work, and no manufactured usage on exhaustion. -/
namespace Coder.System.ResponsesPort

@[coder_level 1] structure Request where
  cfg : Session.Config
  before : Session.State
  visit : Sigil.Visit
  waiting : Session.State
  retries : Nat
  cap : Option Nat

@[coder_level 0] structure Key where
  visit : Sigil.Visit
  attempt : Nat
  deriving DecidableEq

@[coder_level 0] inductive Reply where
  | busy (ms : Nat)
  | ok (r : Session.Receipt)

@[coder_level 1] def Fits : Reply → Prop
  | .busy _ => True
  | .ok r => r.cacheMeasured = true ∧ r.amount.isSome = true

@[coder_level 0] abbrev Event := Port.Event Key Reply
@[coder_level 1] structure State where
  live : Session.State
  delays : List Nat := []
  io : Port.State Key Reply := {}

variable (q : Request)

@[coder_level 3] def Opened := Reachable (Session.machine q.cfg) q.before ∧
  Session.step q.cfg q.before (.send q.visit) = some q.waiting

@[coder_level 1] def start : State := {live := q.waiting}

-- Replay only the delays of actually consumed 503s. No stream retry,
-- WebSocket fallback or reconnect. The empty list permits the first try.
@[coder_level 2] def room (ds : List Nat) :=
  (Retry.run .server q.retries 0 q.cap 0 0 0 ds).2

@[coder_level 2] theorem budget (ds : List Nat) : room q ds = true ↔
    ds.length ≤ q.retries ∧ ∀ n ∈ q.cap, ds.sum ≤ n := by
  have aux (batch spent : Nat) (bounded : batch ≤ q.retries)
      (fits : ∀ n ∈ q.cap, spent ≤ n) :
      (Retry.run .server q.retries 0 q.cap batch 0 spent ds).2 = true ↔
      batch + ds.length ≤ q.retries ∧ ∀ n ∈ q.cap, spent + ds.sum ≤ n := by
    induction ds generalizing batch spent with
    | nil => simp [Retry.run,bounded]; exact fits
    | cons d ds ih =>
      by_cases wait : ∀ n ∈ q.cap, spent + d ≤ n
      · have ok : Retry.fits q.cap spent d = true := by
          cases h : q.cap <;> simp [Retry.fits,h] at wait ⊢ <;> assumption
        by_cases can : batch < q.retries
        · simp only [Retry.run,ok,can,decide_true,Bool.not_true,Bool.false_eq_true,↓reduceIte]
          change (Retry.run .server q.retries 0 q.cap (batch+1) 0 (spent+d) ds).2 = true ↔ _
          rw [ih _ _ can wait]
          simp [Nat.add_assoc,Nat.add_comm 1]
        · have no : ¬ batch + (d :: ds).length ≤ q.retries := by simp; omega
          simp only [Retry.run,ok,can,decide_false,Bool.not_true,Bool.false_eq_true,↓reduceIte,no,false_and]
          change false = true ↔ False; simp
      · have bad : Retry.fits q.cap spent d = false := by
          cases h : q.cap <;> simp [Retry.fits,h] at wait ⊢ <;> assumption
        have no : ¬ ∀ n ∈ q.cap, spent + (d :: ds).sum ≤ n := by
          intro h; apply wait; intro n mem; have := h n mem; simp at this; omega
        simp only [Retry.run,bad,no]; simp
  simpa [room] using aux 0 0 (Nat.zero_le _) (by simp)

@[coder_level 1] def delay : Event → Option Nat
  | .consume _ (.busy d) => some d
  | _ => none

@[coder_level 1] def localEvent : Event → Option Session.Event
  | .consume k (.ok r) => some (.post k.visit r)
  | _ => none

-- Only the producer classifies the reply. Launch and consumption must
-- recover their rights from previous steps, not an assumed certificate.
@[coder_level 2] def check (s : State) : Event → Prop
  | .issue k => s.live.pending = true ∧ k.visit = Session.fresh q.cfg s.live ∧
      k.attempt = s.io.issued + 1 ∧ room q s.delays = true
  | .produce _ r => Fits r
  | _ => True

@[coder_level 3] def Step (s : State) (e : Event) (t : State) :=
  check q s e ∧ Port.Step s.io e t.io ∧
  Coupled.Move (Session.machine q.cfg) s.live (localEvent e) t.live ∧
  t.delays = s.delays ++ (delay e).toList

@[coder_level 2] def Right (s : State) (k : Key) :=
  s.live = q.waiting ∧ k.visit = q.visit ∧ k.attempt = s.io.retired + 1 ∧ room q s.delays = true

@[coder_level 1] def Classified : Port.Phase Reply → Prop
  | .answered r => Fits r
  | _ => True

@[coder_invariant, coder_level 3] structure Valid (s : State) : Prop where
  opened : Opened q
  reach : Reachable (Session.machine q.cfg) s.live
  channel : Port.Valid s.io
  clock : s.io.retired = s.delays.length + (!s.live.pending).toNat
  frozen : s.live.pending = true → s.live = q.waiting
  slot : ∀ k f, s.io.slot = some (k,f) → Right q s k ∧ Classified f

@[coder_level 3] def Authority (s : State) (k : Key) :=
  Session.Permit q.cfg q.before (.send k.visit) ∧ s.live.pending = true ∧
  s.live.tickets.used.head? = some k.visit ∧ k.attempt = s.delays.length + 1 ∧
  s.delays.length ≤ q.retries ∧ ∀ n ∈ q.cap, s.delays.sum ≤ n

@[coder_level 3] def Allowed (s : State) (e : Event) :=
  Port.Allowed s.io e ∧ Coupled.Granted (Session.machine q.cfg) s.live (localEvent e) ∧
  match e with
  | .reject .. => True
  | .issue k | .launch k => Authority q s k
  | .produce k r | .enqueue k r | .consume k r => Authority q s k ∧ Fits r

@[coder_level 3] def system : Machine State Event :=
  ⟨fun s => Opened q ∧ s = start q,Step q,Valid q,Allowed q⟩

variable {s t u : State} {e : Event} {k : Key} {es fs : List Event}

@[coder_level 3] theorem admission (h : Opened q) :
    Session.Permit q.cfg q.before (.send q.visit) ∧ q.waiting.pending = true ∧
    Session.fresh q.cfg q.waiting = q.visit ∧ q.waiting.tickets.used.head? = some q.visit ∧
    q.waiting.bill = q.before.bill := by
  have edge : (Session.machine q.cfg).step q.before (.send q.visit) q.waiting := h.2
  have valid := ((Session.safe q.cfg).reachable (.next h.1 edge)).2.2
  obtain ⟨id,l,_,eq⟩ := Session.sent q.cfg h.2
  have on : q.waiting.pending = true := by rw [eq]; rfl
  have same : Session.fresh q.cfg q.waiting = q.visit := by rw [eq,id]; rfl
  exact ⟨(Session.safe q.cfg).dispatch h.1 edge,on,same,by rw [← same]; exact valid.2.2.2 on,
    by rw [eq]; rfl⟩

@[coder_level 3] theorem authorized (v : Valid q s) (h : Right q s k) : Authority q s k := by
  obtain ⟨permit,on,_,head,_⟩ := admission q v.opened
  have clock := v.clock
  rw [h.1,on] at clock
  rw [Authority,h.1,h.2.1,h.2.2.1,clock]
  exact ⟨permit,on,head,rfl,(budget q _).mp h.2.2.2⟩

@[coder_level 3] theorem safe : Safe (system q) := by
  constructor
  · rintro s ⟨h,rfl⟩
    have on := (admission q h).2.1
    exact ⟨h,.next h.1 (show (Session.machine q.cfg).step q.before (.send q.visit) q.waiting from h.2),
      PortHistory.empty,by simp [start,on],fun _ => rfl,by simp [start]⟩
  intro s e t v h
  change Valid q s at v
  change Step q s e t at h
  have port := Port.safe.transition _ _ _ v.channel h.2.1
  have localOK := Coupled.granted (Session.safe q.cfg) ((Session.safe q.cfg).reachable v.reach) h.2.2.1
  have live : Reachable (Session.machine q.cfg) t.live := by
    have edge := h.2.2.1
    cases ev : localEvent e with
    | none => rw [ev] at edge; change t.live = s.live at edge; rw [edge]; exact v.reach
    | some a => rw [ev] at edge; exact .next v.reach (e := a) edge
  have opened := v.opened
  have old := v.clock
  have frozen := v.frozen
  have on := (admission q opened).2.1
  have slot := v.slot
  change Allowed q s e ∧ Valid q t
  obtain ⟨l,ds,i⟩ := s
  obtain ⟨m,fs,j⟩ := t
  obtain ⟨guarded,channel,move,waits⟩ := h
  change Port.Step i e j at channel
  change fs = ds ++ (delay e).toList at waits
  subst fs
  refine ⟨⟨port.1,localOK,?_⟩,opened,live,port.2,?_,?_,?_⟩
  · cases channel with
    | @issue key free =>
      obtain ⟨pend,id,idx,roomOK⟩ := guarded
      have eq := frozen pend
      have count := v.channel.1
      change i.issued = i.retired + i.slot.isSome.toNat at count
      rw [free] at count
      exact authorized q v (k := key) ⟨eq,id.trans (by rw [eq]; exact (admission q opened).2.2.1),
        idx.trans (congrArg Nat.succ count),roomOK⟩
    | launch phase => exact authorized q v (slot _ _ phase).1
    | produce phase => exact ⟨authorized q v (slot _ _ phase).1,guarded⟩
    | enqueue phase _ => exact ⟨authorized q v (slot _ _ phase).1,(slot _ _ phase).2⟩
    | consume mail =>
      have active := slot _ _ (v.channel.2 _ _ mail)
      exact ⟨authorized q v active.1,active.2⟩
    | reject => trivial
  · cases channel with
    | @consume key r mail =>
      have auth := authorized q v (slot _ _ (v.channel.2 _ _ mail)).1
      have pend : l.pending = true := auth.2.1
      change i.retired = ds.length + (!l.pending).toNat at old
      cases r with
      | busy d =>
        change m = l at move
        simp [delay,move,pend,old]
      | ok r =>
        change Session.step q.cfg l (.post key.visit r) = some m at move
        simp [Session.step] at move
        rw [← move.2]
        simp [delay,Session.posted,old,pend]
    | _ => change m = l at move; subst m; simpa [delay] using old
  · cases channel with
    | @consume key r mail =>
      cases r with
      | busy => change m = l at move; subst m; exact frozen
      | ok r =>
        change Session.step q.cfg l (.post key.visit r) = some m at move
        simp [Session.step] at move
        rw [← move.2]; simp [Session.posted]
    | _ => change m = l at move; subst m; exact frozen
  · cases channel with
    | @issue key free =>
      change m = l at move; subst m
      obtain ⟨pend,id,idx,roomOK⟩ := guarded
      have eq := frozen pend
      have count : i.issued = i.retired + i.slot.isSome.toNat := v.channel.1
      rw [free] at count
      intro k f h
      cases h
      exact ⟨⟨eq,id.trans (by rw [eq]; exact (admission q opened).2.2.1),
        idx.trans (congrArg Nat.succ count),by simpa [delay] using roomOK⟩,trivial⟩
    | launch phase =>
      change m = l at move; subst m
      intro k f h; cases h
      exact ⟨by simpa [Right,delay] using (slot _ _ phase).1,trivial⟩
    | produce phase =>
      change m = l at move; subst m
      intro k f h; cases h
      exact ⟨by simpa [Right,delay] using (slot _ _ phase).1,guarded⟩
    | enqueue _ _ | reject _ =>
      change m = l at move; subst m
      intro k f h; simpa [Right,delay] using slot k f h
    | consume => intro k f h; contradiction

@[coder_level 2] abbrev Trace := Execution (system q) (fun e => [e])

@[coder_level 2] def channel : Projection (system q) (Port.system Key Reply) :=
  ⟨State.io,some,fun _ h => by rw [h.2]; rfl,fun _ _ _ h => h.2.1⟩

@[coder_level 3] theorem project (h : Trace q s es t) :
    PortHistory.Trace s.io es t.io ∧ t.delays = s.delays ++ es.filterMap delay ∧
    Execution (Session.machine q.cfg) (fun e => [e]) s.live (es.filterMap localEvent) t.live := by
  induction h with
  | nil => exact ⟨.nil,by simp,.nil⟩
  | @cons x a y fs z step _ ih =>
    obtain ⟨portRun,ds,front⟩ := ih
    obtain ⟨_,ch,act,added⟩ := step
    refine ⟨.cons ch portRun,?_,?_⟩
    · rw [ds,added]; cases g : delay a <;> simp [g]
    · cases g : localEvent a with
      | none =>
        rw [g] at act; change y.live = x.live at act
        simpa [List.filterMap_cons,g,act] using front
      | some e =>
        rw [g] at act
        simpa [List.filterMap_cons,g] using (Execution.cons (e := e) act front)

@[coder_level 2] theorem split (h : Trace q s (es ++ fs) t) :
    ∃ u, Trace q s es u ∧ Trace q u fs t := by
  induction es generalizing s with
  | nil => exact ⟨s,.nil,h⟩
  | cons e es ih =>
    cases h with
    | cons step rest =>
      obtain ⟨u,left,right⟩ := ih rest
      exact ⟨u,.cons step left,right⟩

-- A terminal operation admits only visibly rejected proposals. A failed
-- retry policy does not erase the still-pending logical obligation.
@[coder_level 3] theorem stopped (v : Valid q s)
    (off : s.live.pending = false ∨ room q s.delays = false) (step : Step q s e t) :
    t = s ∧ ∃ k r, e = .reject k r := by
  have free : s.io.slot = none := by
    cases h : s.io.slot with
    | none => rfl
    | some z =>
      have right := (v.slot _ _ h).1
      have pend := (authorized q v right).2.1
      have yes := right.2.2.2
      rcases off with no|no <;> simp_all
  have allowed := ((safe q).transition _ _ _ v step).1.1
  cases e with
  | issue k =>
    have guard := step.1
    rcases off with no|no
    · exact (Bool.false_ne_true (no.symm.trans guard.1)).elim
    · exact (Bool.false_ne_true (no.symm.trans guard.2.2.2)).elim
  | reject k r =>
    obtain ⟨x,ds,i⟩ := s
    obtain ⟨y,fs,j⟩ := t
    obtain ⟨_,ch,m,d⟩ := step
    change Port.Step i (.reject k r) j at ch
    change y = x at m
    change fs = ds ++ [] at d
    cases ch; subst y; simp only [List.append_nil] at d; subst fs
    exact ⟨rfl,k,r,rfl⟩
  | _ => simp [Port.Allowed,free] at allowed

@[coder_level 3] theorem terminal (v : Valid q s)
    (off : s.live.pending = false ∨ room q s.delays = false) (run : Trace q s es t) :
    t = s ∧ es.filterMap localEvent = [] ∧ es.filter PortHistory.effect = [] := by
  induction run with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons step _ ih =>
    obtain ⟨rfl,k,r,rfl⟩ := stopped q v off step
    exact ih v off

-- Characterize the whole local effect stream, not just its length.
@[coder_level 3] theorem posting (v : Valid q s) (run : Trace q s es t) :
    (es.filterMap localEvent = [] ∧ t.live = s.live) ∨
    ∃ r, Fits (.ok r) ∧ es.filterMap localEvent = [.post q.visit r] ∧ s.live = q.waiting ∧
      t.live = Session.posted q.cfg q.waiting r ∧
      t.live.bill = Accounting.record q.before.bill r.call ∧ t.live.pending = false := by
  induction run with
  | nil => exact .inl ⟨rfl,rfl⟩
  | @cons x a y fs z step rest ih =>
    obtain ⟨allow,ok⟩ := (safe q).transition _ _ _ v step
    have act := step.2.2.1
    cases g : localEvent a with
    | none =>
      rw [g] at act; change y.live = x.live at act
      simpa [List.filterMap_cons,g,act] using ih ok
    | some event =>
      cases a <;> try contradiction
      case consume k r =>
        cases r with
        | busy => contradiction
        | ok r =>
          have info : Authority q x k ∧ Fits (.ok r) := allow.2.2
          have pend := info.1.2.1
          have src := v.frozen pend
          have key : k.visit = q.visit := (v.slot _ _ allow.1.1).1.2.1
          change Session.step q.cfg x.live (.post k.visit r) = some y.live at act
          simp [Session.step] at act
          have done : y.live = Session.posted q.cfg q.waiting r := by rw [← act.2,src]
          have closed : y.live.pending = false := by rw [done]; rfl
          obtain ⟨rfl,no,_⟩ := terminal q ok (.inl closed) rest
          exact .inr ⟨r,info.2,by simp [localEvent,no,key],src,done,
            by rw [done]; simp [Session.posted,(admission q v.opened).2.2.2.2],closed⟩

@[coder_level 3] theorem prefixes (opened : Opened q) (run : Trace q (start q) (es ++ fs) t) :
    ∃ u, Trace q (start q) es u ∧ Trace q u fs t ∧ Valid q u ∧
      PortHistory.Balance {} es u.io ∧ PortHistory.Balance u.io fs t.io ∧
      u.delays = es.filterMap delay ∧ u.live.tickets = q.waiting.tickets ∧
      u.live.bill.calls = q.before.bill.calls + (es.filterMap localEvent).length ∧
      (es.filterMap localEvent).length ≤ 1 ∧
      (∀ k f, u.io.slot = some (k,f) → Authority q u k ∧ Classified f) := by
  obtain ⟨u,left,right⟩ := split q run
  have initial : (system q).init (start q) := ⟨opened,rfl⟩
  have v := (safe q).reachable (left.reachable (.start initial))
  obtain ⟨portRun,ds,_⟩ := project q left
  have keep : u.live.tickets = q.waiting.tickets ∧
      u.live.bill.calls = q.before.bill.calls + (es.filterMap localEvent).length ∧
      (es.filterMap localEvent).length ≤ 1 := by
    rcases posting q ((safe q).initial _ initial) left with ⟨none,eq⟩|⟨r,_,one,_,eq,bill,_⟩
    · simp [none,eq,start,(admission q opened).2.2.2.2]
    · rw [bill,eq,one]; exact ⟨rfl,rfl,Nat.le_refl 1⟩
  exact ⟨u,left,right,v,PortHistory.balance PortHistory.empty portRun,
    PortHistory.balance v.channel (project q right).1,ds,keep.1,keep.2.1,keep.2.2,
    fun k f slot => ⟨authorized q v (v.slot k f slot).1,(v.slot k f slot).2⟩⟩

-- Issue reserves a position; only launch counts as a physical attempt.
@[coder_level 0] def wire : Event → Option Key
  | .launch k => some k
  | _ => none

@[coder_level 1] def launched (i : Port.State Key Reply) := i.retired +
  match i.slot with
  | some (_,.working) | some (_,.answered _) => 1
  | _ => 0

@[coder_level 2] theorem count {i j} (v : Port.Valid i) (h : Port.Step i e j) :
    launched j = launched i + (wire e).toList.length := by
  cases h with
  | consume mail => simp [launched,v.2 _ _ mail,wire]
  | _ => simp_all [launched,wire]

@[coder_level 3] theorem order (v : Valid q s) (run : Trace q s es t) :
    let ks := es.filterMap wire
    ks = (List.range' (launched s.io + 1) ks.length).map (Key.mk q.visit) ∧
    launched t.io = launched s.io + ks.length := by
  induction run with
  | nil => simp
  | @cons x a y fs z step _ ih =>
    obtain ⟨permit,ok⟩ := (safe q).transition _ _ _ v step
    obtain ⟨pattern,num⟩ := ih ok
    have next := count v.channel step.2.1
    cases h : wire a with
    | none =>
      simp [h] at next
      rw [next] at pattern num
      simpa [List.filterMap_cons,h] using And.intro pattern num
    | some k =>
      cases a <;> try contradiction
      case launch j =>
        cases h
        have slot : x.io.slot = some (k,.issued) := permit.1.1
        have right := (v.slot _ _ slot).1
        have exactKey : k = ⟨q.visit,launched x.io + 1⟩ := by
          obtain ⟨_,id,ordinal,_⟩ := right
          rw [launched,slot]; change k = ⟨q.visit,x.io.retired+1⟩; rw [← id,← ordinal]
        change launched y.io = launched x.io + 1 at next
        simp only [List.singleton_append,List.filterMap_cons,wire,List.length_cons,List.range'_succ,List.map_cons]
        rw [next] at pattern num
        exact ⟨by rw [exactKey]; exact congrArg (List.cons _) pattern,by omega⟩

-- At the actual consume cut, recover the earlier producer and the
-- complete unchanged session. No second issue can follow the post.
@[coder_level 3] theorem accepted (opened : Opened q) {r}
    (run : Trace q (start q) (es ++ .consume k (.ok r) :: fs) t) :
    ∃ u, Trace q (start q) es u ∧ u.io.queue = some (k,.ok r) ∧
      u.live = q.waiting ∧ Authority q u k ∧ Fits (.ok r) ∧
      Session.Permit q.cfg u.live (.post k.visit r) ∧
      k.attempt = (es.filterMap wire).length ∧ es.filterMap localEvent = [] ∧
      t.live = Session.posted q.cfg q.waiting r ∧
      t.live.bill = Accounting.record q.before.bill r.call ∧ fs.filter PortHistory.effect = [] ∧
      ∃ past a b c d, es = past ++ .issue k :: (a ++ .launch k :: (b ++
        .produce k (.ok r) :: (c ++ .enqueue k (.ok r) :: d))) ∧
        a.filter PortHistory.effect = [] ∧ b.filter PortHistory.effect = [] ∧
        c.filter PortHistory.effect = [] ∧ d.filter PortHistory.effect = [] := by
  obtain ⟨past,a,b,c,d,eq,_,ha,hb,hc,hd⟩ := PortHistory.provenance (project q run).1
  have init := (safe q).initial _ ⟨opened,rfl⟩
  obtain ⟨u,pre,tail⟩ := split q run
  have before := (safe q).reachable (pre.reachable (.start ⟨opened,rfl⟩))
  cases tail with
  | @cons _ _ next _ _ step rest =>
    obtain ⟨allow,ok⟩ := (safe q).transition _ _ _ before step
    have auth : Authority q u k ∧ Fits (.ok r) := allow.2.2
    have slot := allow.1.1
    have same := before.frozen auth.1.2.1
    have no : es.filterMap localEvent = [] := by
      rcases posting q init pre with h | ⟨_,_,_,_,_,_,off⟩
      · exact h.1
      · exact (Bool.false_ne_true (off.symm.trans auth.1.2.1)).elim
    have ord := (order q init pre).2
    change launched u.io = 0 + (es.filterMap wire).length at ord
    rw [Nat.zero_add,launched,slot] at ord
    have paid : Session.step q.cfg u.live (.post k.visit r) = some next.live := step.2.2.1
    simp [Session.step] at paid
    have result : next.live = Session.posted q.cfg q.waiting r := by rw [← paid.2,same]
    have off : next.live.pending = false := by rw [result]; rfl
    obtain ⟨rfl,_,frozen⟩ := terminal q ok (.inl off) rest
    exact ⟨u,pre,allow.1.2,same,auth.1,auth.2,allow.2.1,
      (before.slot _ _ slot).1.2.2.1.trans ord,no,result,
      by rw [result]; simp [Session.posted,(admission q opened).2.2.2.2],frozen,
      past,a,b,c,d,eq,ha,hb,hc,hd⟩

-- Exhaustion means the last advised delay could not grant another
-- attempt. It is not evidence that the server performed no work.
@[coder_level 3] theorem closed_room (reach : Reachable (system q) s)
    (off : room q s.delays = false) : s.live.pending = true := by
  induction reach with
  | start h => rw [h.2] at off; contradiction
  | @next x a y reach step ih =>
    have v := (safe q).reachable reach
    have permit := (safe q).dispatch reach step
    have ds := step.2.2.2
    have act := step.2.2.1
    cases a with
    | consume k r =>
      have right := (v.slot _ _ permit.1.1).1
      cases r with
      | busy =>
        change y.live = x.live at act
        rw [act]; exact (authorized q v right).2.1
      | ok =>
        simp [delay] at ds
        rw [ds,right.2.2.2] at off; contradiction
    | _ =>
      change y.live = x.live at act
      simp [delay] at ds
      rw [ds] at off; rw [act]; exact ih off

@[coder_level 3] theorem exhausted (opened : Opened q) (run : Trace q (start q) es t)
    (off : room q t.delays = false) :
    t.live = q.waiting ∧ t.live.bill = q.before.bill ∧ es.filterMap localEvent = [] ∧
    t.io.issued = t.io.retired ∧ t.io.retired = t.delays.length ∧
    (q.retries < t.delays.length ∨ ∃ n ∈ q.cap, n < t.delays.sum) ∧
    ∀ fs u, Trace q t fs u → u = t ∧ fs.filterMap localEvent = [] ∧ fs.filter PortHistory.effect = [] := by
  have initial : (system q).init (start q) := ⟨opened,rfl⟩
  have reach := run.reachable (.start initial)
  have v := (safe q).reachable reach
  have pend := closed_room q reach off
  have free : t.io.slot = none := by
    cases h : t.io.slot with
    | none => rfl
    | some z => rw [(v.slot _ _ h).1.2.2.2] at off; contradiction
  have no : es.filterMap localEvent = [] := by
    rcases posting q ((safe q).initial _ initial) run with h|⟨_,_,_,_,_,_,bad⟩
    · exact h.1
    · exact (Bool.false_ne_true (bad.symm.trans pend)).elim
  refine ⟨v.frozen pend,by rw [v.frozen pend,(admission q opened).2.2.2.2],no,
    by simpa [free] using v.channel.1,by simpa [pend] using v.clock,?_,
    fun _ _ later => terminal q v (.inr off) later⟩
  have bound := budget q t.delays
  rw [off] at bound
  simp at bound ⊢
  by_cases h : t.delays.length ≤ q.retries
  · exact Or.inr (bound h)
  · exact Or.inl (Nat.lt_of_not_ge h)

@[coder_level 2] theorem append (left : Trace q s es t) (right : Trace q t fs u) :
    Trace q s (es ++ fs) u := by
  induction left with
  | nil => exact right
  | cons step _ ih => exact .cons step (ih right)

-- Construct the actual producer/queue cut for any admitted next try.
@[coder_level 1] def idle (ds : List Nat) : State :=
  ⟨q.waiting,ds,{issued := ds.length,retired := ds.length}⟩
@[coder_level 0] def key (ds : List Nat) : Key := ⟨q.visit,ds.length+1⟩
@[coder_level 1] def queued (ds : List Nat) (r : Reply) : State :=
  ⟨q.waiting,ds,⟨some (key q ds,.answered r),some (key q ds,r),ds.length+1,ds.length⟩⟩
@[coder_level 0] def stage (k : Key) (r : Reply) : List Event :=
  [.issue k,.launch k,.produce k r,.enqueue k r]

@[coder_level 3] theorem queue (opened : Opened q) {ds : List Nat} (ok : room q ds = true)
    {r} (measured : Fits r) :
    Trace q (idle q ds) (stage (key q ds) r) (queued q ds r) := by
  let k := key q ds
  let a : State := ⟨q.waiting,ds,{slot := some (k,.issued),issued := ds.length+1,retired := ds.length}⟩
  let b : State := {a with io := {a.io with slot := some (k,.working)}}
  let c : State := {b with io := {b.io with slot := some (k,.answered r)}}
  obtain ⟨_,on,id,_⟩ := admission q opened
  have issue : Step q (idle q ds) (.issue k) a :=
    ⟨⟨on,id.symm,rfl,ok⟩,.issue rfl,rfl,by simp [a,delay,idle]⟩
  have launch : Step q a (.launch k) b := ⟨trivial,.launch rfl,rfl,by simp [delay,b]⟩
  have produced : Step q b (.produce k r) c := ⟨measured,.produce rfl,rfl,by simp [delay,c]⟩
  have mail : Step q c (.enqueue k r) (queued q ds r) :=
    ⟨trivial,.enqueue rfl rfl,rfl,by simp [delay,queued,c,b,a]⟩
  exact .cons issue (.cons launch (.cons produced (.cons mail .nil)))

@[coder_level 3] theorem busy (opened : Opened q) {ds : List Nat} (ok : room q ds = true) (d : Nat) :
    Trace q (idle q ds) (PortHistory.cycle (key q ds,Reply.busy d)) (idle q (ds ++ [d])) := by
  have hit : Step q (queued q ds (.busy d)) (.consume (key q ds) (.busy d)) (idle q (ds ++ [d])) := by
    refine ⟨trivial,?_,rfl,rfl⟩
    simp only [idle,queued,List.length_append,List.length_singleton]
    exact Port.Step.consume rfl
  exact append q (queue q opened ok (r := .busy d) trivial) (.cons hit .nil)

@[coder_level 1] def done (ds : List Nat) (r : Session.Receipt) : State :=
  ⟨Session.posted q.cfg q.waiting r,ds,{issued := ds.length+1,retired := ds.length+1}⟩

@[coder_level 3] theorem success (opened : Opened q) {ds : List Nat} (ok : room q ds = true)
    {r : Session.Receipt} (m : Fits (.ok r)) :
    Trace q (idle q ds) (PortHistory.cycle (key q ds,Reply.ok r)) (done q ds r) := by
  obtain ⟨_,on,id,_⟩ := admission q opened
  have post : Session.step q.cfg q.waiting (.post q.visit r) = some (Session.posted q.cfg q.waiting r) := by
    simp [Session.step,on,id]
  have hit : Step q (queued q ds (.ok r)) (.consume (key q ds) (.ok r)) (done q ds r) :=
    ⟨trivial,.consume rfl,post,by simp [delay,done,queued]⟩
  exact append q (queue q opened ok m) (.cons hit .nil)

-- Select any actual launch in a larger trace. Before the external
-- effect the pending visit still owns the ticket and all earlier
-- consumptions are explicit 503s, not successful replies or lost mail.
@[coder_level 3] theorem launch_at (opened : Opened q)
    (run : Trace q (start q) (es ++ .launch k :: fs) t) :
    ∃ u v, Trace q (start q) es u ∧ Step q u (.launch k) v ∧ Trace q v fs t ∧
      u.live = q.waiting ∧ u.io.slot = some (k,.issued) ∧ Authority q u k ∧
      k.attempt = (es.filterMap wire).length + 1 ∧
      u.delays = es.filterMap delay ∧ room q (es.filterMap delay) = true ∧
      es.filterMap localEvent = [] ∧
      ∀ j r, .consume j r ∈ es → ∃ ms, r = .busy ms := by
  obtain ⟨u,pre,tail,valid,_,_,ds,_,_,_,_⟩ := prefixes q opened run
  cases tail with
  | @cons _ _ v _ _ hit rest =>
    have slot := ((safe q).transition _ _ _ valid hit).1.1.1
    have right := (valid.slot _ _ slot).1
    have init : (system q).init (start q) := ⟨opened,rfl⟩
    have first := (safe q).initial _ init
    have n := (order q first pre).2
    change launched u.io = 0 + (es.filterMap wire).length at n
    rw [Nat.zero_add,launched,slot] at n
    have no : es.filterMap localEvent = [] := by
      rcases posting q first pre with h|⟨_,_,_,_,_,_,bad⟩
      · exact h.1
      · exact (Bool.false_ne_true (bad.symm.trans (authorized q valid right).2.1)).elim
    refine ⟨u,v,pre,hit,rest,right.1,slot,authorized q valid right,
      right.2.2.1.trans (congrArg Nat.succ n),ds,ds ▸ right.2.2.2,no,?_⟩
    intro j r mem
    cases r with
    | busy d => exact ⟨d,rfl⟩
    | ok r =>
      have bad : Session.Event.post j.visit r ∈ es.filterMap localEvent :=
        List.mem_filterMap.mpr ⟨_,mem,rfl⟩
      rw [no] at bad; contradiction

-- Any sequence whose total advice and count fit admits a constructive
-- execution ending at the next issue boundary. The trace is not assumed.
@[coder_level 3] theorem retries (opened : Opened q) (ds : List Nat) (ok : room q ds = true) :
    ∃ es, Trace q (start q) es (idle q ds) ∧ es.filterMap delay = ds ∧
      (es.filterMap wire).length = ds.length ∧ es.filterMap localEvent = [] := by
  suffices make : ∃ es, Trace q (start q) es (idle q ds) by
    obtain ⟨es,run⟩ := make
    have init := (safe q).initial _ ⟨opened,rfl⟩
    have num := (order q init run).2
    have wait := (project q run).2.1
    refine ⟨es,run,wait.symm,by simpa [launched,start,idle] using num.symm,?_⟩
    rcases posting q init run with h|⟨_,_,_,_,_,_,bad⟩
    · exact h.1
    · exact (Bool.false_ne_true (bad.symm.trans (admission q opened).2.1)).elim
  generalize h : ds.reverse = rev at *
  have eq := congrArg List.reverse h
  rw [List.reverse_reverse] at eq
  subst ds; clear h
  induction rev with
  | nil => exact ⟨[],.nil⟩
  | cons d rev ih =>
    rw [List.reverse_cons] at ok ⊢
    obtain ⟨count,wait⟩ := (budget q _).mp ok
    have prior : room q rev.reverse = true := by
      apply (budget q _).mpr
      simp only [List.length_append,List.length_singleton] at count
      refine ⟨by omega,fun n mem => ?_⟩
      have cap := wait n mem
      rw [List.sum_append] at cap
      omega
    obtain ⟨_,prefixRun⟩ := ih prior
    exact ⟨_,append q prefixRun (busy q opened prior d)⟩

namespace Controls

@[coder_level 1] def request : Request :=
  let c : Session.Config := ⟨17,53,8,none,4,none⟩
  let s := Session.initial c
  let id := Session.fresh c s
  ⟨c,s,id,Session.dispatched s ⟨3,[id]⟩,1,some 8⟩

@[coder_level 1] def answer : Session.Receipt :=
  {counts := some ⟨100,80,5,0⟩, output := some 7, charge := none, update := .progress}

@[coder_level 3] theorem opened : Opened request :=
  ⟨.start ⟨rfl,by simp [Session.Admissible,request]⟩,rfl⟩

@[coder_level 4] theorem witness :
    let q := request
    let a := key q []
    let b := key q [8]
    let first := PortHistory.cycle (a,Reply.busy 8)
    let accepted := first ++ PortHistory.cycle (b,Reply.ok answer)
    let last := queued q [8] (.ok answer)
    Trace q (start q) accepted (done q [8] answer) ∧
    accepted.filterMap wire = [a,b] ∧ a.visit = b.visit ∧ a.attempt = 1 ∧ b.attempt = 2 ∧
    accepted.filterMap localEvent = [.post q.visit answer] ∧
    (done q [8] answer).live.bill.calls = 1 ∧ (done q [8] answer).live.tickets.left = 3 ∧
    Trace q (start q) (first ++ stage b (.ok answer)) last ∧
    Step q last (.reject a (.ok answer)) last ∧
    (∀ s, ¬ Step q last (.consume a (.ok answer)) s) ∧
    (∀ s, ¬ Step q last (.consume b (.busy 0)) s) ∧
    Trace q (start q) (first ++ PortHistory.cycle (b,Reply.busy 0)) (idle q [8,0]) ∧
    room q [8,0] = false ∧ (idle q [8,0]).live.bill.calls = 0 ∧
    Trace q (start q) (PortHistory.cycle (a,Reply.busy 9)) (idle q [9]) ∧
    room q [9] = false ∧ (∀ k u, ¬ Step q (idle q [9]) (.issue k) u) := by
  intro q a b first accepted last
  have initial : Trace q (start q) first (idle q [8]) := busy q opened (ds := []) rfl 8
  have m : Fits (.ok answer) := ⟨rfl,rfl⟩
  have past : last.io.queue ≠ some (a,.ok answer) := by
    intro eq
    have bad : 2 = (1 : Nat) := congrArg Key.attempt (Prod.mk.inj (Option.some.inj eq)).1
    contradiction
  have reject : Step q last (.reject a (.ok answer)) last := ⟨trivial,.reject past,rfl,rfl⟩
  have valid := (safe q).reachable ((append q initial (queue q opened rfl m)).reachable (.start ⟨opened,rfl⟩))
  refine ⟨append q initial (success q opened rfl m),rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    append q initial (queue q opened rfl m),reject,?_,?_,append q initial (busy q opened rfl 0),
    rfl,rfl,busy q opened (ds := []) rfl 9,rfl,?_⟩
  · intro s h; exact past (((safe q).transition _ _ _ valid h).1.1.2)
  · intro s h
    have impossible : some (b,Reply.ok answer) = some (b,Reply.busy 0) :=
      ((safe q).transition _ _ _ valid h).1.1.2
    cases (Prod.mk.inj (Option.some.inj impossible)).2
  · intro k u h; exact Bool.false_ne_true h.1.2.2.2

end Controls
end Coder.System.ResponsesPort

namespace Coder.System.ResponsesPort.Controls

-- Even both child steps and their permissions do not imply parent permission.
@[coder_level 3] theorem independent :
    let s := idle request [9]
    let k := key request [9]
    let e : Event := .issue k
    Reachable (system request) s ∧
    (∃ i, Port.Step s.io e i) ∧ Port.Allowed s.io e ∧
    Coupled.Move (Session.machine request.cfg) s.live (localEvent e) s.live ∧
    Coupled.Granted (Session.machine request.cfg) s.live (localEvent e) ∧
    ¬ Allowed request s e ∧ ∀ t, ¬ Step request s e t := by
  intro s k e
  have reach := (busy request opened (ds := []) rfl 9).reachable
    (show Reachable (system request) (idle request []) from .start ⟨opened,rfl⟩)
  refine ⟨reach,⟨_,.issue rfl⟩,⟨rfl,rfl⟩,rfl,trivial,?_,?_⟩
  · intro allow
    have a : Authority request s k := allow.2.2
    have bad : 9 ≤ (8 : Nat) := a.2.2.2.2.2 8 rfl
    contradiction
  · intro t step; exact Bool.false_ne_true step.1.2.2.2

end Coder.System.ResponsesPort.Controls
