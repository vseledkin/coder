import Coder.System.ResponseInputs
import Coder.System.ResponsesBook

/-! One submitted session, arbitrarily many ordinary Responses requests.
Only the arm, port and retry window restart. Keep the full labels: erasure
is a projection of an actual run, never a validator of proposed polls. -/
namespace Coder.System.ResponseSeries
open ResponseInputs (Event live signal transport front)
open PendingInputs (latched)

@[coder_level 1] structure Block where
  visit : Sigil.Visit
  events : List Event

@[coder_level 1] def erase (b : Block) : ResponsesBook.Block :=
  ⟨b.visit,b.events.filterMap transport⟩
@[coder_level 1] def word (b : Block) := Session.Event.send b.visit :: b.events.filterMap front
@[coder_level 0] def samples (b : Block) := b.events.filterMap signal

-- Deliberately no hypotheses about payment, cleanliness or the next grant.
@[coder_level 3] inductive Run (c : Session.Config) : Session.State → List Block → Session.State → Prop
  | nil {s} : Run c s [] s
  | cons {s v w n cap es z bs t} : Session.step c s (.send v) = some w →
      ResponseInputs.Trace ⟨c,s,v,w,n,cap⟩ (ResponseInputs.start ⟨c,s,v,w,n,cap⟩) es z →
      Run c (live z) bs t → Run c s (⟨v,es⟩ :: bs) t

variable {c : Session.Config} {s t : Session.State} {bs pre post : List Block}

@[coder_level 3] theorem project (run : Run c s bs t) : VisitBook.Trace c s (bs.flatMap word) t := by
  have join {a b d : Session.State} {xs ys} (x : VisitBook.Trace c a xs b)
      (y : VisitBook.Trace c b ys d) : VisitBook.Trace c a (xs ++ ys) d := by
    induction x with
    | nil => exact y
    | cons hit _ ih => exact .cons hit (ih y)
  induction run with
  | nil => exact .nil
  | @cons s v w n cap es z bs t send trace _ ih =>
    have actual := (ResponseInputs.project _ trace).2.2.2
    have src : live (ResponseInputs.start ⟨c,s,v,w,n,cap⟩) = w := by
      simp [live,ResponseInputs.start,ResponsesPort.start,latched]
    rw [src] at actual
    exact .cons (e := .send v) (t := w) send (join actual ih)

@[coder_level 2] theorem split (run : Run c s (pre ++ post) t) :
    ∃ u, Run c s pre u ∧ Run c u post t := by
  induction pre generalizing s with
  | nil => exact ⟨s,.nil,run⟩
  | cons b pre ih =>
    cases run with
    | cons send path tail =>
      obtain ⟨u,left,right⟩ := ih tail
      exact ⟨u,.cons send path left,right⟩

@[coder_level 3] theorem ready (run : Run c s bs t) (nonempty : bs ≠ []) :
    s.pending = false ∧ s.queued = false ∧ s.cancelled = false := by
  cases run with
  | nil => contradiction
  | cons send _ _ =>
    obtain ⟨_,l,h,_⟩ := Session.sent c send
    obtain ⟨_,_,idle,_,_,_,free,ok,_⟩ := (Session.ticket_spec c _ l h).1
    exact ⟨idle,free,ok⟩

@[coder_level 1] theorem clear {xs : List PendingInputs.Input}
    (queue : (latched s xs).queued = false) (cancel : (latched s xs).cancelled = false) : xs = [] := by
  cases xs with
  | nil => rfl
  | cons x xs => cases x <;> simp [latched] at queue cancel

-- If there is a successor it *already* started from the erased endpoint.
-- Thus even a sampled final block reduces without inventing a restart.
@[coder_level 3] theorem reduce (run : Run c s bs t) :
    ∃ u, ResponsesBook.Run c s (bs.map erase) u ∧ t = latched u (bs.flatMap samples) := by
  induction run with
  | nil => exact ⟨_,.nil,by simp [latched]⟩
  | @cons s v w n cap es z bs t send path tail ih =>
    obtain ⟨tr,_,inputs,_⟩ := ResponseInputs.project _ path
    have eq : z.inputs = es.filterMap signal := inputs
    by_cases more : bs = []
    · subst bs; cases tail
      exact ⟨z.base.live,.cons send tr .nil,by simp [samples,live,eq]⟩
    obtain ⟨_,queue,cancel⟩ := ready tail more
    have none : z.inputs = [] := clear queue cancel
    obtain ⟨u,rest,last⟩ := ih
    have same : live z = z.base.live := by simp [live,none,latched]
    rw [same] at rest
    exact ⟨u,.cons send tr rest,by simpa [samples,← eq,none] using last⟩

@[coder_level 3] theorem blocked (run : Run c s bs t) (observed : bs.flatMap samples ≠ []) :
    Session.ticket c t = none ∧ (∀ j, Session.step c t (.send j) = none) ∧
    ∀ {more u}, Run c t more u → more = [] ∧ u = t := by
  obtain ⟨u,_,rfl⟩ := reduce run
  have veto : (latched u (bs.flatMap samples)).queued = true ∨
      (latched u (bs.flatMap samples)).cancelled = true := by
    cases h : bs.flatMap samples with
    | nil => exact (observed h).elim
    | cons x xs => cases x <;> simp [latched]
  have no := Session.blocked c (latched u (bs.flatMap samples)) (by grind)
  refine ⟨no,fun j => by simp [Session.step,no],?_⟩
  intro more z tail
  cases tail with
  | nil => exact ⟨rfl,rfl⟩
  | cons send _ _ => simp [Session.step,no] at send

-- No erased nonempty run can end with either inhibitor set.
@[coder_level 3] theorem exact_iff (run : Run c s bs t) :
    ResponsesBook.Run c s (bs.map erase) t ↔ bs.flatMap samples = [] := by
  obtain ⟨u,shadow,eq⟩ := reduce run
  constructor
  · intro same
    have clean {a b : Session.State} {xs} (h : ResponsesBook.Run c a xs b) (ne : xs ≠ []) :
        b.queued = false ∧ b.cancelled = false := by
      induction h with
      | nil => contradiction
      | @cons a v w n cap es z rest b send path tail ih =>
        by_cases next : rest = []
        · subst rest; cases tail
          obtain ⟨_,l,grant,rfl⟩ := Session.sent c send
          obtain ⟨_,_,_,_,_,_,free,on,_⟩ := (Session.ticket_spec c _ l grant).1
          have frame {q : ResponsesPort.Request} {x y : ResponsesPort.State} {as}
              (p : ResponsesPort.Trace q x as y) :
              y.live.queued = x.live.queued ∧ y.live.cancelled = x.live.cancelled := by
            induction p with
            | nil => exact ⟨rfl,rfl⟩
            | @cons x label y _ _ hit _ ih =>
              rw [ih.1,ih.2]
              have move := hit.2.2.1
              cases label with
              | consume k r =>
                cases r with
                | ok u =>
                  change Session.step q.cfg x.live (.post k.visit u) = some y.live at move
                  simp [Session.step] at move; rw [← move.2]; exact ⟨rfl,rfl⟩
                | busy => change y.live = x.live at move; rw [move]; exact ⟨rfl,rfl⟩
              | _ => change y.live = x.live at move; rw [move]; exact ⟨rfl,rfl⟩
          obtain ⟨q,k⟩ := frame path
          exact ⟨q.trans free,k.trans on⟩
        · exact ih next
    cases bs with
    | nil => rfl
    | cons b bs =>
      have ok := clean same (by simp)
      rw [eq] at ok
      exact clear ok.1 ok.2
  · intro no; simp [no,latched] at eq; rwa [eq]

-- Derive ordered financial facts from the existing book; erasure never
-- substitutes its clean endpoint for the actual live successor.
@[coder_level 1] def payments (bs : List Block) :=
  ((bs.map erase).flatMap ResponsesBook.Block.wire).filterMap ResponsesBook.paid

-- Readings agree as lists of (visit,receipt) pairs, not merely after
-- accounting. Samples and polls do not manufacture ledger operations.
@[coder_level 1] theorem readings (bs : List Block) :
    (bs.flatMap word).filterMap VisitBook.issue = bs.map Block.visit ∧
    (bs.flatMap word).filterMap VisitBook.payment = payments bs := by
  have ignore {α : Type} (f : Session.Event → Option α) (enq : f .enqueue = none)
      (cancel : f .cancel = none) : (bs.flatMap word).filterMap f =
      ((bs.map erase).flatMap ResponsesBook.localWord).filterMap f := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      have drop : (b.events.filterMap front).filterMap f =
          ((b.events.filterMap transport).filterMap ResponsesPort.localEvent).filterMap f := by
        simp only [List.filterMap_filterMap]
        congr 1
        funext e
        cases e with
        | sample x => cases x <;> first | exact enq | exact cancel
        | _ => rfl
      simp only [List.flatMap_cons,List.map_cons,List.filterMap_append,ih,word,
        ResponsesBook.localWord,erase,List.filterMap_cons,drop]
  rw [ignore VisitBook.issue rfl rfl,ignore VisitBook.payment rfl rfl]
  obtain ⟨a,b⟩ := ResponsesBook.readings (bs.map erase)
  rw [List.map_map] at a
  exact ⟨a,b⟩

@[coder_level 3] theorem history (reach : Reachable (Session.machine c) s) (run : Run c s bs t) :
    VisitBook.Balance c s (bs.flatMap word) t ∧
    VisitBook.due c s ++ bs.map Block.visit = (payments bs).map Prod.fst ++ VisitBook.due c t ∧
    ((payments bs).map Prod.fst ++ VisitBook.due c t).Nodup ∧
    t.tickets.used.reverse = s.tickets.used.reverse ++ bs.map Block.visit ∧
    t.bill = ((payments bs).map fun p => p.2.call).foldl Accounting.record s.bill ∧
    t.goal.used = s.goal.used + ((payments bs).map fun p => p.2.amount.getD 0).sum ∧
    Session.Balanced t ∧
    (Session.spent t ≠ none ↔ s.bill.priced = true ∧ ∀ p ∈ payments bs, p.2.charge ≠ none) := by
  have path := project run
  have balance := VisitBook.history reach path
  obtain ⟨once,meter⟩ := VisitBook.unique reach path
  have known := VisitBook.complete reach path
  obtain ⟨order,tickets,bill,units⟩ := balance
  simp only [(readings bs).1,(readings bs).2] at order tickets bill units once known
  exact ⟨VisitBook.history reach path,order,once,tickets,bill,units,meter,known⟩

-- Every proper prefix must end paid and free of signals. Count visits
-- from the actual ticket ledger, not from attempts or assumed serials.
@[coder_level 3] theorem cut (reach : Reachable (Session.machine c) s)
    (run : Run c s (pre ++ post) t) (more : post ≠ []) :
    ∃ u, Run c s pre u ∧ Run c u post t ∧ Reachable (Session.machine c) u ∧
      pre.flatMap samples = [] ∧ ResponsesBook.Run c s (pre.map erase) u ∧
      u.pending = false ∧ u.bill.calls = s.bill.calls + pre.length ∧
      (payments pre).map Prod.fst = pre.map Block.visit := by
  obtain ⟨u,left,right⟩ := split run
  have next := (project left).reachable reach
  have clean : pre.flatMap samples = [] := by
    obtain ⟨_,_,eq⟩ := reduce left
    obtain ⟨_,free,off⟩ := ready right more
    rw [eq] at free off
    exact clear free off
  have idle := (ready right more).1
  have initial := (ready run (by simp [more])).1
  obtain ⟨_,order,_,tickets,_⟩ := history reach left
  have h := congrArg List.length tickets
  have old := ((Session.safe c).reachable reach).2.2.2.1
  have now := ((Session.safe c).reachable next).2.2.2.1
  simp [VisitBook.due,initial,idle] at order
  simp [old,now,idle,initial] at h
  exact ⟨u,left,right,next,clean,(exact_iff left).mpr clean,idle,h,order.symm⟩

variable {v : Sigil.Visit} {es fs : List Event} {k : ResponsesPort.Key}

@[coder_level 3] theorem locate (reach : Reachable (Session.machine c) s)
    (run : Run c s (pre ++ ⟨v,es⟩ :: post) t) :
    v = Session.key c (s.bill.calls + pre.length + 1) ∧ v ∉ pre.map Block.visit ∧
    ∃ a w n cap z, Run c s pre a ∧ ResponsesPort.Opened ⟨c,a,v,w,n,cap⟩ ∧
      ResponseInputs.Trace ⟨c,a,v,w,n,cap⟩ (ResponseInputs.start ⟨c,a,v,w,n,cap⟩) es z ∧
      Run c (live z) post t := by
  obtain ⟨a,left,right,before,_,_,_,calls,_⟩ := cut reach run (by simp)
  cases right with
  | @cons _ _ w n cap _ z _ _ send path tail =>
    have fresh := (Session.sent c send).1
    have unused := ((Session.safe c).dispatch before
      (show (Session.machine c).step a (.send v) w from send)).2.1
    have tickets := (history reach left).2.2.2.1
    refine ⟨by rw [fresh,Session.fresh,calls],?_,a,w,n,cap,z,left,⟨before,send⟩,path,tail⟩
    intro mem
    apply unused
    rw [← List.mem_reverse,tickets]
    exact List.mem_append_right _ mem

-- The poll arming this specific launch must occur inside this very block;
-- neither a previous request nor the previous attempt can supply it.
@[coder_level 3] theorem at_launch (reach : Reachable (Session.machine c) s)
    (run : Run c s (pre ++ ⟨v,es ++ .op (.launch k) :: fs⟩ :: post) t) :
    k.visit = v ∧ v = Session.key c (s.bill.calls + pre.length + 1) ∧
    k.visit ∉ pre.map Block.visit ∧
    k.attempt = ((es.filterMap transport).filterMap ResponsesPort.wire).length + 1 ∧
    .cancel ∉ es.filterMap signal ∧
    ∃ before gap, es = before ++ .poll k :: gap ∧ ∀ e ∈ gap, e = .sample .enqueue := by
  obtain ⟨id,unused,a,w,n,cap,z,_,op,path,_⟩ := locate reach run
  obtain ⟨_,_,_,_,_,_,_,off,auth,ord,prior,_,_,gap,eq,_,_,_,keep⟩ :=
    ResponseInputs.launch _ op path
  have key : k.visit = v := auth.1.1.trans (Session.sent c op.2).1.symm
  exact ⟨key,id,key.symm ▸ unused,ord,off,prior,gap,eq,keep⟩

@[coder_level 3] theorem at_post {r} (reach : Reachable (Session.machine c) s)
    (run : Run c s (pre ++ ⟨v,es ++ .op (.consume k (.ok r)) :: fs⟩ :: post) t) :
    k.visit = v ∧ v = Session.key c (s.bill.calls + pre.length + 1) ∧
    k.attempt = ((es.filterMap transport).filterMap ResponsesPort.wire).length ∧
    let past := (pre.map erase).flatMap ResponsesBook.Block.wire
    let launches := (past ++ es.filterMap transport).filterMap ResponsesPort.wire
    launches.length = (past.filterMap ResponsesPort.wire).length + k.attempt ∧
    ∃ earlier, launches = earlier ++ [k] := by
  obtain ⟨_,shadow,_⟩ := reduce run
  simp only [List.map_append,List.map_cons,erase,List.filterMap_append,
    List.filterMap_cons,transport] at shadow
  simpa only [List.length_map] using
    ResponsesBook.at_post (pre := pre.map erase) (es := es.filterMap transport) reach shadow

-- A nonfinal block cannot lend its arm or mailbox to the next one.
-- In contrast a final pending prefix need not have drained either.
@[coder_level 3] theorem handoff {q : ResponsesPort.Request} {z : ResponseInputs.State}
    (opened : ResponsesPort.Opened q) (path : ResponseInputs.Trace q (ResponseInputs.start q) es z)
    (suffix : Run q.cfg (live z) post t) (more : post ≠ []) :
    z.inputs = [] ∧ z.arm = none ∧ z.base.io.slot = none ∧ z.base.io.queue = none ∧
    z.base.io.issued = z.base.io.retired ∧
    ∃ r, ResponsesPort.Fits (.ok r) ∧ (es.filterMap transport).filterMap ResponsesPort.localEvent =
      [.post q.visit r] ∧ live z = Session.posted q.cfg q.waiting r := by
  obtain ⟨idle,queue,cancel⟩ := ready suffix more
  have inputs : z.inputs = [] := clear queue cancel
  have ok := (ResponseInputs.safe q).reachable (path.reachable (.start ⟨opened,rfl⟩))
  have free : z.base.io.slot = none := by
    cases h : z.base.io.slot with
    | none => rfl
    | some p =>
      have auth := ResponsesPort.authorized q ok.child (ok.child.slot _ _ h).1
      exact (Bool.false_ne_true (idle.symm.trans auth.2.1)).elim
  have arm : z.arm = none := by
    cases h : z.arm with
    | none => rfl
    | some j => have bad := (ok.grant j h).1; rw [free] at bad; contradiction
  have empty : z.base.io.queue = none := by
    cases h : z.base.io.queue with
    | none => rfl
    | some p => have bad := ok.child.channel.2 _ _ h; rw [free] at bad; contradiction
  refine ⟨inputs,arm,free,empty,by simpa [free] using ok.child.channel.1,?_⟩
  rcases ResponsesPort.posting q ((ResponsesPort.safe q).initial _ ⟨opened,rfl⟩)
      (ResponseInputs.project q path).1 with ⟨_,eq⟩ | ⟨r,fits,one,_,eq,_⟩
  · change z.base.live.pending = false at idle
    rw [eq] at idle
    exact (Bool.false_ne_true (idle.symm.trans (ResponsesPort.admission q opened).2.1)).elim
  · exact ⟨r,fits,one,by simp [live,inputs,latched,eq]⟩

@[coder_level 1] def checked (b : ResponsesBook.Block) : Block :=
  ⟨b.visit,b.wire.flatMap ResponseInputs.checked⟩

-- A right inverse on executions (not recovery of the original poll word).
@[coder_level 3] theorem lift {xs : List ResponsesBook.Block}
    (reach : Reachable (Session.machine c) s) (run : ResponsesBook.Run c s xs t) :
    Run c s (xs.map checked) t ∧ (xs.map checked).map erase = xs ∧
      (xs.map checked).flatMap samples = [] := by
  induction run with
  | nil => exact ⟨.nil,rfl,rfl⟩
  | @cons a v w n cap es z bs t send tr _ ih =>
    let q : ResponsesPort.Request := ⟨c,a,v,w,n,cap⟩
    have init : (ResponsesPort.system q).init (ResponsesPort.start q) := ⟨⟨reach,send⟩,rfl⟩
    have good := ResponsesPort.safe q
    have next := (good.reachable (tr.reachable (.start init))).reach
    obtain ⟨tail,rest,clear⟩ := ih next
    have path := ResponseInputs.lift q (good.initial _ init) tr
    have actual : live ⟨z,[],none⟩ = z.live := by simp [live,latched]
    rw [← actual] at tail
    obtain ⟨same,empty⟩ := ResponseInputs.erase es
    refine ⟨.cons send path tail,?_,?_⟩
    · simp only [List.map_cons,rest]; simp [erase,checked,same]
    · simp only [List.map_cons,List.flatMap_cons,clear]; simp [samples,checked,empty]

-- A clean book can be extended by one arbitrary sampled block, including
-- a pending prefix. No assumed final posting or replacement ledger.
@[coder_level 3] theorem extend {xs : List ResponsesBook.Block} {w n cap z}
    (reach : Reachable (Session.machine c) s) (clean : ResponsesBook.Run c s xs t)
    (send : Session.step c t (.send v) = some w)
    (path : ResponseInputs.Trace ⟨c,t,v,w,n,cap⟩ (ResponseInputs.start ⟨c,t,v,w,n,cap⟩) es z) :
    Run c s (xs.map checked ++ [⟨v,es⟩]) (live z) := by
  have join {a b d : Session.State} {ys zs} (l : Run c a ys b) (r : Run c b zs d) :
      Run c a (ys ++ zs) d := by
    induction l with
    | nil => exact r
    | cons first wire _ ih => exact .cons first wire (ih r)
  exact join (lift reach clean).1 (.cons send path .nil)

-- Removing the positive checks before a launch preserves every erased
-- event and all inputs. Even with arbitrary prior blocks it cannot run.
@[coder_level 3] theorem missing_poll (reach : Reachable (Session.machine c) s)
    (run : Run c s (pre ++ ⟨v,es ++ .op (.launch k) :: fs⟩ :: post) t) :
    ∃ bad : List Event, bad.filterMap transport = es.filterMap transport ∧
      bad.filterMap signal = es.filterMap signal ∧ bad ≠ es ∧
      ∀ u, ¬ Run c s (pre ++ ⟨v,bad ++ .op (.launch k) :: fs⟩ :: post) u := by
  obtain ⟨_,_,_,_,_,prior,gap,eq,_⟩ := at_launch reach run
  let keep : Event → Bool := fun e => match e with | .poll _ => false | _ => true
  have same (xs : List Event) : (xs.filter keep).filterMap transport = xs.filterMap transport ∧
      (xs.filter keep).filterMap signal = xs.filterMap signal := by
    induction xs with
    | nil => exact ⟨rfl,rfl⟩
    | cons x xs ih => cases x <;> simp only [List.filter_cons,keep,Bool.false_eq_true,
        ↓reduceIte,List.filterMap_cons,signal,transport,ih.1,ih.2] <;> trivial
  have absent : Event.poll k ∉ es.filter keep := fun mem => Bool.false_ne_true (List.mem_filter.mp mem).2
  refine ⟨_,(same es).1,(same es).2,?_,?_⟩
  · intro unchanged
    apply absent; rw [unchanged,eq]; simp
  intro u h
  obtain ⟨_,_,_,_,_,a,b,word,_⟩ := at_launch reach h
  apply absent; rw [word]; simp

-- Nonvacuity with arbitrary earlier blocks and retry depth. Insert the
-- complete ordered sample list *after* the final launch, not at a reset.
@[coder_level 3] theorem sampled {xs : List ResponsesBook.Block} {q : ResponsesPort.Request} {r ds}
    (reach : Reachable (Session.machine q.cfg) s) (clean : ResponsesBook.Run q.cfg s xs q.before)
    (send : Session.step q.cfg q.before (.send q.visit) = some q.waiting)
    (room : ResponsesPort.room q ds = true) (fits : ResponsesPort.Fits (.ok r))
    (inputs : List PendingInputs.Input) :
    ∃ es u, Run q.cfg s (xs.map checked ++ [⟨q.visit,es⟩]) u ∧ es.filterMap signal = inputs ∧
      PendingInputs.Outcome q.cfg q.before q.visit inputs r u := by
  have opened : ResponsesPort.Opened q := ⟨(ResponsesBook.project clean).reachable reach,send⟩
  obtain ⟨prior,a,b,z,_,_,path,none,_,_,hit,back,_⟩ :=
    ResponseInputs.compare q opened ds room fits
  have init : (ResponseInputs.system q).init (ResponseInputs.start q) := ⟨opened,rfl⟩
  have v := (ResponseInputs.safe q).reachable (path.reachable (.start init))
  obtain ⟨allowed,next⟩ := (ResponseInputs.safe q).transition _ _ _ v hit
  have pending : (live b).pending = true := by
    have eq : live b = live a := ResponseInputs.simulate q hit
    rw [eq]; exact allowed.2.2.2.2.1
  obtain ⟨u,tail,_,signals⟩ := (ResponseInputs.insert q next pending back inputs).mpr (fun _ => rfl)
  have run := ResponseInputs.append q path (.cons hit tail)
  have empty : b.inputs = [] := by cases hit; exact none
  rw [empty,List.nil_append] at signals
  change u.inputs = inputs ++ [] at signals
  rw [List.append_nil] at signals
  refine ⟨_,_,extend reach clean send run,((ResponseInputs.project q run).2.2.1.symm.trans signals),?_⟩
  have actual := (ResponseInputs.project q tail).2.2.2
  have start : live b = q.waiting := by
    rw [(ResponseInputs.waiting q next pending).1,empty]; simp [latched]
  have mapped (inputs : List PendingInputs.Input) :
      (inputs.map Event.sample).filterMap front = inputs.map PendingInputs.Input.event := by
    induction inputs with
    | nil => rfl
    | cons x xs ih => exact congrArg (List.cons x.event) ih
  rw [List.filterMap_append,mapped,start] at actual
  exact PendingInputs.actual q.cfg opened.1 inputs (.cons (e := .send q.visit) (t := q.waiting) send actual)

end Coder.System.ResponseSeries
