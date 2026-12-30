import Coder.System.ScreenSource

/-! Position, not packet membership, identifies a delayed stop. The input
word is the unfiltered PaintGuard.Event list consumed by ContinueCut.
Only actual mailbox puts and pops contribute to their respective ranks. -/
namespace Coder.System.Occurrence
open ContinueCut
open PaintGuard (Event)
open GoalMailbox (put pop)

variable (f : GoalMailbox.State → GoalMailbox.Action → Option Goal.Packet)

-- Observe the existing transition: no extra queue, tags or scheduler.
@[coder_level 3] def observe (s : RunVeto.State) (e : Event) : Option Goal.Packet :=
  if forward s e then
    ((PaintGuard.allow s.ui e).bind (LeasedMail.offer s.ui.driver)).bind (f s.ui.driver.box)
  else none

@[coder_level 3] def trace (s : RunVeto.State) : List Event → List Goal.Packet
  | [] => []
  | e :: xs => (observe f s e).toList ++ trace (step s e) xs

@[coder_level 3] theorem project (s : RunVeto.State) (xs : List Event) :
    trace f s xs = GoalMailbox.collect f s.ui.driver.box
      (LeasedMail.stream s.ui.driver (PaintGuard.stream s.ui (passed s xs))) := by
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih =>
    rw [trace,ih,passed]
    cases fw : forward s e with
    | false => simp [observe,step,fw]
    | true =>
      cases e with
      | draw => rfl
      | input a =>
        cases bad : PaintGuard.reject s.ui (.input a) with
        | true => simp [observe,step,fw,RunVeto.step,PaintGuard.step,PaintGuard.stream,
            PaintGuard.allow,bad]
        | false =>
          cases offer : LeasedMail.offer s.ui.driver a <;>
            simp [observe,step,fw,RunVeto.step,PaintGuard.step,PaintGuard.stream,
              PaintGuard.allow,bad,LeasedMail.stream,LeasedMail.step,offer,GoalMailbox.collect]

@[coder_level 3] theorem fifo (i : Nat) (xs : List Event) :
    let s := RunVeto.start i
    trace put s xs = trace pop s xs ++ (run s xs).ui.driver.box.mail := by
  intro s
  rw [project,project,ContinueCut.project]
  exact (RunVeto.history i _).2.2.1

@[coder_level 2] theorem run_append (s : RunVeto.State) (xs ys : List Event) :
    run s (xs ++ ys) = run (run s xs) ys := List.foldl_append

@[coder_level 3] theorem append (s : RunVeto.State) (xs ys : List Event) :
    trace f s (xs ++ ys) = trace f s xs ++ trace f (run s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih =>
    rw [List.cons_append,trace,ih,trace,List.append_assoc]; rfl

-- Lift a particular split, even if the same packet occurs on both sides.
@[coder_level 3] theorem locate (s : RunVeto.State) (xs : List Event) {p : Goal.Packet}
    {left right : List Goal.Packet} (pos : trace f s xs = left ++ p :: right) :
    ∃ before e tail, xs = before ++ e :: tail ∧ trace f s before = left ∧
      observe f (run s before) e = some p ∧ trace f (step (run s before) e) tail = right := by
  induction xs generalizing s left with
  | nil => simp [trace] at pos
  | cons e xs ih =>
    rw [trace] at pos
    cases h : observe f s e with
    | none =>
      rw [h] at pos
      obtain ⟨l,a,r,word,index,hit,rest⟩ := ih (step s e) pos
      exact ⟨e :: l,a,r,by rw [word]; rfl,by rw [trace,h]; exact index,hit,rest⟩
    | some q =>
      rw [h,Option.toList_some,List.singleton_append] at pos
      cases left with
      | nil =>
        obtain ⟨rfl,rest⟩ := List.cons.inj pos
        exact ⟨[],e,xs,rfl,rfl,h,rest⟩
      | cons x left =>
        obtain ⟨rfl,sub⟩ := List.cons.inj pos
        obtain ⟨l,a,r,word,index,hit,rest⟩ := ih (step s e) sub
        exact ⟨e :: l,a,r,by rw [word]; rfl,by rw [trace,h,index]; rfl,hit,rest⟩

-- An emitting step strictly advances the rank, even with silent neighbors.
@[coder_level 3] theorem strict (s : RunVeto.State) (l r : List Event) {e : Event}
    {p : Goal.Packet} (hit : observe f (run s l) e = some p) :
    (trace f s l).length < (trace f s (l ++ e :: r)).length := by
  rw [append,trace,hit]
  simp

@[coder_level 3] theorem distinct (s : RunVeto.State) {l r h t : List Event} {a b : Event}
    {p q : Goal.Packet} (word : l ++ a :: r = h ++ b :: t)
    (one : observe f (run s l) a = some p) (two : observe f (run s h) b = some q)
    (rank : (trace f s l).length = (trace f s h).length) :
    l = h ∧ a = b ∧ r = t ∧ p = q := by
  have same : l = h := by
    rcases List.append_eq_append_iff.mp word with ⟨xs,rfl,eq⟩ | ⟨xs,rfl,eq⟩
    · cases xs with
      | nil => simp
      | cons x xs =>
        cases (List.cons.inj eq).1
        exact False.elim ((Nat.ne_of_lt (strict f s l xs one)) rank)
    · cases xs with
      | nil => simp
      | cons x xs =>
        cases (List.cons.inj eq).1
        exact False.elim ((Nat.ne_of_lt (strict f s h xs two)) rank.symm)
  subst h
  obtain ⟨rfl,rfl⟩ := List.cons.inj (List.append_cancel_left word)
  exact ⟨rfl,rfl,rfl,Option.some.inj (one.symm.trans two)⟩

variable {i : Nat} {s : RunVeto.State} {e : Event} {p q : Goal.Packet}
    {xs pre gap tail : List Event}

-- Unlike a membership change, a put is observable even with an equal
-- packet already on the queue. Recover the actual accepted Enter.
@[coder_level 3] theorem enter (hit : observe put s e = some p) :
    e = .input (.key (some p.intent.verb)) ∧ s.ui.painted = some p.key ∧
    put s.ui.driver.box (.key (some p.intent.verb)) = some p := by
  unfold observe at hit
  split at hit
  case isFalse => contradiction
  obtain ⟨m,offered,queued⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨a,allowed,offered⟩ := Option.bind_eq_some_iff.mp offered
  cases m with
  | key v =>
    cases v with
    | none => contradiction
    | some v =>
      have typed : a = .key (some v) := by
        cases a with
        | acquire l => cases l <;> simp [LeasedMail.offer] at offered <;> grind
        | _ => simp [LeasedMail.offer] at offered <;> grind
      subst a
      have consent : e = .input (.key (some v)) ∧ s.ui.painted = PaintGuard.target s.ui.driver := by
        cases e with
        | draw => contradiction
        | input a =>
          simp only [PaintGuard.allow] at allowed
          split at allowed
          · contradiction
          · rename_i ok
            cases allowed
            exact ⟨rfl,by simpa [PaintGuard.reject] using ok⟩
      have verb : p.intent.verb = v := by
        obtain ⟨d,_,sample⟩ := Option.bind_eq_some_iff.mp queued
        rw [(Goal.enter sample).2.2.1]
      rw [verb]
      exact ⟨consent.1,consent.2.trans (PaintGuard.captured _ _ _ queued),queued⟩
  | _ => contradiction

@[coder_level 0] theorem last_draw {a b c d : List Event}
    (word : a ++ .draw :: b = c ++ .draw :: d) (first : .draw ∉ b) (second : .draw ∉ d) :
    a = c ∧ b = d := by
  rcases List.append_eq_append_iff.mp word with ⟨xs,rfl,eq⟩ | ⟨xs,rfl,eq⟩
  · cases xs with
    | nil => exact ⟨by simp,(List.cons.inj eq).2⟩
    | cons x xs =>
      rw [(List.cons.inj eq).2] at first
      simp at first
  · cases xs with
    | nil => exact ⟨by simp,(List.cons.inj eq).2.symm⟩
    | cons x xs =>
      rw [(List.cons.inj eq).2] at second
      simp at second

-- At the next pop, the puts strictly before THIS Enter are precisely
-- the earlier pops (in order, including failed attempts that took mail).
@[coder_invariant, coder_level 3] def Source (i : Nat) (xs : List Event) (p : Goal.Packet)
    (pre gap tail : List Event) : Prop :=
  let init := RunVeto.start i
  let before := pre ++ .draw :: gap
  let key := Event.input (.key (some p.intent.verb))
  let t := run init before
  xs = before ++ key :: tail ∧ trace put init before = trace pop init xs ∧
    observe put t key = some p ∧ .draw ∉ gap ∧
    PaintGuard.target (run init pre).ui.driver = some p.key ∧
    t.ui.painted = some p.key ∧ put t.ui.driver.box (.key (some p.intent.verb)) = some p

@[coder_level 3] theorem head {rest : List Goal.Packet}
    (mail : (run (RunVeto.start i) xs).ui.driver.box.mail = p :: rest) :
    ∃ pre gap tail, Source i xs p pre gap tail := by
  have pos := fifo i xs
  dsimp only at pos
  rw [mail] at pos
  obtain ⟨l,a,r,split,index,hit,_⟩ := locate put _ _ pos
  obtain ⟨rfl,painted,posted⟩ := enter hit
  obtain ⟨before,between,rfl,free,shown⟩ := ScreenSource.drawn i l p painted
  exact ⟨before,between,r,split,index,hit,free,shown,painted,posted⟩

-- Exclude any different raw put at that ordinal, not just candidates
-- already known to have the right value, verb, or painted token.
@[coder_level 3] theorem exact_enter (src : Source i xs p pre gap tail)
    {l r : List Event} (split : xs = l ++ e :: r)
    (hit : observe put (run (RunVeto.start i) l) e = some q)
    (rank : (trace put (RunVeto.start i) l).length = (trace pop (RunVeto.start i) xs).length) :
    pre ++ .draw :: gap = l ∧ .input (.key (some p.intent.verb)) = e ∧ tail = r ∧ p = q := by
  obtain ⟨eq,prior,here,_⟩ := src
  exact distinct put _ (eq.symm.trans split) here hit (by rw [prior,rank])

@[coder_level 3] theorem unique (src : Source i xs p pre gap tail) {other wait rest : List Event}
    (alt : Source i xs q other wait rest) :
    pre = other ∧ gap = wait ∧ tail = rest ∧ p = q := by
  obtain ⟨eq,prior,here,free,_⟩ := alt
  obtain ⟨same,_,rfl,rfl⟩ := exact_enter src eq here (by rw [prior])
  obtain ⟨rfl,rfl⟩ := last_draw same src.2.2.2.1 free
  exact ⟨rfl,rfl,rfl,rfl⟩

-- In addition to lookup by zero-based rank, the entire remaining queue
-- is exactly the list of later puts. Earlier takes cannot skip this put.
@[coder_level 3] theorem index (src : Source i xs p pre gap tail) :
    let init := RunVeto.start i
    let t := run init (pre ++ .draw :: gap)
    let key := Event.input (.key (some p.intent.verb))
    (trace put init xs)[(trace pop init xs).length]? = some p ∧
    (run init xs).ui.driver.box.mail = p :: trace put (step t key) tail := by
  intro init t key
  obtain ⟨eq,prior,hit,_⟩ := src
  have all : trace put init xs = trace pop init xs ++ p :: trace put (step t key) tail := by
    calc
      _ = trace put init ((pre ++ .draw :: gap) ++ key :: tail) := congrArg (trace put init) eq
      _ = _ := by rw [append,trace,hit,prior]; rfl
  constructor
  · rw [all,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]; rfl
  · exact List.append_cancel_left ((fifo i xs).symm.trans all)

@[coder_level 3] theorem head_iff :
    (run (RunVeto.start i) xs).ui.driver.box.mail.head? = some p ↔
      ∃ pre gap tail, Source i xs p pre gap tail := by
  constructor
  · intro seen
    cases h : (run (RunVeto.start i) xs).ui.driver.box.mail with
    | nil => rw [h] at seen; contradiction
    | cons q rest =>
      rw [h] at seen
      cases seen
      exact head h
  · rintro ⟨l,m,r,src⟩
    rw [(index src).2]; rfl

-- Includes a failed reclaim or a consumed envelope that never reaches
-- Goal.step. Empty takes contribute no pop and have no Enter to assign.
@[coder_level 3] theorem removal (hit : observe pop (run (RunVeto.start i) xs) e = some p) :
    let init := RunVeto.start i
    let s := run init xs
    let u := step s e
    trace pop init (xs ++ [e]) = trace pop init xs ++ [p] ∧
    s.ui.driver.box.mail = p :: u.ui.driver.box.mail ∧
    ∃ pre gap tail, Source i xs p pre gap tail := by
  intro init s u
  have no : observe put s e = none := by
    change observe pop s e = _ at hit
    unfold observe at hit ⊢
    split at hit <;> rename_i h
    · rw [ite_eq_left h]
      obtain ⟨m,offer,removed⟩ := Option.bind_eq_some_iff.mp hit
      rw [offer]
      cases m <;> first | rfl | contradiction
    · contradiction
  have taken : trace pop init (xs ++ [e]) = trace pop init xs ++ [p] := by
    rw [append,trace,hit]; rfl
  have kept : trace put init (xs ++ [e]) = trace put init xs := by
    rw [append,trace,no]; exact List.append_nil _
  have rest : s.ui.driver.box.mail = p :: u.ui.driver.box.mail := by
    have h := fifo i (xs ++ [e])
    dsimp only at h
    rw [taken,kept,fifo,List.append_assoc,List.singleton_append] at h
    have next : run init (xs ++ [e]) = u := run_append init xs [e]
    rw [next] at h
    exact List.append_cancel_left h
  exact ⟨taken,rest,head rest⟩

-- Retain the full ScreenSource.delivery conclusion but choose the
-- draw/Enter split by the FIFO occurrence, not by membership.
@[coder_level 3] theorem delivery (i : Nat) (xs : List Event)
    (o : Option BusyGoal.Verb) (x : Lifecycle.Checks) (a : Goal.Input)
    (hit : (ParkedDriver.route (LeasedMail.frame (run (RunVeto.start i) xs).ui.driver)
      (.deliver o x)).post = some a) :
    let init := RunVeto.start i
    let s := run init xs
    let e := Event.input (.deliver o x)
    let u := step s e
    let traceIn := ScreenSource.writerTrace init xs
    ∃ p rest pre gap tail g,
      Source i xs p pre gap tail ∧
      (trace put init xs)[(trace pop init xs).length]? = some p ∧
      observe pop s e = some p ∧ trace pop init (xs ++ [e]) = trace pop init xs ++ [p] ∧
      s.ui.driver.phase = .ready ∧ s.ui.driver.reserved ∧
      s.ui.driver.box.mail = p :: rest ∧ u.ui.driver.box.mail = rest ∧
      o = some p.intent.verb ∧ a = .delayed p.key p.intent.verb true x ∧
      p.key.owner = i ∧ p.key = Goal.identity s.ui.driver.box.writer.book.localState ∧
      s.ui.driver.box.writer.book.localState.goal = some g ∧
      RevisionSource.Origin i traceIn [a] p.key.revision (some (g.objective,g.budget)) ∧
      u.ui.driver.box.writer.slot = none ∧
      u.ui.driver.box.writer.book.meter.bill = s.ui.driver.box.writer.book.meter.bill ∧
      ∀ later v y, Goal.step (Goal.execute u.ui.driver.box.writer later)
        (.delayed p.key v true y) = Goal.execute u.ui.driver.box.writer later := by
  intro init s e u traceIn
  obtain ⟨p,rest,_,_,_,g,_,_,_,_,ready,held,mail,after,more⟩ :=
    ScreenSource.delivery i xs o x a hit
  have popHere : observe pop s e = some p := by
    simp [observe,s,e,init,forward,PaintGuard.allow,PaintGuard.reject,LeasedMail.offer,ready,held,pop,mail]
  obtain ⟨taken,_,pre,gap,tail,src⟩ := removal popHere
  exact ⟨p,rest,pre,gap,tail,g,src,(index src).1,popHere,taken,ready,held,mail,after,more⟩

-- A later head after this pop must use a strictly later Enter, whether
-- or not its packet (or even its most recent draw) differs in value.
@[coder_level 3] theorem later (one : Source i xs p pre gap tail)
    (hit : observe pop (run (RunVeto.start i) xs) e = some p)
    {ys next wait rest : List Event} (two : Source i (xs ++ e :: ys) q next wait rest) :
    (pre ++ .draw :: gap).length < (next ++ .draw :: wait).length := by
  let init := RunVeto.start i
  let l := pre ++ .draw :: gap
  let r := next ++ .draw :: wait
  obtain ⟨a,rank,_⟩ := one
  obtain ⟨b,rank',_⟩ := two
  have lt : (trace put init l).length < (trace put init r).length := by
    unfold l r init
    rw [rank,rank']; exact strict pop _ _ ys hit
  have eq : l ++ .input (.key (some p.intent.verb)) :: (tail ++ e :: ys) =
      r ++ .input (.key (some q.intent.verb)) :: rest := by
    simp only [l,r,← b,a,List.append_assoc,List.cons_append]
  rcases List.append_eq_append_iff.mp eq with ⟨extra,h,_⟩ | ⟨extra,h,_⟩
  · change l.length < r.length
    rw [h,show (l ++ extra).length = l.length + extra.length from List.length_append]
    cases extra with
    | nil => simp at h; rw [h] at lt; exact False.elim (Nat.lt_irrefl _ lt)
    | cons => exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
  · rw [h,append,List.length_append] at lt
    omega

namespace Witness
open ParkedDriver.Controls (packet)

@[coder_level 1] def first : List Event :=
  [.input (.acquire .current),.input (.direct (.replace ⟨9,13⟩ (some 100) .plain) {} none),
   .input .publish]
@[coder_level 1] def pause := Event.input (.key (some .pause))
-- Distinct paints straddle an indicator update, with identical intent.
@[coder_level 1] def second := first ++ [.draw,pause,.input (.indicator true)]
@[coder_level 1] def park : List Event := [.input (.park false),.input .release]
@[coder_level 1] def queued := second ++ .draw :: pause :: park
@[coder_level 1] def miss := Event.input (.acquire .failed)
@[coder_level 1] def retry : List Event := [miss,.input (.acquire .current)]
@[coder_level 1] def ready := queued ++ retry
@[coder_level 1] def take := Event.input (.deliver (some .pause) {})

-- Small explicit checkpoints keep the witness independent of proof limits.
@[coder_level 1] def live : Goal.Driver :=
  ⟨{localState := ⟨7,some ⟨9,.active,some 100,0,1⟩,1,1,0,false⟩},some packet.key⟩
@[coder_level 1] def active (busy : Bool) (mail : List Goal.Packet) (painted : Option Goal.Token)
    (veto : Bool) : RunVeto.State := ⟨⟨⟨⟨live,some live,busy,mail⟩,.busy,false⟩,painted⟩,veto⟩
@[coder_level 1] def parked (mail : List Goal.Packet) (reserved : Bool) : RunVeto.State :=
  let writer : Goal.Driver :=
    ⟨{localState := ⟨7,some ⟨9,.paused,some 100,0,1⟩,1,1,0,false⟩},some packet.key⟩
  ⟨⟨⟨⟨writer,some live,true,mail⟩,if reserved then .ready else .idle,reserved⟩,some packet.key⟩,true⟩

@[coder_level 3] theorem opening :
    let init := RunVeto.start 7
    run init first = active false [] none false ∧ trace put init first = [] ∧ trace pop init first = [] := by
  exact ⟨rfl,rfl,rfl⟩

@[coder_level 3] theorem between :
    let init := RunVeto.start 7
    run init second = active true [packet] (some packet.key) true ∧
    trace put init second = [packet] ∧ trace pop init second = [] := by
  dsimp only [second]
  obtain ⟨a,b,c⟩ := opening
  rw [append,append,b,c,run_append,a]
  exact ⟨rfl,rfl,rfl⟩

@[coder_level 3] theorem released :
    let init := RunVeto.start 7
    run init queued = parked [packet,packet] false ∧
    trace put init queued = [packet,packet] ∧ trace pop init queued = [] := by
  dsimp only [queued]
  obtain ⟨a,b,c⟩ := between
  rw [append,append,b,c,run_append,a]
  exact ⟨rfl,rfl,rfl⟩

@[coder_level 3] theorem dropped :
    let init := RunVeto.start 7
    let s := run init queued
    let u := step s miss
    (run init first).ui.driver.box.busy = false ∧ (run init second).ui.driver.box.busy ∧
    (run init (first ++ [.draw])).ui.painted = (run init (second ++ [.draw])).ui.painted ∧
    s.ui.driver.box.mail = [packet,packet] ∧ observe pop s miss = some packet ∧
    u.ui.driver.box.mail = [packet] ∧ u.ui.driver.box.writer = s.ui.driver.box.writer ∧
    u.ui.driver.box.writer.slot = some packet.key ∧
    Source 7 queued packet first [] (.input (.indicator true) :: .draw :: pause :: park) := by
  dsimp only
  have src : Source 7 queued packet first [] (.input (.indicator true) :: .draw :: pause :: park) := by
    unfold Source
    dsimp only
    rw [append,run_append,opening.1,opening.2.1,released.2.2]
    exact ⟨rfl,rfl,rfl,by simp,rfl,rfl,rfl⟩
  rw [run_append,run_append,opening.1,between.1,released.1]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,src⟩

@[coder_level 3] theorem reclaimed :
    let init := RunVeto.start 7
    run init ready = parked [packet] true ∧
    trace put init ready = [packet,packet] ∧ trace pop init ready = [packet] := by
  dsimp only [ready]
  obtain ⟨a,b,c⟩ := released
  rw [append,append,b,c,run_append,a]
  exact ⟨rfl,rfl,rfl⟩

@[coder_level 3] theorem identical :
    let init := RunVeto.start 7
    let s := run init ready
    let u := step s take
    (ParkedDriver.route (LeasedMail.frame s.ui.driver) (.deliver (some .pause) {})).post =
      some (.delayed packet.key .pause true {}) ∧
    AccountedGoal.result s.ui.driver.box.writer.book (Goal.commandFor .pause {}) = .saved ∧
    observe pop s take = some packet ∧ trace pop init (ready ++ [take]) = [packet,packet] ∧
    u.ui.driver.box.mail = [] ∧ u.ui.driver.box.writer.slot = none ∧
    Source 7 ready packet second [] (park ++ retry) ∧
    (∀ pre gap tail p, Source 7 ready p pre gap tail →
      pre = second ∧ gap = [] ∧ tail = park ++ retry ∧ p = packet) ∧
    (∀ gap tail, ¬Source 7 ready packet first gap tail) := by
  dsimp only
  have src : Source 7 ready packet second [] (park ++ retry) := by
    unfold Source
    dsimp only
    rw [append,run_append,between.1,between.2.1,reclaimed.2.2]
    exact ⟨rfl,rfl,rfl,by simp,rfl,rfl,rfl⟩
  rw [append,reclaimed.2.2,reclaimed.1]
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,src,fun _ _ _ _ h => unique h src,?_⟩
  intro gap tail other
  have eq : first = second := (unique other src).1
  have bad : (3 : Nat) = 6 := congrArg List.length eq
  contradiction

end Witness
end Coder.System.Occurrence
