import Coder.System.SummarySequence

/-! One serialized automatic-summary intent at a time. The coordinator's
SummarySequence is the accounting projection, not an input interface.
The callback supplies only a billing ID and evidence; the saved stamp is
immutable. Recovery denotes the first owner cut after durable interruption. -/
namespace Coder.System.SummaryIntent
open SummarySequence
open SummaryAttempts (Stamp)
open SummaryCut (Result debit)
open AccountedGoal (Joint)
open MultiWindow (Ready)

@[coder_level 1] structure Intent where
  stamp : Stamp
  request : Request

@[coder_level 1] structure Closure where
  intent : Intent
  answer : Result

@[coder_level 1] def Closure.id (c : Closure) := c.intent.stamp.id
@[coder_level 1] def Closure.block (c : Closure) := Block.part c.intent.request c.answer
@[coder_level 1] def Closure.billed (c : Closure) := (debit c.answer).isSome
@[coder_level 1] def paid (cs : List Closure) := (cs.filter Closure.billed).map Closure.id
@[coder_level 1] def unresolved (cs : List Closure) : Billing.Unresolved :=
  cs.filterMap fun c => match c.answer with
    | .uncertain => some (c.intent.stamp.prompt,c.id)
    | _ => none

@[coder_level 2] structure State where
  joint : Joint
  closed : List Closure := []
  pending : Option Intent := none

@[coder_level 2] inductive Input where
  | submit (p : Intent)
  | callback (id : Nat) (answer : Result)
  | recover
  | span (xs : List SettledTurns.Cut)

@[coder_level 2] inductive Decision where
  | ignore
  | refuse (q : Request)
  | reserve (p : Intent)
  | finish (c : Closure) (park : Bool)
  | span (xs : List SettledTurns.Cut)

@[coder_level 2] def park := Block.span [.command .reopen none]

@[coder_level 2] def Decision.blocks : Decision → List Block
  | .ignore | .reserve _ => []
  | .refuse q => [.refused q]
  | .finish c crash => c.block :: (if crash then [park] else [])
  | .span xs => [.span xs]

@[coder_level 1] def Decision.rows : Decision → List Closure
  | .finish c _ => [c]
  | _ => []

@[coder_level 1] def Decision.started : Decision → List Intent
  | .reserve p => [p]
  | _ => []

@[coder_level 2] def Decision.slot (old : Option Intent) : Decision → Option Intent
  | .reserve p => some p
  | .finish .. => none
  | _ => old

-- A prompt controls automatic retry suppression; it is never identity.
@[coder_level 2] def fresh (s : State) (p : Intent) :=
  decide (p.stamp.id ∉ s.closed.map Closure.id) &&
    Billing.automatic (unresolved s.closed) [p.stamp.prompt]

@[coder_level 3] def select (s : State) : Input → Decision
  | .submit p =>
    if s.pending.isSome then .ignore
    else if !accepts s.joint p.request then .refuse p.request
    else if fresh s p then .reserve p else .ignore
  | .callback id a => match s.pending with
    | none => .ignore
    | some p => if id = p.stamp.id then .finish ⟨p,a⟩ false else .ignore
  | .recover => match s.pending with
    | none => .span [.command .reopen none]
    | some p => .finish ⟨p,.uncertain⟩ true
  | .span xs => if s.pending.isSome then .ignore else .span xs

@[coder_level 3] def applyDecision (s : State) (d : Decision) : State :=
  ⟨d.blocks.foldl SummarySequence.next s.joint,s.closed ++ d.rows,d.slot s.pending⟩

@[coder_level 3] def step (s : State) (a : Input) := applyDecision s (select s a)

-- Only actual interleaved owner spans need a supplied physical Schedule.
-- Busy inputs denote rejected proposals, not effects that already ran.
@[coder_level 3] def Admissible (s : State) : Input → Prop
  | .span xs => s.pending = none → SettledTurns.Schedule s.joint xs
  | _ => True

@[coder_invariant, coder_level 3] def Valid (i : Nat) (s : State) : Prop :=
  Ready i s.joint ∧ (s.closed.map Closure.id).Nodup ∧
  ∀ p, s.pending = some p → p.stamp.id ∉ s.closed.map Closure.id ∧ accepts s.joint p.request

@[coder_level 2] def parts (b : Block) : List Block :=
  match b with | .part .. => [b] | _ => []

@[coder_invariant, coder_level 3] def Sound (i : Nat) (s : State) (d : Decision) : Prop :=
  Run s.joint d.blocks ∧ Valid i (applyDecision s d) ∧
  s.pending.toList ++ d.started = d.rows.map Closure.intent ++ (d.slot s.pending).toList ∧
  d.blocks.flatMap parts = d.rows.map Closure.block

variable {i : Nat} {s : State} {p : Intent}

@[coder_level 3] theorem initial (ok : Ready i s.joint) (empty : s.closed = [])
    (free : s.pending = none) : Valid i s := ⟨ok,by simp [empty],by simp [free]⟩

@[coder_level 3] theorem reserve_iff (s : State) (p : Intent) :
    select s (.submit p) = .reserve p ↔ s.pending = none ∧ accepts s.joint p.request ∧
      p.stamp.id ∉ s.closed.map Closure.id ∧ Billing.automatic (unresolved s.closed) [p.stamp.prompt] := by
  cases h : s.pending <;> simp [select,h,fresh] <;> grind

@[coder_level 3] theorem authorized (ok : Valid i s) (slot : s.pending = some p) :
    p.stamp.id ∉ s.closed.map Closure.id ∧ p.request.checks ∧ Lifecycle.active s.joint.localState ∧
      AccountedGoal.allowed s.joint.meter p.request.cap := by
  have h := ok.2.2 p slot
  exact ⟨h.1,SummarySequence.authorized (a := .uncertain) (q := p.request) h.2⟩

@[coder_level 3] theorem stutter (s : State) : applyDecision s .ignore = s := by
  simp [applyDecision,Decision.blocks,Decision.rows,Decision.slot]

@[coder_level 3] theorem idle (ok : Valid i s) : Sound i s .ignore := by
  unfold Sound; rw [stutter]
  exact ⟨trivial,ok,by simp [Decision.started,Decision.rows,Decision.slot],rfl⟩

@[coder_level 3] theorem span (ok : Valid i s) (free : s.pending = none)
    {xs : List SettledTurns.Cut} (legal : SettledTurns.Schedule s.joint xs) : Sound i s (.span xs) := by
  have h : Run s.joint [.span xs] := ⟨legal,trivial⟩
  refine ⟨h,⟨(SummarySequence.history ok.1 h).1,?_,?_⟩,?_,rfl⟩ <;>
    simp [applyDecision,Decision.rows,Decision.slot,Decision.started,free,ok.2.1]

@[coder_level 3] theorem finish (ok : Valid i s) (slot : s.pending = some p)
    (a : Result) (recovering : Bool) : Sound i s (.finish ⟨p,a⟩ recovering) := by
  obtain ⟨unused,allow⟩ := ok.2.2 p slot
  have run : Run s.joint (Decision.finish ⟨p,a⟩ recovering).blocks := by
    cases recovering
    · exact ⟨allow,trivial⟩
    · exact ⟨allow,⟨trivial,trivial⟩,trivial⟩
  refine ⟨run,⟨(SummarySequence.history ok.1 run).1,?_,?_⟩,?_,?_⟩
  · simp only [applyDecision,Decision.rows,List.map_append,List.map_singleton,List.nodup_append]
    refine ⟨ok.2.1,by simp,?_⟩
    intro x mem y hy eq
    obtain rfl := List.mem_singleton.mp hy
    change x = p.stamp.id at eq
    exact unused (eq ▸ mem)
  · simp [applyDecision,Decision.slot]
  · simp [slot,Decision.started,Decision.rows,Decision.slot]
  · cases recovering <;> rfl

@[coder_level 3] theorem one (ok : Valid i s) (a : Input) (legal : Admissible s a) :
    Sound i s (select s a) := by
  cases a with
  | submit p =>
    cases h : s.pending with
    | some => simpa [select,h] using idle ok
    | none =>
      cases gate : accepts s.joint p.request with
      | false =>
        simp only [select,h,gate,Option.isSome_none,Bool.not_false,Bool.false_eq_true,↓reduceIte]
        refine ⟨⟨gate,trivial⟩,⟨ok.1,?_,?_⟩,?_,rfl⟩ <;>
          simp [applyDecision,Decision.rows,Decision.slot,Decision.started,h,ok.2.1]
      | true =>
        cases pass : fresh s p with
        | false => simpa [select,h,gate,pass] using idle ok
        | true =>
          simp only [select,h,gate,pass,Option.isSome_none,Bool.not_true,Bool.false_eq_true,↓reduceIte]
          have unused := (decide_eq_true_iff.mp (((Bool.and_eq_true _ _).mp pass).1))
          refine ⟨trivial,⟨ok.1,?_,?_⟩,?_,rfl⟩ <;>
            simp [applyDecision,Decision.blocks,Decision.rows,Decision.slot,Decision.started,h,ok.2.1,gate]
          simpa using unused
  | callback id a =>
    cases h : s.pending with
    | none => simpa [select,h] using idle ok
    | some p =>
      by_cases eq : id = p.stamp.id
      · simpa [select,h,eq] using finish ok h a false
      · simpa [select,h,eq] using idle ok
  | recover =>
    cases h : s.pending with
    | none => simpa [select,h] using span ok h (xs := [.command .reopen none]) ⟨trivial,trivial⟩
    | some p => simpa [select,h] using finish ok h .uncertain true
  | span xs =>
    cases h : s.pending with
    | none => simpa [select,h] using span ok h (xs := xs) (legal h)
    | some => simpa [select,h] using idle ok

@[coder_level 3] def execute (s : State) (xs : List Input) := xs.foldl step s

@[coder_level 3] def trace (s : State) : List Input → List Decision
  | [] => []
  | a :: xs => select s a :: trace (step s a) xs

@[coder_invariant, coder_level 3] def Legal (s : State) : List Input → Prop
  | [] => True
  | a :: xs => Admissible s a ∧ Legal (step s a) xs

@[coder_invariant, coder_level 4] def Audit (i : Nat) (s t : State) (ds : List Decision) : Prop :=
  let bs := ds.flatMap Decision.blocks
  let cs := ds.flatMap Decision.rows
  Run s.joint bs ∧ Valid i t ∧ t.joint = bs.foldl SummarySequence.next s.joint ∧
  t.closed = s.closed ++ cs ∧
  s.pending.toList ++ ds.flatMap Decision.started = cs.map Closure.intent ++ t.pending.toList ∧
  bs.flatMap parts = cs.map Closure.block

variable {xs ys : List Input}

-- Prefixes need not be closed. Every accepted submission is represented
-- in order, either by one immutable closure or the single remaining debt.
@[coder_level 4] theorem history (ok : Valid i s) (legal : Legal s xs) :
    Audit i s (execute s xs) (trace s xs) := by
  induction xs generalizing s with
  | nil => exact ⟨trivial,ok,rfl,by simp [trace,execute],by simp [trace,execute],rfl⟩
  | cons a xs ih =>
    let d := select s a
    let u := step s a
    let tail := trace u xs
    let t := execute u xs
    obtain ⟨run,good,order,proj⟩ := one ok a legal.1
    obtain ⟨more,last,final,book,seq,paidRows⟩ := ih good legal.2
    have slot : s.pending.toList ++ d.started = d.rows.map Closure.intent ++ u.pending.toList := order
    change u.pending.toList ++ tail.flatMap Decision.started = _ at seq
    change Audit i s t (d :: tail)
    simp only [Audit,List.flatMap_cons,List.foldl_append,List.map_append,List.flatMap_append]
    refine ⟨(SummarySequence.split ..).mpr ⟨run,more⟩,last,final,?_,?_,?_⟩
    · change t.closed = u.closed ++ tail.flatMap Decision.rows at book
      rw [book,← List.append_assoc]; rfl
    · rw [← List.append_assoc,slot,List.append_assoc,seq,List.append_assoc]; rfl
    · change d.blocks.flatMap parts = d.rows.map Closure.block at proj
      rw [proj]; exact congrArg (List.append _) paidRows

@[coder_level 3] theorem split (s : State) (xs ys : List Input) :
    Legal s (xs ++ ys) ↔ Legal s xs ∧ Legal (execute s xs) ys := by
  induction xs generalizing s with
  | nil => simp [Legal,execute]
  | cons a xs ih => simp only [List.cons_append,Legal,ih,execute,List.foldl_cons,and_assoc]

@[coder_level 3] theorem split_trace (s : State) (xs ys : List Input) :
    trace s (xs ++ ys) = trace s xs ++ trace (execute s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => simp only [List.cons_append,trace,ih]; rfl

@[coder_level 4] theorem accounting (ok : Valid i s) (legal : Legal s xs) :
    let t := execute s xs
    let bs := (trace s xs).flatMap Decision.blocks
    MultiWindow.Effect i s.joint t.joint (bs.flatMap Block.billed) (bs.flatMap Block.turns)
      (outsideUnits s.joint bs) ∧ (paid t.closed).Nodup ∧
    t.joint.meter.bill.calls = s.joint.meter.bill.calls + (bs.flatMap Block.billed).length := by
  intro t bs
  obtain ⟨run,valid,final,_⟩ := history ok legal
  refine ⟨?_,valid.2.1.sublist (List.filter_sublist.map Closure.id),?_⟩
  · unfold t; rw [final]; exact SummarySequence.history ok.1 run
  · unfold t; rw [final]; exact (SummarySequence.ledger ok.1 run).2.2.1

@[coder_level 3] def idOf (p : Intent) := p.stamp.id

@[coder_level 3] theorem distinct (ok : Valid i s) :
    (s.closed.map Closure.id ++ s.pending.toList.map idOf).Nodup := by
  cases h : s.pending with
  | none => simpa using ok.2.1
  | some p =>
    refine List.nodup_append.mpr ⟨ok.2.1,by simp,?_⟩
    intro x mem y hy eq
    have e : y = p.stamp.id := by simpa [idOf] using hy
    exact (ok.2.2 p h).1 ((eq.trans e) ▸ mem)

@[coder_level 4] theorem fresh_ids (ok : Valid i s) (legal : Legal s xs) :
    (s.closed.map Closure.id ++ (s.pending.toList ++ (trace s xs).flatMap Decision.started).map idOf).Nodup := by
  obtain ⟨_,valid,_,book,order,_⟩ := history ok legal
  have h := distinct valid
  rw [book,List.map_append,List.append_assoc] at h
  rw [order,List.map_append,List.map_map]; exact h

@[coder_level 3] theorem frozen (slot : s.pending = some p) (q : Intent)
    (span : List SettledTurns.Cut) :
    step s (.submit q) = s ∧ step s (.span span) = s := by
  simp [step,select,slot,stutter]

@[coder_level 3] theorem mismatch (s : State) (id : Nat) (a : Result)
    (wrong : ∀ p, s.pending = some p → id ≠ p.stamp.id) :
    select s (.callback id a) = .ignore ∧ step s (.callback id a) = s := by
  cases h : s.pending with
  | none => simp [select,h,step,stutter]
  | some p => simp [select,h,wrong p h,step,stutter]

@[coder_level 3] theorem matched (slot : s.pending = some p) (a : Result) :
    step s (.callback p.stamp.id a) =
      ⟨SummaryCut.settle s.joint a,s.closed ++ [⟨p,a⟩],none⟩ := by
  simp [step,select,slot,applyDecision,Decision.blocks,Decision.slot,Decision.rows,Closure.block,SummarySequence.next]

@[coder_level 4] theorem stale (ok : Valid i s) (legal : Legal s xs)
    (id : Nat) (old : id ∈ s.closed.map Closure.id) (a : Result) :
    let t := execute s xs
    select t (.callback id a) = .ignore ∧ step t (.callback id a) = t ∧
    ∀ q : Intent, q.stamp.id = id → select t (.submit q) ≠ .reserve q := by
  intro t
  obtain ⟨_,valid,_,book,_⟩ := history ok legal
  have mem : id ∈ t.closed.map Closure.id := by
    unfold t; rw [book,List.map_append]; exact List.mem_append_left _ old
  have h := mismatch t id a (fun p slot eq => (valid.2.2 p slot).1 (eq ▸ mem))
  refine ⟨h.1,h.2,?_⟩
  intro q eq chosen
  exact ((reserve_iff _ _).mp chosen).2.2.1 (eq.symm ▸ mem)

-- Debit rows retain the billing ID alongside the actual receipt. On a
-- legal run their second projection is exactly the ordered *summary*
-- substream, distinct from the ledger which also includes spans.
@[coder_level 2] def charges (cs : List Closure) : List (Nat × Session.Receipt) :=
  cs.filterMap fun c => (debit c.answer).map fun r => (c.id,r)

@[coder_level 2] theorem rows_exact (cs : List Closure) :
    (charges cs).map Prod.fst = paid cs ∧
    (charges cs).map Prod.snd = (cs.map Closure.block).flatMap Block.billed := by
  induction cs with
  | nil => exact ⟨rfl,rfl⟩
  | cons c cs ih =>
    obtain ⟨ids,rs⟩ := ih
    cases c with
    | mk p a =>
      cases a <;> simp [charges,paid,List.filter_cons,Closure.billed,Closure.block,Block.billed,debit] at ids rs ⊢ <;>
        exact ⟨ids,rs⟩

@[coder_level 4] theorem paid_order (ok : Valid i s) (legal : Legal s xs) :
    let t := execute s xs
    let ds := trace s xs
    let cs := ds.flatMap Decision.rows
    let bs := ds.flatMap Decision.blocks
    charges t.closed = charges s.closed ++ charges cs ∧
    ((charges t.closed).map Prod.fst).Nodup ∧
    (charges cs).map Prod.snd = (bs.flatMap parts).flatMap Block.billed := by
  intro t ds cs bs
  obtain ⟨_,_,_,book,_,projection⟩ := history ok legal
  refine ⟨?_,?_,?_⟩
  · unfold t; rw [book,charges,List.filterMap_append]; rfl
  · rw [(rows_exact _).1]; exact (accounting ok legal).2.1
  · rw [(rows_exact _).2]; unfold bs ds; rw [projection]

-- Interrupted before the durable close: settle *uncertain* at the saved
-- admission, then park. No fresh cost gate or new submission on recovery.
@[coder_level 3] theorem interrupted (slot : s.pending = some p) :
    select s .recover = .finish ⟨p,.uncertain⟩ true ∧
    (select s .recover).blocks = [.part p.request .uncertain,park] ∧
    step s .recover = ⟨MultiWindow.step (SummaryCut.post s.joint SummaryCut.absent)
      (.boundary .reopen none),s.closed ++ [⟨p,.uncertain⟩],none⟩ := by
  have h : select s .recover = .finish ⟨p,.uncertain⟩ true := by simp [select,slot]
  exact ⟨h,by rw [h]; rfl,by rw [step,h]; rfl⟩

@[coder_level 3] theorem recovery_cut (ok : Valid i s) (slot : s.pending = some p)
    (m : Compaction.Meter) :
    let t := step s .recover
    let d := SummaryAttempts.reserve m p.stamp
    t.joint = SummaryCut.onOpen s.joint d ∧ t.pending = none ∧
    t.joint.meter.bill = Accounting.record s.joint.meter.bill SummaryCut.absent.call ∧
    t.joint.meter.bill.calls = s.joint.meter.bill.calls + 1 ∧
    Lifecycle.active t.joint.localState = false ∧
    Lifecycle.key t.joint.localState = Lifecycle.key s.joint.localState ∧
    charges t.closed = charges s.closed ++ [(p.stamp.id,SummaryCut.absent)] ∧
    step t .recover = t := by
  intro t d
  have h : t = _ := (interrupted slot).2.2
  have eq : t.joint = SummaryCut.onOpen s.joint d := by rw [h]; rfl
  have cleared : t.pending = none := by rw [h]
  have once := SummaryCut.reopened ok.1 d
  have stop := SummaryCut.open_effect ok.1 d
  refine ⟨eq,cleared,?_,?_,eq ▸ stop.2.2,eq ▸ stop.2.1,?_,?_⟩
  · rw [eq]; exact (SummaryCut.ledger s.joint SummaryCut.absent).1
  · rw [eq]; exact (SummaryCut.ledger s.joint SummaryCut.absent).2.2.2.1
  · rw [h]; simp [charges,debit,Closure.id]
  · rw [← eq] at once
    unfold SummaryCut.onOpen at once
    rw [(SummaryAttempts.closed d).1] at once
    have again : MultiWindow.step t.joint (.boundary .reopen none) = t.joint := once
    have sel : select t .recover = .span [.command .reopen none] := by simp [select,cleared]
    rw [step,sel]
    change State.mk (MultiWindow.step t.joint (.boundary .reopen none)) (t.closed ++ []) t.pending = t
    rw [again,List.append_nil]

@[coder_level 4] theorem crash_sticky (ok : Valid i s) (slot : s.pending = some p)
    (legal : Legal (step s .recover) xs) :
    let t := execute (step s .recover) xs
    p.stamp.id ∈ paid t.closed ∧ (p.stamp.prompt,p.stamp.id) ∈ unresolved t.closed ∧
    t.joint.meter.bill.complete = false ∧ t.joint.meter.bill.priced = false ∧
    ∀ limit checks, accepts t.joint ⟨some limit,checks⟩ = false ∧
      AccountedGoal.allowed t.joint.meter (some limit) = false := by
  intro t
  have path : Legal s (.recover :: xs) := ⟨trivial,legal⟩
  obtain ⟨run,_,final,book,_,_⟩ := history ok path
  have mem : Block.part p.request .uncertain ∈ (trace s (.recover :: xs)).flatMap Decision.blocks := by
    rw [trace,List.flatMap_cons,(interrupted slot).2.1]; simp
  have closed : t.closed = _ := book
  rw [trace,List.flatMap_cons,(interrupted slot).1] at closed
  refine ⟨?_,?_,?_⟩
  · apply List.mem_map.mpr
    refine ⟨⟨p,.uncertain⟩,List.mem_filter.mpr ⟨?_,rfl⟩,rfl⟩
    rw [closed]; simp [Decision.rows]
  · rw [closed]; simp [unresolved,Decision.rows,Closure.id]
  · have eq : t.joint = _ := final
    rw [eq]; exact SummarySequence.unknown ok.1 run mem

-- No valid closure (not even an unsent/rejected one) can ever be
-- revived. Subsequent callback payloads may be different.
@[coder_level 4] theorem duplicate (ok : Valid i s) (slot : s.pending = some p) (a b : Result)
    (legal : Legal (step s (.callback p.stamp.id a)) xs) :
    let t := execute (step s (.callback p.stamp.id a)) xs
    select t (.callback p.stamp.id b) = .ignore ∧ step t (.callback p.stamp.id b) = t := by
  intro t
  have valid : Valid i (step s (.callback p.stamp.id a)) := (one ok (.callback p.stamp.id a) trivial).2.1
  have closed : p.stamp.id ∈ (step s (.callback p.stamp.id a)).closed.map Closure.id := by
    rw [matched slot]; simp [Closure.id]
  have reject := stale valid legal _ closed b
  exact ⟨reject.1,reject.2.1⟩

@[coder_level 4] theorem suppress (ok : Valid i s) (slot : s.pending = some p)
    (legal : Legal (step s .recover) xs) (q : Intent) (same : q.stamp.prompt = p.stamp.prompt) :
    let t := execute (step s .recover) xs
    select t (.submit q) ≠ .reserve q ∧
    ∀ a, step t (.callback p.stamp.id a) = t := by
  intro t
  obtain ⟨_,marker,_⟩ := crash_sticky ok slot legal
  refine ⟨?_,?_⟩
  · intro selected
    have allow := ((reserve_iff _ _).mp selected).2.2.2
    have denied : Billing.automatic (unresolved t.closed) [q.stamp.prompt] = false := by
      simp only [Billing.automatic,Bool.not_eq_false',List.any_eq_true]
      exact ⟨_,List.mem_singleton_self _,_,marker,by simp [same]⟩
    rw [denied] at allow; cases allow
  · intro a
    have valid : Valid i (step s .recover) := (one ok .recover trivial).2.1
    have closed : p.stamp.id ∈ (step s .recover).closed.map Closure.id := by
      rw [(interrupted slot).2.2]; simp [Closure.id]
    exact (stale valid legal _ closed a).2.1

-- A previously observed but non-durable answer cannot authorize a free
-- closure at the outstanding cut. Link the same saved stamp to the
-- SummaryAttempts single-intent disk and SummaryGoal's original goal.
@[coder_level 4] theorem durable (ok : Valid i s) (slot : s.pending = some p)
    {m : Compaction.Meter} (link : SummaryCut.Linked m s.joint)
    {g : Goal.State} (goal : s.joint.localState.goal = some g) (prior : Bool)
    (observed : Option Billing.Outcome) :
    let t := step s .recover
    let d := SummaryAttempts.reserve m p.stamp
    let y := SummaryGoal.recover ⟨d,g,prior⟩
    SummaryAttempts.reopen (SummaryAttempts.interrupt d observed .outstanding) = y.disk ∧
    SummaryGoal.Reconciled m p.stamp g prior y ∧ t.joint.localState.goal = some y.goal ∧
    SummaryCut.Linked y.disk.meter t.joint ∧ y.disk.log = [p.stamp] ∧
    y.disk.unresolved = [(p.stamp.prompt,p.stamp.id)] := by
  intro t d y
  obtain ⟨recog,original,linked,_⟩ := SummaryCut.outstanding ok.1 link goal p.stamp prior
  have eq : t.joint = SummaryCut.onOpen s.joint d := (recovery_cut ok slot m).1
  rw [eq]
  refine ⟨?_,recog,original,linked,?_,?_⟩
  · cases observed <;> rfl
  · simp [y,d,SummaryGoal.recover,SummaryAttempts.reopen,SummaryAttempts.repair,SummaryAttempts.append,
      SummaryAttempts.settle,SummaryAttempts.reserve]
  · rfl

-- Any prefix may end with an outstanding slot. The sequence prefix
-- does not hide this obligation or presume a later successful response.
@[coder_level 4] theorem partial_run (ok : Valid i s) (legal : Legal s (xs ++ ys)) :
    let t := execute s xs
    let ds := trace s xs
    let bs := ds.flatMap Decision.blocks
    Audit i s t ds ∧ Ready i t.joint ∧
    trace s (xs ++ ys) = ds ++ trace t ys ∧
    (∀ p, t.pending = some p → p.stamp.id ∉ t.closed.map Closure.id ∧ accepts t.joint p.request) ∧
    t.joint.meter.bill = ((bs.flatMap Block.billed).map Session.Receipt.call).foldl
      Accounting.record s.joint.meter.bill := by
  have pre := ((split s xs ys).mp legal).1
  have audit := history ok pre
  exact ⟨audit,audit.2.1.1,split_trace ..,audit.2.1.2.2,(accounting ok pre).1.2.2.1⟩

-- No pending submission: reopening may park an active goal, but cannot
-- erase a closure or post a second receipt, including after a commit.
@[coder_level 3] theorem no_debt (clear : s.pending = none) :
    let t := step s .recover
    t.closed = s.closed ∧ t.pending = none ∧ t.joint.meter = s.joint.meter ∧
    t.joint.localState = (Lifecycle.park s.joint.localState false).2 := by
  have h : select s .recover = .span [.command .reopen none] := by simp [select,clear]
  intro t
  unfold t step; rw [h]
  exact ⟨List.append_nil _,clear,rfl,rfl⟩

@[coder_level 3] theorem after_commit (slot : s.pending = some p) (a : Result) :
    let t := step (step s (.callback p.stamp.id a)) .recover
    t.closed = s.closed ++ [⟨p,a⟩] ∧ t.pending = none ∧
    t.joint.meter = (SummaryCut.settle s.joint a).meter ∧
    t.joint.meter.bill = ((debit a).toList.map Session.Receipt.call).foldl Accounting.record s.joint.meter.bill := by
  intro t
  have empty : (step s (.callback p.stamp.id a)).pending = none := by rw [matched slot]
  obtain ⟨rows,free,meter,_⟩ := no_debt empty
  rw [matched slot] at rows free meter
  have eq : t.joint.meter = (SummaryCut.settle s.joint a).meter := by
    unfold t; rw [matched slot]; exact meter
  refine ⟨?_,?_,eq,?_⟩
  · unfold t; rw [matched slot]; exact rows
  · unfold t; rw [matched slot]; exact free
  · rw [eq]; unfold SummaryCut.settle
    cases debit a with
    | none => rfl
    | some r => exact (SummaryCut.ledger _ _).1

-- At each actual admission site: owner readiness is inherited from the
-- run, not sufficient authority. Admission checks, unused ID, idle slot
-- and no unresolved prompt are all required separately.
@[coder_level 4] theorem reservation (ok : Valid i s) (legal : Legal s (xs ++ .submit p :: ys))
    (hit : select (execute s xs) (.submit p) = .reserve p) :
    let u := execute s xs
    Ready i u.joint ∧ u.pending = none ∧ p.request.checks ∧ Lifecycle.active u.joint.localState ∧
    AccountedGoal.allowed u.joint.meter p.request.cap ∧ p.stamp.id ∉ u.closed.map Closure.id ∧
    Billing.automatic (unresolved u.closed) [p.stamp.prompt] ∧
    step u (.submit p) = {u with pending := some p} := by
  intro u
  have valid : Valid i u := (history ok ((split ..).mp legal).1).2.1
  obtain ⟨free,gate,unused,approved⟩ := (reserve_iff ..).mp hit
  obtain ⟨checks,on,pass⟩ := SummarySequence.authorized (s := u.joint) (q := p.request) (a := .uncertain) gate
  refine ⟨valid.1,free,checks,on,pass,unused,approved,?_⟩
  change select u (.submit p) = .reserve p at hit
  simp [step,hit,applyDecision,Decision.blocks,Decision.rows,Decision.slot]

namespace Demo

@[coder_level 1] def ticket (id time prompt : Nat) : Intent := ⟨⟨id,time,prompt⟩,⟨none,true⟩⟩
@[coder_level 1] def first := ticket 71 20 9
@[coder_level 1] def second := ticket 72 23 9
@[coder_level 1] def third := ticket 73 27 9
@[coder_level 1] def reuse := ticket 71 99 15
@[coder_level 1] def suppressed := ticket 74 29 9
@[coder_level 1] def freshPrompt := ticket 75 31 10
@[coder_level 1] def receipt : Session.Receipt :=
  ⟨some ⟨10,3,0,0⟩,some 2,some 1000,.progress,none,true⟩
@[coder_level 1] def answer : Result := .response receipt false
@[coder_level 1] def seed : State := {joint := AccountedGoal.start 17}
@[coder_level 1] def start : Input :=
  .span [.command (.command (.replace ⟨5,6⟩ (some 30) .plain) {}) none]
@[coder_level 1] def resume : Input := .span [.command (.command .resume {}) none]
@[coder_level 1] def clear : Input := .span [.command (.command .clear {}) none]

@[coder_level 1] def events : List Input := [start,
  .submit {first with request := ⟨none,false⟩},.submit first,.callback 72 answer,
  .callback 71 .rejected,.submit reuse,.submit second,.callback 71 answer,.callback 72 answer,
  .callback 72 .uncertain,.submit third,.submit freshPrompt,clear,.callback 72 answer]
@[coder_level 1] def pending := execute seed events
@[coder_level 1] def suffix : List Input := [.recover,.callback 73 answer,.recover,resume,
  .submit suppressed,.submit {freshPrompt with request := ⟨some 99,true⟩},.submit freshPrompt]
@[coder_level 1] def final := execute pending suffix

@[coder_level 3] theorem seed_valid : Valid 17 seed := initial (MultiWindow.initial 17) rfl rfl

@[coder_level 3] theorem legal : Legal seed (events ++ suffix) := by
  rw [split]
  constructor
  · simp only [events,start,clear,Legal,Admissible,true_and,SettledTurns.Schedule,SettledTurns.Cut.allowed] <;> simp
  · change Legal pending suffix
    simp only [suffix,resume,Legal,Admissible,true_and,SettledTurns.Schedule,SettledTurns.Cut.allowed] <;> simp

@[coder_level 4] theorem partial_witness :
    Valid 17 pending ∧ pending.pending = some third ∧
    (trace seed events).flatMap Decision.started = [first,second,third] ∧
    pending.closed = [⟨first,.rejected⟩,⟨second,answer⟩] ∧ paid pending.closed = [72] ∧
    pending.joint.localState.goal = some ⟨5,.active,some 30,9,1⟩ ∧
    pending.joint.meter.bill.calls = 1 ∧
    step pending (.callback 72 .uncertain) = pending ∧ step pending clear = pending := by
  have ok : Valid 17 pending := (history seed_valid ((split ..).mp legal).1).2.1
  exact ⟨ok,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

@[coder_level 4] theorem recovered_witness :
    let crashed := step pending .recover
    let back := step crashed resume
    crashed.joint.localState.goal = some ⟨5,.usageLimited,some 30,9,1⟩ ∧
    step crashed (.callback 73 answer) = crashed ∧ step crashed .recover = crashed ∧
    select back (.submit suppressed) = .ignore ∧
    select back (.submit {freshPrompt with request := ⟨some 99,true⟩}) = .refuse ⟨some 99,true⟩ ∧
    final.pending = some freshPrompt ∧ final.closed.map Closure.id = [71,72,73] ∧
    final.closed.map (fun c => c.intent.stamp.time) = [20,23,27] ∧
    charges final.closed = [(72,receipt),(73,SummaryCut.absent)] ∧
    unresolved final.closed = [(9,73)] ∧ final.joint.meter.bill.calls = 2 ∧
    final.joint.meter.bill.complete = false ∧ final.joint.meter.bill.priced = false ∧
    final.joint.localState.run = 2 ∧ final.joint.localState.issued = 0 ∧ Valid 17 final := by
  have whole := (history seed_valid legal).2.1
  have eq : execute seed (events ++ suffix) = final := by
    unfold execute; rw [List.foldl_append]; rfl
  rw [eq] at whole
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,whole⟩

-- Same prompt and different ID may follow a certified rejection. Changed
-- time and prompt cannot make an already-closed billing identity fresh.
@[coder_level 4] theorem identity_witness :
    let openGoal := step seed start
    let waiting := step openGoal (.submit first)
    let released := step waiting (.callback 71 .rejected)
    select openGoal (.submit {first with request := ⟨none,false⟩}) = .refuse ⟨none,false⟩ ∧
    select waiting (.callback 72 answer) = .ignore ∧
    select released (.submit reuse) = .ignore ∧
    select released (.submit second) = .reserve second ∧
    (step released .recover).joint.meter.bill.calls = 0 ∧
    (step waiting .recover).joint.meter.bill.calls = 1 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Demo
end Coder.System.SummaryIntent
