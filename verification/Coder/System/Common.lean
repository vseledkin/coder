import Coder.System.LiveBudget

/-! Shared observations of the six Full foreground schedules. Projection
reads the rows, not the schedule of expected events. A separate inverse
checks the controller-specific layout against the entire input. -/
namespace Coder.System.Common
open VisitReplay VisitBridge Session

@[coder_level 0] abbrev Rows := List (List Nat)

@[coder_level 0] structure Event where
  phase : Nat
  result : Nat
  state : List Nat
  deriving DecidableEq

@[coder_level 0] def phase (r : List Nat) := r[3]?.getD 0
@[coder_level 0] def direct (r : List Nat) : Event := ⟨phase r,r[7]?.getD 0,r.drop 8⟩

-- All of these phases survive verbatim, including each physical peer,
-- even if the status isn't 200. Reserved 17 denotes the common Stop.
@[coder_level 0] def fixed (p : Nat) := [6,7,8,9,10,16,18,20].contains p

-- Native Begin already bears the iteration number. A Sigil Begin returns
-- 0; use the ordinal among Begins, not the visit, call or attempt count.
@[coder_level 1] def pick (graph bound : Bool) (k next : Nat) (r : List Nat) : Option Event :=
  let p := phase r
  if fixed p then some (direct r)
  else if p = 5 then some (if graph then ⟨5,k+1,r.drop 8⟩ else direct r)
  else if p = 14 ∧ next = 16 then some (direct r)
  else if (!graph && p == 17) || (graph && (p == 13 || (bound && p == 19))) then
    some ⟨17,0,r.drop 8⟩
  else none

@[coder_level 2] def project (graph bound : Bool) (k : Nat) : Rows → List Event
  | [] => []
  | r :: rs =>
    let tail := project graph bound (if phase r = 5 then k+1 else k) rs
    match pick graph bound k (phase (rs.headD [])) r with
    | none => tail
    | some e => e :: tail

-- Generic preservation: no filter by success, no change of ordering,
-- multiplicity, results or any of the suffix columns.
@[coder_level 1] theorem one (g b : Bool) (k n : Nat) (r : List Nat) :
    (pick g b k n r).filter (fun e => fixed e.phase) =
    if fixed (phase r) then some (direct r) else none := by
  simp only [pick]
  by_cases h : fixed (phase r) = true
  · simp [h,Option.filter,direct]
  rw [ite_eq_right h,ite_eq_right h]
  split
  · cases g <;> simp [Option.filter,direct,h]
    rfl
  · split
    · simp [Option.filter,direct,h]
    · split <;> rfl

@[coder_level 2] theorem preserve (g b : Bool) (rs : Rows) (k : Nat) :
    (project g b k rs).filter (fun e => fixed e.phase) =
      (rs.filter (fun r => fixed (phase r))).map direct := by
  induction rs generalizing k with
  | nil => rfl
  | cons r rs ih =>
    have h := one g b k (phase (rs.headD [])) r
    rw [project,List.filter_cons]
    cases eq : pick g b k (phase (rs.headD [])) r with
    | none =>
      rw [eq] at h
      split <;> simp_all [Option.filter]
    | some e =>
      rw [eq] at h
      simp only [Option.filter] at h
      simp only [List.filter_cons,ih]
      split <;> split <;> simp_all

-- Inverse layout. Silent rows have no ledger. Open copies the *next*
-- Begin. Other dropped host samples must echo the last retained sample.
-- Every emit consumes exactly one actual common event, checked by tag.
@[coder_level 0] inductive Source where
  | silent | opening | echo | emit (phase result : Nat)

@[coder_level 0] structure Slot where
  header : List Nat
  source : Source

@[coder_level 0] def slot (e : Option Entry) (p r : Nat) (src : Source) : Slot :=
  ⟨(point e p r none).take 5,src⟩

@[coder_level 1] def payload (src : Source) (prev : List Nat) (xs : List Event) :
    Option (List Nat × List Event) := do
  match src with
  | .silent => return (List.replicate 15 0,xs)
  | .opening => return ((← xs.head?).state,xs)
  | .echo => return (prev,xs)
  | .emit p r =>
    let x :: tail := xs | none
    guard (x.phase == p && x.result == r && x.state.length == 15)
    return (x.state,tail)

@[coder_level 2] def expand (graph : Bool) (i : Nat) :
    List Slot → Nat → List Nat → List Event → Option Rows
  | [],_,_,xs => if xs.isEmpty then some [] else none
  | s :: ss,j,prev,xs => do
    let (sample,rest) ← payload s.source prev xs
    let last := match s.source with | .emit .. => sample | _ => prev
    let tail ← expand graph i ss (j+1) last rest
    return (graph.toNat :: i :: j :: (s.header ++ sample)) :: tail

-- This finite observer grammar has one or two turns. Choose the independent
-- report shape, not any entries, samples or ordinals from the raw trace.
@[coder_level 1] def report (i : Nat) :=
  if i = 4 then VisitSettlement.report else if i = 5 then VisitFuel.Demo.toolLog
  else if i = 1 ∨ i = 2 then VisitFuel.Demo.plainLog else VisitLink.sample

@[coder_level 1] def host (graph : Bool) (plan : Schedule) (v : Entry) : List Slot :=
  let atSite := slot (if graph then some v else none)
  let keep := fun p r => atSite p r (.emit p r)
  let k := if v.id < 21 then 1 else 2
  match v.site with
  | "open" => if graph then [atSite 4 0 .opening] else []
  | "turn" => [atSite 5 (if graph then 0 else k) (.emit 5 k)]
  | "context" => [keep 6 0]
  | "ask" => [keep 7 0] ++ (if plan.retry && k == 1 then [keep 18 503] else []) ++
      [keep 18 200,keep 8 0]
  | "finish" => [keep 9 (if plan.completeAt == some k then 2 else 1)]
  | "final" => [keep 10 0]
  | "queue" =>
    if v.outcome = "delivered" then
      let save := [keep 14 0,keep 16 0]
      if graph then [atSite 11 0 .echo] ++ save ++ [atSite 12 0 .echo] else save
    else if !graph then [keep 17 0]
    else if plan.limit = 1 then []
    else [atSite 11 0 .echo,atSite 14 0 .echo,atSite 15 0 .echo,atSite 13 0 (.emit 17 0)]
  | _ => []

@[coder_level 2] def layout (graph : Bool) (i : Nat) (plan : Schedule) : List Slot :=
  let bracket := fun r => Slot.mk (List.take 5 r) .silent
  let sites := (report i).flatMap fun v =>
    let body := host graph plan v
    if !graph then body else
    let close := if v.site = "auto" then [] else [bracket (leave v)] ++
      (if v.site = "measure" then [bracket (leave (root v.frame "auto" "done"))] else [])
    [bracket (enter v)] ++ body ++ close
  let exit := if graph then [slot none 19 1 (if plan.limit = 1 then .emit 17 0 else .echo)] else []
  sites ++ exit ++ [slot none 20 1 (.emit 20 1)]

@[coder_level 2] def recover (g : Bool) (i : Nat) (p : Schedule) := expand g i (layout g i p) 1 []
@[coder_level 2] def trace (g : Bool) (p : Schedule) := project g (p.limit == 1) 0

-- One *successful* shared trace must reproduce both inputs exactly. Empty
-- or failed projections cannot qualify merely because both failed alike.
@[coder_level 3] def check (i : Nat) (p : Schedule) (n s : Rows) : Bool :=
  let xs := trace false p n
  decide (xs ≠ []) && decide (xs = trace true p s) &&
    recover false i p xs == some n && recover true i p xs == some s

@[coder_level 3] theorem checked (i : Nat) (p : Schedule) (n s : Rows) :
    check i p n s = true ↔
      ∃ xs, xs ≠ [] ∧ trace false p n = xs ∧ trace true p s = xs ∧
        recover false i p xs = some n ∧ recover true i p xs = some s := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨ne,eq⟩,a⟩,b⟩; exact ⟨_,ne,rfl,eq.symm,a,b⟩
  · rintro ⟨_,ne,rfl,eq,a,b⟩; exact ⟨⟨⟨ne,eq.symm⟩,a⟩,b⟩

@[coder_level 4] def verify (i : Nat) (p : Schedule) :=
  check i p (history false i p) (history true i p)

@[coder_level 4] theorem mixed : verify 4 VisitSettlement.plan = true := by decide +kernel

variable {i : Nat} {p : Schedule} {n s : Rows}

-- A fixed partner determines *all* rows, even the controller-only ones.
@[coder_level 3] theorem exclusive (ok : check i p n s = true) (n' s' : Rows) :
    (check i p n' s = true ↔ n' = n) ∧ (check i p n s' = true ↔ s' = s) := by
  obtain ⟨_,_,rfl,sg,a,b⟩ := (checked ..).mp ok
  constructor
  · refine ⟨fun hit => ?_,fun eq => eq.symm ▸ ok⟩
    obtain ⟨_,_,_,h,c,_⟩ := (checked ..).mp hit
    rw [← h,sg,a] at c
    exact (Option.some.inj c).symm
  · refine ⟨fun hit => ?_,fun eq => eq.symm ▸ ok⟩
    obtain ⟨_,_,rfl,_,_,c⟩ := (checked ..).mp hit
    exact Option.some.inj (c.symm.trans b)

-- General equality of the two raw phase/result/sample streams at the
-- non-normalized phases, separately from the inverse layout check.
@[coder_level 3] theorem shared (ok : check i p n s = true) :
    trace false p n = trace true p s ∧
    (n.filter (fun r => fixed (phase r))).map direct =
      (s.filter (fun r => fixed (phase r))).map direct := by
  obtain ⟨xs,_,a,b,_⟩ := (checked ..).mp ok
  have eq := a.trans b.symm
  refine ⟨eq,?_⟩
  unfold trace at eq
  rw [← preserve false (p.limit == 1) n 0,← preserve true (p.limit == 1) s 0,eq]

-- Link exactly to the imported schedule roster, not a second set of
-- hand-written fixtures. Compute individual cases in the kernel.
@[coder_level 4] theorem six : schedules.mapIdx verify = List.replicate 6 true := by
  change [verify 0 _,verify 1 _,verify 2 _,verify 3 _,verify 4 VisitSettlement.plan,verify 5 _] = _
  rw [mixed]
  decide +kernel

@[coder_level 4] theorem paired (hit : schedules[i]? = some p) :
    let a := history false i p
    let b := history true i p
    trace false p a = trace true p b ∧
    (a.filter (fun r => fixed (phase r))).map direct = (b.filter (fun r => fixed (phase r))).map direct ∧
    recover false i p (trace false p a) = some a ∧ recover true i p (trace true p b) = some b ∧
    (∀ x, check i p x b = true ↔ x = a) ∧ (∀ y, check i p a y = true ↔ y = b) := by
  intro a b
  have eq := congrArg (fun xs => xs[i]?) six
  simp only [List.getElem?_mapIdx,hit,Option.map_some] at eq
  have ok : check i p a b = true := by
    have lt : i < 6 := List.getElem?_eq_some_iff.mp hit |>.choose
    rw [List.getElem?_replicate,ite_eq_left lt] at eq
    exact Option.some.inj eq
  obtain ⟨_,_,rfl,graph,left,right⟩ := (checked ..).mp ok
  exact ⟨(shared ok).1,(shared ok).2,left,by rw [graph,right],
    fun x => (exclusive ok x b).1,fun y => (exclusive ok a y).2⟩

-- Keep the original witnesses to the common positions, with all their
-- addresses. This subsequence is for attribution, not engine equality.
@[coder_level 2] def kept (g b : Bool) (k : Nat) : Rows → Rows
  | [] => []
  | r :: rs =>
    let tail := kept g b (if phase r = 5 then k+1 else k) rs
    if (pick g b k (phase (rs.headD [])) r).isSome then r :: tail else tail

@[coder_level 1] theorem unchanged {g b : Bool} {k next : Nat} {row : List Nat} {e : Event}
    (h : pick g b k next row = some e) : e.state = row.drop 8 := by
  simp only [pick] at h
  repeat' first | split at h | cases h <;> rfl

@[coder_level 2] theorem columns (g b : Bool) (k : Nat) (rs : Rows) :
    (kept g b k rs).Sublist rs ∧
    (project g b k rs).map Event.state = (kept g b k rs).map (List.drop 8) := by
  induction rs generalizing k with
  | nil => exact ⟨.slnil,rfl⟩
  | cons r rs ih =>
    obtain ⟨sub,states⟩ := ih (if phase r = 5 then k+1 else k)
    cases h : pick g b k (phase (rs.headD [])) r with
    | none =>
      simp only [kept,project,h,Option.isSome_none,Bool.false_eq_true,↓reduceIte]
      exact ⟨sub.cons r,states⟩
    | some e =>
      simp only [kept,project,h,Option.isSome_some,↓reduceIte]
      exact ⟨sub.cons_cons r,by rw [List.map_cons,List.map_cons,unchanged h,states]⟩

@[coder_level 3] theorem all_fields (ok : check i p n s = true) :
    let b := p.limit == 1
    (kept false b 0 n).map (List.drop 8) = (kept true b 0 s).map (List.drop 8) := by
  intro b
  rw [← (columns false b 0 n).2,← (columns true b 0 s).2]
  exact congrArg (List.map Event.state) (shared ok).1

-- Feed the *native* trace into either inverse. The fallback cannot be
-- taken by paired; this is not the admission predicate.
@[coder_level 4] def rebuild (g : Bool) (i : Nat) (p : Schedule) : Rows :=
  (recover g i p (trace false p (history false i p))).getD []

@[coder_level 4] theorem roster (g : Bool) : schedules.mapIdx (rebuild g) = schedules.mapIdx (history g) := by
  apply List.ext_getElem?
  intro j
  simp only [List.getElem?_mapIdx]
  cases h : schedules[j]? with
  | none => rfl
  | some plan =>
    obtain ⟨same,_,left,right,_⟩ := paired h
    cases g
    · simp only [Option.map_some,rebuild,left,Option.getD_some]
    · simp only [Option.map_some,rebuild,same,right,Option.getD_some]

@[coder_level 4] theorem full :
    Coder.foregroundDelivery = [false,true].flatMap (fun g => (schedules.mapIdx (rebuild g)).flatten) := by
  simp only [roster,Coder.foregroundDelivery]

-- Markers are last POST, last accepted attempt, last billed attempt.
-- The failed Peer increments only the first. DispatchExit after controller
-- stop may change status but must not reset the outstanding counters.
@[coder_level 0] structure Marks where
  peer : Nat := 0
  received : Nat := 0
  posted : Nat := 0

@[coder_level 1] def move (m : Marks) (e : Event) : Marks :=
  if e.phase = 18 then {m with peer := m.peer + 1}
  else if e.phase = 8 then {m with received := m.peer}
  else if e.phase = 9 then {m with posted := m.received}
  else m

@[coder_invariant, coder_level 1] def Ordered (m : Marks) : Prop :=
  m.posted ≤ m.received ∧ m.received ≤ m.peer

@[coder_level 1] theorem ordered {m : Marks} (h : Ordered m) (e : Event) : Ordered (move m e) := by
  unfold Ordered at *
  unfold move
  split
  · exact ⟨h.1,Nat.le_succ_of_le h.2⟩
  split
  · exact ⟨Nat.le_trans h.1 h.2,Nat.le_refl _⟩
  split
  · exact ⟨Nat.le_refl _,h.2⟩
  exact h

@[coder_level 2] def monitor (m : Marks) : List Event → Bool
  | [] => true
  | e :: es =>
    let t := move m e
    e.state.length == 15 && e.state.take 2 == [1,1] &&
      e.state.drop 12 == [t.peer,t.received,t.posted] && monitor t es

-- Relate every observed triple to the state machine, even for prefixes
-- ending between the retry and the accepted attempt.
@[coder_level 2] theorem at_cut (pre post : List Event) (e : Event) {m : Marks}
    (h : Ordered m) (ok : monitor m (pre ++ e :: post) = true) :
    let t := move (pre.foldl move m) e
    Ordered t ∧ e.state.length = 15 ∧ e.state.take 2 = [1,1] ∧
      e.state.drop 12 = [t.peer,t.received,t.posted] := by
  induction pre generalizing m with
  | nil =>
    simp only [List.nil_append,monitor,Bool.and_eq_true,beq_iff_eq] at ok
    exact ⟨ordered h e,ok.1.1.1,ok.1.1.2,ok.1.2⟩
  | cons a pre ih =>
    simp only [List.cons_append,monitor,Bool.and_eq_true] at ok
    exact ih (ordered h a) ok.2

@[coder_level 4] def predictions (g : Bool) := schedules.mapIdx fun j plan => trace g plan (history g j plan)

@[coder_level 4] theorem common : predictions false = predictions true := by
  apply List.ext_getElem?
  intro j
  simp only [predictions,List.getElem?_mapIdx]
  cases h : schedules[j]? with
  | none => rfl
  | some plan => exact congrArg some (paired h).1

@[coder_level 4] theorem sizes (g : Bool) :
    (predictions g).map List.length = [18,9,9,19,18,9] ∧
    (predictions g).all (monitor {}) = true := by
  have eq : predictions g = predictions false := by cases g; exact rfl; exact common.symm
  rw [eq]
  decide +kernel

@[coder_level 4] theorem every (g : Bool) {pre post : List Event} {e : Event}
    (mem : pre ++ e :: post ∈ predictions g) :
    let t := move (pre.foldl move {}) e
    Ordered t ∧ e.state.length = 15 ∧ e.state.take 2 = [1,1] ∧
      e.state.drop 12 = [t.peer,t.received,t.posted] :=
  at_cut pre post e (m := {}) ⟨Nat.le_refl _,Nat.le_refl _⟩ (List.all_eq_true.mp (sizes g).2 _ mem)

@[coder_level 0] def ordinals (rows : Rows) := rows.filterMap fun r => r[2]?

-- Same graph samples as the settlement and activation certificates. The
-- final rejected proposal is in proposed, not in either request stream.
@[coder_level 4] theorem joined :
    let p := VisitSettlement.plan
    let a := history false 4 p
    let b := history true 4 p
    let c := {fixture p.budget with limit := p.limit}
    let ev := VisitLink.notifications c (report 4)
    let r := measured .progress
    let u := measured .complete
    let o := Mixed.origin
    let t := Turns.next c (first c r) (delivered c (first c r) 0 u)
    trace false p a = trace true p b ∧
    (kept false (p.limit == 1) 0 a).map (List.drop 8) =
      (kept true (p.limit == 1) 0 b).map (List.drop 8) ∧
    ordinals (kept false false 0 a) = List.range' 1 18 ∧
    ordinals (kept true false 0 b) = [5,24,29,30,31,42,45,49,50,54,73,78,79,80,95,98,104,107] ∧
    b.filterMap VisitSettlement.callback = ev.map VisitSettlement.encode ∧
    a.filterMap VisitSettlement.callback = [] ∧
    VisitLink.accepts c (report 4) ev = true ∧
    VisitSettlement.starts ev "ask" = [13,32] ∧ VisitSettlement.starts ev "reserve" = [37] ∧
    VisitSettlement.starts ev "tools" = [38] ∧
    VisitFuel.Certificate c t 2 true (report 4) ∧
    Lineage.Trace c o (.live (initial c),[]) (VisitSettlement.proposed ev c o r u)
      (.live t,VisitSettlement.book o r u) ∧
    t.tickets.left = 1 ∧ ticket c t = none ∧ nativeTicket c t = none ∧
    t.goal.used = 54 ∧ t.goal.status = .complete := by
  intro p a b c ev r u o t
  have ok : check 4 p a b = true := mixed
  obtain ⟨callbacks,cert,_,_,_,last,stop,native⟩ := LiveBudget.witness
  obtain ⟨valid,run,units,status,_⟩ := VisitSettlement.witness
  obtain ⟨_,asks,reserve,tools,_⟩ := VisitSettlement.positions valid
  exact ⟨(shared ok).1,all_fields ok,by decide +kernel,by decide +kernel,callbacks,
    VisitSettlement.captures.2.1,valid,asks,reserve,tools,cert,run,last,stop,native,units,status⟩

-- Only for concise witness display. Not used in the equality test.
@[coder_level 0] def attempts (xs : List Event) :=
  (xs.filter fun e => e.phase == 18 || e.phase == 9).map fun e =>
    e.phase :: e.result :: e.state.drop 12

@[coder_level 4] theorem retry (g : Bool) :
    let plan := schedules[3]
    let rows := history g 3 plan
    attempts (trace g plan rows) = [[18,503,1,0,0],[18,200,2,0,0],[9,1,2,2,2],
      [18,200,3,2,2],[9,1,3,3,3]] ∧
    (rows.filter (fun r => phase r == 18)).filterMap (fun r => r[5]?) =
      (if g then [13,13,32] else [0,0,0]) := by
  cases g <;> decide +kernel

@[coder_level 4] theorem bound :
    let p := schedules[2]
    let b := history true 2 p
    let a := history false 2 p
    trace false p a = trace true p b ∧
    (b.filter fun r => [11,12,13,14,15,16].contains (phase r)) = [] ∧
    ((kept true true 0 b).drop 7).map phase = [19,20] ∧
    ((trace true p b).drop 7).map (fun e => (e.phase,e.state[10]?)) =
      [(17,some 1),(20,some 4)] := by
  exact ⟨(paired (i := 2) (p := schedules[2]) rfl).1,by decide +kernel⟩

-- Recommended joint check. Once the streams agree, auditing a single
-- shared stream suffices. This is not a replacement for either raw replay.
@[coder_level 3] def validate (i : Nat) (p : Schedule) (n s : Rows) : Bool :=
  check i p n s && monitor {} (trace false p n)

@[coder_level 4] theorem certified (hit : schedules[i]? = some p) :
    let a := history false i p
    let b := history true i p
    validate i p a b = true ∧
    (kept false (p.limit == 1) 0 a).map (List.drop 8) =
      (kept true (p.limit == 1) 0 b).map (List.drop 8) := by
  intro a b
  obtain ⟨_,_,_,_,same,_⟩ := paired hit
  have ok : check i p a b = true := (same a).mpr rfl
  have atIndex : (predictions false)[i]? = some (trace false p a) := by
    simp only [predictions,List.getElem?_mapIdx,hit,Option.map_some,a]
  have mem := List.mem_of_getElem? atIndex
  refine ⟨?_,all_fields ok⟩
  rw [validate,Bool.and_eq_true]
  exact ⟨ok,List.all_eq_true.mp (sizes false).2 _ mem⟩

namespace Controls

-- Raw input edits, not edits to proof hypotheses. One-based row ordinals;
-- column numbers are zero-based as in VisitSettlement.sample.
@[coder_level 0] def put (rows : Rows) (j col val : Nat) : Rows :=
  rows.modify (j-1) fun r => r.set col val

@[coder_level 0] def bump (rows : Rows) (j col : Nat) : Rows :=
  rows.modify (j-1) fun r => r.modify col Nat.succ

-- No loss even at a common point outside the older peer/settled sample.
-- Increase each field separately. The common traces themselves diverge.
@[coder_level 4] theorem fields :
    let p := VisitSettlement.plan
    let a := history false 4 p
    let s := history true 4 p
    (List.range 15).all (fun k =>
      decide (trace false p (bump a 9 (8+k)) ≠ trace true p s)) = true := by
  decide +kernel

-- These do not change the projected observation. Each must still break
-- inverse reconstruction: no unchecked erasure of controller information.
@[coder_level 4] theorem hidden :
    let p := VisitSettlement.plan
    let a := history false 4 p
    let b := history true 4 p
    [put b 2 8 0,           -- Open session match
     put b 5 7 1,           -- fabricated nonzero graph Begin result
     put b 29 5 32,         -- same Send, wrong ask
     put b 48 22 0,         -- delivery wrapper loses last posted attempt
     put b 51 17 0,         -- Delivered forgets the saved reminder
     put b 102 10 0,        -- negative Consider changes generation
     put b 106 9 0,         -- graph exit provider mismatch
     bump b 1 6,            -- opening callback frame
     bump b 52 7,           -- queue report result
     b.eraseIdx 102].all (fun changed => -- omit Declined only
       decide (trace true p changed = trace true p b) && !check 4 p a changed) = true := by
  decide +kernel

-- Visible changes with otherwise identical final usage. Including a
-- duplicate post-settlement check and a missing continuation Begin.
@[coder_level 4] theorem visible :
    let p := VisitSettlement.plan
    let a := history false 4 p
    let b := history true 4 p
    [a.eraseIdx 9,a.take 7 ++ a.drop 6,put a 10 7 1,put a 15 7 1,
     put a 15 19 1,put a 16 10 1,a.eraseIdx 7,a.eraseIdx 8,a.eraseIdx 16,
     put a 18 7 0].all (fun changed => !check 4 p changed b) = true := by
  decide +kernel

@[coder_level 4] theorem failed_peer :
    let p := schedules[3]
    let a := history false 3 p
    let b := history true 3 p
    [a.eraseIdx 3,put a 4 7 200,put a 4 21 1,put a 6 21 1,put a 7 22 1].all
      (fun changed => !check 3 p changed b) = true ∧
    monitor {} (trace false p (put a 7 22 1)) = false ∧
    check 3 p [] [] = false := by
  decide +kernel

-- Equality is relational, not an oracle for independently correct payloads.
-- Even a simultaneous wrong ledger marker survives check; monitor rejects it.
@[coder_level 4] theorem correlated :
    let p := VisitSettlement.plan
    let a := put (history false 4 p) 15 22 1
    let b := put (history true 4 p) 95 22 1
    check 4 p a b = true ∧ monitor {} (trace false p a) = false ∧ validate 4 p a b = false := by
  decide +kernel

-- A shared error outside the monitored relation still needs the original
-- independent predictions. A changed item count is not an attempt error.
@[coder_level 4] theorem blind :
    let p := VisitSettlement.plan
    let a := history false 4 p
    let b := history true 4 p
    let x := bump a 15 11
    let y := bump b 95 11
    x ≠ a ∧ y ≠ b ∧ validate 4 p x y = true := by
  decide +kernel

end Controls
end Coder.System.Common
