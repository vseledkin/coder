import Coder.System.VisitBridge

/-! Fuel for prospective, successful Full Coder site lists, in admission order.
The lists describe sites still required, not evidence that a run already
completed. Only auto → measure.fits and a clean finish are in this shape. -/
namespace Coder.System.VisitFuel
open Session VisitBridge

@[coder_level 0] def perTurn : Nat := 128
@[coder_level 0] def maxTurns : Nat := 64 * 1024
@[coder_level 0] def maxVisits : Nat := 8 * 1024 * 1024

/-- Saturate at the machine ceiling before the independent trace clamp.
The Nat argument represents the converted host limit (not an arbitrary cast). -/
@[coder_level 0] def allocation (ceiling turns : Nat) :=
  min (min (turns * perTurn) ceiling) maxVisits

@[coder_level 0] def cap (limit : Nat) := allocation (2^64-1) limit

@[coder_level 0] def Range (c : Config) : Prop := 1 ≤ c.limit ∧ c.limit ≤ maxTurns

@[coder_level 0] theorem clamps (ceiling turns : Nat) (wide : maxVisits ≤ ceiling) :
    allocation ceiling turns = min turns maxTurns * 128 ∧
    allocation ceiling turns ≤ maxVisits := by
  unfold allocation perTurn maxTurns maxVisits at *
  omega

@[coder_level 0] theorem exact_cap {c : Config} (ok : Range c) :
    cap c.limit = 128 * c.limit ∧ cap c.limit ≤ maxVisits := by
  obtain ⟨h,b⟩ := clamps (2^64-1) c.limit (by decide)
  rw [Nat.min_eq_left ok.2,Nat.mul_comm] at h
  exact ⟨h,b⟩

/-- The interpreter checks before pushing: at equality the *next* site fails. -/
@[coder_level 0] def blockedAt (limit used : Nat) := decide (used ≥ limit)

@[coder_invariant, coder_level 1] def SafeSites (limit used : Nat) (xs : List Entry) : Prop :=
  ∀ pre e post, xs = pre ++ e :: post →
    blockedAt limit (used + pre.length) = false ∧ e.id = used + pre.length + 1 ∧ e.id ≤ limit

@[coder_level 0] def children (xs : List Entry) := xs.filter fun e => e.frame != 0

/-- `n` is the next global ID. Count root requests and nested admissions
independently; neither counts observer returns. -/
@[coder_invariant, coder_level 1] def Layout (n size turns : Nat) (xs : List Entry) : Prop :=
  xs.length = size ∧ xs.map Entry.id = List.range' n size ∧
  (children xs).length = turns ∧ (asks xs).length = turns

variable {n m a b v : Nat} {xs ys : List Entry}

@[coder_level 1] theorem join (h : Layout n a m xs) (k : Layout (n+a) b v ys) :
    Layout n (a+b) (m+v) (xs ++ ys) := by
  obtain ⟨l,i,d,f⟩ := h
  obtain ⟨l',i',d',f'⟩ := k
  unfold children at *
  simp only [Layout,children,List.length_append,List.map_append,List.filter_append,VisitBridge.append,
    l,l',i,i',List.range'_append_1,d,d',f,f',and_self]

@[coder_level 1] theorem prefixes {used limit : Nat} (layout : Layout (used+1) a m xs)
    (room : used + a ≤ limit) : SafeSites limit used xs := by
  intro pre e post eq
  subst xs
  obtain ⟨len,ids,_⟩ := layout
  simp only [List.length_append,List.length_cons] at len
  have atSite := List.getElem?_range' (s := used+1) (step := 1) (n := a)
    (i := pre.length) (by omega)
  rw [← ids,List.getElem?_map,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self] at atSite
  simp at atSite
  simp only [blockedAt,decide_eq_false_iff_not]; omega

/-- Exact negative direction: one too few slots suffices to lose the
required site at zero-based offset `limit - used`, not just the last return. -/
@[coder_level 1] theorem shortage {used limit : Nat} (start : used ≤ limit)
    (short : limit < used + xs.length) :
    ∃ pre e post, xs = pre ++ e :: post ∧ used + pre.length = limit ∧
      blockedAt limit (used + pre.length) = true ∧ ¬ SafeSites limit used xs := by
  let i := limit - used
  have lt : i < xs.length := by unfold i; omega
  have eq : xs = xs.take i ++ xs[i] :: xs.drop (i+1) := by
    rw [← List.drop_eq_getElem_cons lt,List.take_append_drop]
  have met : used + (xs.take i).length = limit := by
    rw [List.length_take,Nat.min_eq_left (Nat.le_of_lt lt)]; unfold i; omega
  have no : blockedAt limit (used + (xs.take i).length) = true := by rw [met]; simp [blockedAt]
  exact ⟨_,_,_,eq,met,no,fun safe => Bool.noConfusion (no.symm.trans (safe _ _ _ eq).1)⟩

@[coder_level 1] theorem sharp {used limit : Nat} (start : used ≤ limit)
    (layout : Layout (used+1) a m xs) : SafeSites limit used xs ↔ used + a ≤ limit := by
  refine ⟨fun h => ?_,prefixes layout⟩
  apply Nat.le_of_not_lt
  intro bad
  obtain ⟨_,_,_,_,_,_,lost⟩ := shortage (xs := xs) start (by rw [layout.1]; omega)
  exact lost h

@[coder_level 0] def extra (tool : Bool) := 2 * tool.toNat

@[coder_level 1] def lastTool (n : Nat) := closeView n true ++ before (n+2) ++ after (n+14) true
@[coder_level 1] def firstTool := root 1 "open" "ready" :: (before 2 ++ after 14 true)

@[coder_level 1] theorem close_layout (n : Nat) : Layout n 2 0 (closeView n false) :=
  ⟨rfl,rfl,rfl,rfl⟩

@[coder_level 1] theorem plain_layout (n : Nat) : Layout n 19 1 (window n) :=
  ⟨rfl,rfl,rfl,rfl⟩

@[coder_level 1] theorem tool_layout (n : Nat) : Layout n 21 1 (lastTool n) :=
  ⟨rfl,rfl,rfl,rfl⟩

@[coder_level 1] theorem opening : Layout 1 18 1 submission ∧ Layout 1 20 1 firstTool :=
  ⟨⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩⟩

/-- Suffix beginning at the preceding paid turn's `final`. The ordinary
fragment embeds VisitBridge.Path. Only the *last* turn may instead be an
externally validated singleton completion. Its two extra visits are explicit. -/
@[coder_invariant, coder_level 3] inductive Tail (c : Config) :
    State → Nat → Nat → List Turns.Round → List Entry → Bool → Prop
  | done {s : State} {v n} :
      s.goal.status ≠ .active ∨ c.limit ≤ s.bill.calls ∨ s.queued = true →
      Tail c s v n [] (closeView n false) false
  | more {s : State} {v n r rs xs tool} :
      Sigil.route SigilGoal.edges (SigilGoal.signal s.goal (gate c s)) = some .turn →
      r.update = .progress →
      Tail c (Turns.next c s (delivered c s v r)) (v+1) (n+19) rs xs tool →
      Tail c s v n (delivered c s v r :: rs) (window n ++ xs) tool
  | last {s : State} {v n} {r : Receipt} :
      Sigil.route SigilGoal.edges (SigilGoal.signal s.goal (gate c s)) = some .turn →
      r.update = .complete →
      Tail c s v n [delivered c s v r] (lastTool n ++ closeView (n+21) false) true

variable {c : Config} {s : State} {rs us ws : List Turns.Round} {tool : Bool} {r : Receipt}

@[coder_level 3] theorem text (path : Path c s v n rs xs) : Tail c s v n rs xs false := by
  induction path with
  | done h => exact .done h
  | more ok h _ ih => exact .more ok h ih

@[coder_level 2] theorem shape (path : Tail c s v n rs xs tool) :
    Layout n (19 * rs.length + extra tool + 2) rs.length xs := by
  induction path with
  | done => exact close_layout _
  | @last s v n r _ _ =>
    have bound := join (tool_layout n) (close_layout (n+21))
    exact bound
  | @more s v n r rs xs tool _ _ _ ih =>
    rw [List.length_cons,show 19 * (rs.length + 1) + extra tool + 2 =
      19 + (19 * rs.length + extra tool + 2) by omega,Nat.add_comm rs.length 1]
    exact join (plain_layout n) ih

@[coder_level 3] theorem delivered_ok (v : Nat) (r : Receipt)
    (ok : Sigil.route SigilGoal.edges (SigilGoal.signal s.goal (gate c s)) = some .turn) :
    Turns.Delivered c s (delivered c s v r) := by
  have owner := ((SigilGoal.routes ..).mp ok).1
  exact Turns.enabled c s v r ((SigilGoal.native_agreement _ _ owner).mp ok)

@[coder_level 3] theorem chain (path : Tail c s v n rs xs tool) : Turns.Chain c s v rs := by
  induction path with
  | done => exact .nil
  | more ok _ _ ih => exact .cons rfl (delivered_ok _ _ ok) ih
  | last ok _ => exact .cons rfl (delivered_ok _ _ ok) .nil

/-- No inference from numeric limits alone. The reachable idle state links
the logical claim ledger and the call count to this very configuration. -/
@[coder_level 2] theorem conserved (ready : Delivery.Settled c ⟨s,v⟩) :
    s.bill.calls + s.tickets.left = c.limit ∧ s.tickets.used.length = s.bill.calls := by
  obtain ⟨_,⟨_,bound⟩,_,count,_⟩ := (Session.safe c).reachable ready.1
  have idle : s.pending = false := ready.2.1
  change s.tickets.used.length = s.bill.calls + s.pending.toNat at count
  change s.tickets.left + s.tickets.used.length = c.limit at bound
  simp [idle] at count
  omega

@[coder_level 1] theorem inactive (c : Config) (p : State) (tool : r.update = .complete) :
    (posted c p r).goal.status ≠ .active := by
  simp only [posted,Goal.settle,tool]
  split
  · assumption
  · dsimp; split <;> simp_all <;> split <;> simp

@[coder_level 3] theorem payment (ready : Delivery.Settled c ⟨s,v⟩)
    (route : Sigil.route SigilGoal.edges (SigilGoal.signal s.goal (gate c s)) = some .turn) :
    let a := delivered c s v r
    let t := Turns.next c s a
    Permit c s (.send (fresh c s)) ∧ 0 < s.tickets.left ∧ s.bill.calls < c.limit ∧
    Delivery.Settled c ⟨t,v+1⟩ ∧ t.bill.calls = s.bill.calls + 1 ∧
    t.tickets.left + 1 = s.tickets.left ∧
    (r.update = .complete → t.goal.status ≠ .active) := by
  intro a t
  obtain ⟨_,permit,l,grant,_,_,post,paid⟩ := Turns.admitted c s a ready (delivered_ok v r route)
  have eq : t = posted c (dispatched s l) r := by
    simp only [t,Turns.next,advance,grant,ite_true,post]
    rfl
  have room : s.bill.calls < c.limit := permit.2.2.2.2.2.1
  have bound := (conserved ready).1
  rw [eq]
  exact ⟨permit,by omega,room,paid,rfl,(ticket_spec c s l grant).2.2.1,inactive _ _⟩

/-- A previous text settlement has used 19*k - 1 visits. If it was the
terminal singleton, add two. Zero remaining tickets still needs two sites. -/
@[coder_level 0] def used (calls : Nat) (paidTool : Bool) := 19 * calls - 1 + extra paidTool

@[coder_level 0] theorem extra_bound (b : Bool) : extra b ≤ 2 := by cases b <;> decide

@[coder_level 3] theorem suffix (ok : Range c) (ready : Delivery.Settled c ⟨s,v⟩)
    (path : Tail c s v n rs xs tool) (paidTool : Bool)
    (align : n = used s.bill.calls paidTool + 1) (terminal : paidTool = true → rs = []) :
    let t := rs.foldl (Turns.next c) s
    rs.length ≤ s.tickets.left ∧ t.bill.calls = s.bill.calls + rs.length ∧
    t.bill.calls + t.tickets.left = c.limit ∧ t.tickets.left + rs.length = s.tickets.left ∧
    xs.length ≤ 19 * s.tickets.left + 4 ∧
    used s.bill.calls paidTool + xs.length ≤ 19 * c.limit + 3 ∧
    SafeSites (cap c.limit) (used s.bill.calls paidTool) xs := by
  intro t
  obtain ⟨last,_,calls,left,_⟩ := Turns.history c s v rs ready (chain path)
  have bound := (conserved ready).1
  have final := (conserved last).1
  have prior : 0 < s.bill.calls := ready.2.2
  have extras : extra paidTool + extra tool ≤ 2 := by
    cases paidTool with
    | false => exact Nat.zero_add _ ▸ extra_bound tool
    | true =>
      obtain rfl := terminal rfl
      cases path; decide
  have form := shape path
  rw [align] at form
  have len := form.1
  have small := extra_bound tool
  have total : used s.bill.calls paidTool + xs.length ≤ 19 * c.limit + 3 := by
    unfold used; omega
  refine ⟨by omega,calls,final,left,by omega,total,prefixes form ?_⟩
  rw [(exact_cap ok).1,← len]
  have := ok.1
  omega

/-- Stop exactly after any paid continuation prefix. A completed singleton
leaves only its two terminal sites, never a further logical round. -/
@[coder_level 3] theorem split_paid (ready : Delivery.Settled c ⟨s,v⟩)
    (path : Tail c s v n (us ++ ws) xs tool) :
    ∃ pre post paid future, xs = pre ++ post ∧
      pre.length = 19 * us.length + extra paid ∧ (paid = true → ws = []) ∧
      Tail c (us.foldl (Turns.next c) s) (v+us.length) (n+pre.length) ws post future := by
  induction us generalizing s v n xs with
  | nil => exact ⟨[],xs,false,tool,rfl,rfl,by simp,path⟩
  | cons x us ih =>
    rw [List.cons_append] at path
    generalize h : x :: (us ++ ws) = rest at path
    cases path with
    | done => contradiction
    | @more _ _ _ r rs ys _ route _ tail =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj h
      have ready' := (payment (r := r) ready route).2.2.2.1
      obtain ⟨pre,post,paid,future,eq,len,stop,rem⟩ := ih ready' tail
      have size := (plain_layout n).1
      refine ⟨window n ++ pre,post,paid,future,by rw [eq,List.append_assoc],?_,stop,?_⟩
      · rw [List.length_append,List.length_cons,size]; omega
      · rw [List.foldl_cons,List.length_cons,List.length_append,size,
          show v + (us.length+1) = v+1+us.length by omega,← Nat.add_assoc n 19]
        exact rem
    | @last _ _ _ r route complete =>
      obtain ⟨rfl,empty⟩ := List.cons.inj h
      obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp empty
      have stop := (payment (r := r) ready route).2.2.2.2.2.2 complete
      exact ⟨lastTool n,_,true,false,rfl,rfl,fun _ => rfl,.done (.inl stop)⟩

@[coder_level 3] theorem stopped (ready : Delivery.Settled c ⟨s,v⟩)
    (path : Tail c s v n rs xs tool) : ticket c (rs.foldl (Turns.next c) s) = none := by
  induction path with
  | done stop => exact blocked c _ (by grind)
  | @more _ _ _ r _ _ _ route _ _ ih => exact ih (payment (r := r) ready route).2.2.2.1
  | @last _ _ _ r route complete =>
    exact blocked c _ (.inr (.inr (.inr (.inl ((payment (r := r) ready route).2.2.2.2.2.2 complete)))))

/-- Either an ordinary submission followed by zero or more continuations,
or the singleton is the very first and last turn. -/
@[coder_invariant, coder_level 3] inductive Report (c : Config) :
    Receipt → List Turns.Round → Bool → List Entry → Prop
  | ordinary {r : Receipt} {rs tool xs} : r.update = .progress →
      Tail c (first c r) 0 19 rs xs tool → Report c r rs tool (submission ++ xs)
  | singleton {r : Receipt} : r.update = .complete →
      Report c r [] true (firstTool ++ closeView 21 false)

@[coder_level 2] theorem layout (report : Report c r rs tool xs) :
    Layout 1 (1 + 19 * (1+rs.length) + extra tool) (1+rs.length) xs := by
  cases report with
  | ordinary _ tail =>
    have composed := join opening.1 (shape tail)
    rw [show 1 + 19 * (1+rs.length) + extra tool = 18 + (19 * rs.length + extra tool + 2) by omega]
    exact composed
  | singleton =>
    have composed := join opening.2 (close_layout 21)
    exact composed

@[coder_level 0] def measurement (parent : Nat) : Entry :=
  ⟨parent+1,parent,"measure","fits"⟩

@[coder_level 0] theorem children_append (xs ys : List Entry) :
    children (xs ++ ys) = children xs ++ children ys := by
  simp [children]

@[coder_level 2] theorem suffix_ids (path : Tail c s v n rs xs tool) :
    children xs = (List.range' (n+7) rs.length 19).map measurement ∧
    asks xs = List.range' (n+13) rs.length 19 := by
  induction path with
  | done => exact ⟨rfl,rfl⟩
  | last => exact ⟨rfl,rfl⟩
  | @more s v n r rs xs tool _ _ _ ih =>
    have nested : children (window n) = [measurement (n+7)] := rfl
    rw [children_append,nested,VisitBridge.append,VisitBridge.one,ih.1,ih.2,List.length_cons,
      List.range'_succ,List.range'_succ (s := n+13)]
    exact ⟨rfl,rfl⟩

/-- Parent IDs 7,26,... and logical request sites 13,32,... are global
positions, even with the final singleton. No extra ask pays for its tools. -/
@[coder_level 2] theorem serials (report : Report c r rs tool xs) :
    children xs = (List.range' 7 (1+rs.length) 19).map measurement ∧
    asks xs = List.range' 13 (1+rs.length) 19 := by
  cases report with
  | singleton => exact ⟨rfl,rfl⟩
  | ordinary _ tail =>
    have nested : children submission = [measurement 7] := rfl
    have ask : asks submission = [13] := rfl
    obtain ⟨cs,qs⟩ := suffix_ids tail
    rw [children_append,nested,VisitBridge.append,ask,cs,qs,Nat.add_comm 1,
      List.range'_succ,List.range'_succ (s := 13)]
    exact ⟨rfl,rfl⟩

@[coder_invariant, coder_level 3] def Certificate (c : Config) (t : State) (turns : Nat)
    (tool : Bool) (xs : List Entry) : Prop :=
  t.bill.calls = turns ∧ t.tickets.used.length = turns ∧ turns + t.tickets.left = c.limit ∧
  Balanced t ∧ ticket c t = none ∧ nativeTicket c t = none ∧
  Layout 1 (1 + 19 * turns + extra tool) turns xs ∧
  xs.length ≤ 19 * c.limit + 3 ∧ xs.length ≤ cap c.limit ∧ cap c.limit ≤ maxVisits ∧
  SafeSites (cap c.limit) 0 xs

@[coder_level 4] theorem certified (ok : Range c) (admit : Admissible c)
    (grant : (ticket c (initial c)).isSome = true) (report : Report c r rs tool xs) :
    Permit c (initial c) (.send (key c 1)) ∧
    Certificate c (rs.foldl (Turns.next c) (first c r)) (1+rs.length) tool xs := by
  obtain ⟨permit,⟨p,_,post⟩,ready,one⟩ := submit (r := r) admit grant
  have form := layout report
  have host : Turns.Chain c (first c r) 0 rs ∧
      ticket c (rs.foldl (Turns.next c) (first c r)) = none := by
    cases report with
    | ordinary _ tail => exact ⟨chain tail,stopped ready tail⟩
    | singleton done =>
      simp [step] at post
      have stop : (first c r).goal.status ≠ .active := by rw [← post.2]; exact inactive c p done
      exact ⟨.nil,blocked c _ (.inr (.inr (.inr (.inl stop))))⟩
  obtain ⟨last,bal,count,_⟩ := Turns.history c _ _ _ ready host.1
  obtain ⟨bound,charged⟩ := conserved last
  rw [one] at count
  rw [count] at bound charged
  have len := form.1
  have small := extra_bound tool
  obtain ⟨alloc,legal⟩ := exact_cap ok
  have := ok.1
  refine ⟨permit,count,charged,bound,bal,host.2,(native_agrees c last.1).symm.trans host.2,
    form,by omega,by omega,legal,prefixes form ?_⟩
  omega

/-- The `n=19` alignment here is obtained by opening the report, not by
assigning a second independent activation budget at each payment. -/
@[coder_level 4] theorem every_payment (ok : Range c) (admit : Admissible c)
    (grant : (ticket c (initial c)).isSome = true) (plain : r.update = .progress)
    (path : Tail c (first c r) 0 19 (us ++ ws) xs tool) :
    let t := us.foldl (Turns.next c) (first c r)
    Delivery.Settled c ⟨t,us.length⟩ ∧ t.bill.calls = 1 + us.length ∧
    t.bill.calls + t.tickets.left = c.limit ∧ ws.length ≤ t.tickets.left ∧
    ∃ pre post paid, submission ++ xs = pre ++ post ∧ pre.length = used t.bill.calls paid ∧
      post.length ≤ 19 * t.tickets.left + 4 ∧ SafeSites (cap c.limit) pre.length post ∧
      (paid = true → ws = [] ∧ post = closeView (pre.length+1) false) ∧
      SafeSites (cap c.limit) 0 pre := by
  intro t
  have whole := (certified ok admit grant (.ordinary plain path)).2
  obtain ⟨_,_,_,_,_,_,_,_,_,_,safety⟩ := whole
  obtain ⟨_,_,ready,one⟩ := submit (r := r) admit grant
  obtain ⟨firsts,_⟩ := Turns.split c _ _ us ws (chain path)
  obtain ⟨settled,_,count,_⟩ := Turns.history c _ _ us ready firsts
  obtain ⟨front,back,paid,future,eq,len,stop,rem⟩ := split_paid ready path
  rw [one] at count
  have index : 19 + front.length = used t.bill.calls paid + 1 := by
    unfold used t; rw [count,len]; omega
  have size : (submission ++ front).length = used t.bill.calls paid := by
    rw [List.length_append,opening.1.1]; omega
  obtain ⟨room,_,_,_,bound,_,safe⟩ := suffix ok settled rem paid index stop
  rw [Nat.zero_add] at settled
  refine ⟨settled,count,(conserved settled).1,room,submission ++ front,back,paid,
    by rw [eq,List.append_assoc],size,bound,by rw [size]; exact safe,?_,?_⟩
  · intro yes
    have done := stop yes
    subst ws
    cases rem
    exact ⟨rfl,by rw [size,← index]⟩
  · intro left e right split
    apply safety left e (right ++ back)
    rw [eq,← List.append_assoc,split,List.append_assoc,List.cons_append]

/-- Replay just the single shared length guard. Return the first required
entry refused, not a fabricated Rust visit or an outcome for a failed node. -/
@[coder_level 1] def denied (limit used : Nat) : List Entry → Option Entry
  | [] => none
  | e :: rest => if blockedAt limit used then some e else denied limit (used+1) rest

@[coder_level 1] theorem compose (limit used : Nat) (xs ys : List Entry) :
    denied limit used (xs ++ ys) =
      (denied limit used xs).orElse (fun _ => denied limit (used+xs.length) ys) := by
  induction xs generalizing used with
  | nil => rfl
  | cons e xs ih =>
    rw [List.cons_append,denied,denied]
    cases h : blockedAt limit used
    · simp [ih,show used + 1 + xs.length = used + (xs.length+1) by omega]
    · rfl

@[coder_level 1] theorem free_iff {limit used : Nat} (le : used ≤ limit) :
    denied limit used xs = none ↔ used + xs.length ≤ limit := by
  induction xs generalizing used with
  | nil => simp [denied,le]
  | cons e xs ih =>
    rw [denied,List.length_cons]; split
    · rename_i h; simp only [blockedAt,decide_eq_true_eq] at h; simp; omega
    · rename_i h; simp only [blockedAt,decide_eq_true_eq] at h
      rw [ih (by omega)]; omega

@[coder_level 1] theorem first_denied {limit used : Nat} {e : Entry}
    (eq : used + xs.length = limit) (ys : List Entry) :
    denied limit used (xs ++ e :: ys) = some e := by
  rw [compose,(free_iff (by omega : used ≤ limit)).mpr (Nat.le_of_eq eq),eq]
  simp [denied,blockedAt]

@[coder_level 0] def roots (xs : List Entry) := xs.filter fun e => e.frame == 0

@[coder_level 0] theorem partition (xs : List Entry) :
    (roots xs).length + (children xs).length = xs.length := by
  unfold roots children
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    simp only [bne] at ih
    cases h : e.frame == 0 <;> simp only [List.filter_cons,bne,h,Bool.not_true,Bool.not_false,
      Bool.false_eq_true,↓reduceIte,List.length_cons] <;> omega

/-- Ignoring nested calls underallocates by exactly one visit per turn,
even on this no-summary path. No activation happens at callback return. -/
@[coder_level 2] theorem undercount (report : Report c r rs tool xs) :
    (roots xs).length + (1+rs.length) = xs.length ∧
    denied (roots xs).length 0 xs ≠ none ∧
    denied (xs.length-1) 0 xs ≠ none ∧ denied xs.length 0 xs = none ∧
    (tool = true → denied (1 + 19 * (1+rs.length)) 0 xs ≠ none) := by
  have count := partition xs
  obtain ⟨len,_,depth,_⟩ := layout report
  rw [depth] at count
  simp only [free_iff (Nat.zero_le _),ne_eq]
  refine ⟨count,by omega,by omega,by omega,?_⟩
  intro h; subst tool; change xs.length = 1 + 19 * (1+rs.length) + 2 at len; omega

/-- Direct interface for `VisitBridge.Path`, without a new list of assumed
per-turn permissions, or a bound on the fuel posed as an input. -/
@[coder_level 4] theorem clean (ok : Range c) (admit : Admissible c)
    (grant : (ticket c (initial c)).isSome = true) (plain : r.update = .progress)
    (path : Path c (first c r) 0 19 rs xs) :
    let log := submission ++ xs
    let t := rs.foldl (Turns.next c) (first c r)
    log.length = 1 + 19 * t.bill.calls ∧ (children log).length = t.bill.calls ∧
    t.bill.calls + t.tickets.left = c.limit ∧ log.length ≤ 1 + 19 * c.limit ∧
    SafeSites (cap c.limit) 0 log ∧ denied (cap c.limit) 0 log = none := by
  intro log t
  obtain ⟨count,_,bound,_,_,_,form,_,fuel,_,safe⟩ :=
    (certified ok admit grant (.ordinary plain (text path))).2
  have len : log.length = 1 + 19 * (1+rs.length) := form.1
  have calls : t.bill.calls = 1 + rs.length := count
  rw [calls]
  exact ⟨len,form.2.2.1,bound,by omega,safe,(free_iff (Nat.zero_le _)).mpr (by rw [Nat.zero_add]; exact fuel)⟩

/-- If the tool is already the submission, there is no plain-text head.
The last two sites start at ID 21, even if the only ticket is now spent. -/
@[coder_level 4] theorem solo (ok : Range c) (admit : Admissible c)
    (grant : (ticket c (initial c)).isSome = true) (done : r.update = .complete) :
    let t := first c r
    Certificate c t 1 true (firstTool ++ closeView 21 false) ∧
    firstTool.length = used t.bill.calls true ∧ t.goal.status ≠ .active ∧
    t.tickets.left + 1 = c.limit ∧ SafeSites (cap c.limit) firstTool.length (closeView 21 false) := by
  intro t
  obtain ⟨_,⟨p,_,post⟩,ready,count⟩ := submit (r := r) admit grant
  have cert := (certified ok admit grant (.singleton done)).2
  have bound := (conserved ready).1
  simp [step] at post
  have off : t.goal.status ≠ .active := by unfold t; rw [← post.2]; exact inactive _ _ done
  have size : firstTool.length = used t.bill.calls true := by unfold t; rw [count]; rfl
  have ending : Tail c t 0 21 [] (closeView 21 false) false := .done (.inl off)
  have align : 21 = used t.bill.calls true + 1 := by rw [← size]; rfl
  have safe := (suffix ok ready ending true align (fun _ => rfl)).2.2.2.2.2.2
  exact ⟨cert,size,off,by unfold t; omega,by rw [size]; exact safe⟩

/-- The reviewed class needs no more than 22 activations per *configured*
turn even at the shortest valid limit. Not a replacement runtime policy. -/
@[coder_level 1] theorem uniform {t k} (cert : Certificate c t k tool xs) (ok : Range c) :
    xs.length ≤ 22 * c.limit ∧ 22 * c.limit ≤ cap c.limit ∧
    denied (22 * c.limit) 0 xs = none := by
  obtain ⟨_,_,_,_,_,_,_,bound,_⟩ := cert
  have pos := ok.1
  rw [(exact_cap ok).1,free_iff (Nat.zero_le _)]
  omega

namespace Demo

@[coder_level 0] def oneTurn : Config := {fixture 100 with limit := 1}
@[coder_level 1] def plainLog := submission ++ closeView 19 false
@[coder_level 1] def toolLog := firstTool ++ closeView 21 false
@[coder_level 1] def mixedLog := submission ++ (lastTool 19 ++ closeView 40 false)

@[coder_level 4] theorem one_paid :
    let c := oneTurn
    let r := measured .progress
    let u := measured .complete
    let t := first c r
    let z := first c u
    Path c t 0 19 [] (closeView 19 false) ∧ Report c u [] true toolLog ∧
    Certificate c t 1 false plainLog ∧ Certificate c z 1 true toolLog ∧
    t.tickets.left = 0 ∧ z.tickets.left = 0 ∧ t.goal.status = .active ∧
    z.goal.status = .complete ∧ t.goal.used = 27 ∧ z.goal.used = 27 ∧
    SafeSites (cap c.limit) 18 (closeView 19 false) ∧
    SafeSites (cap c.limit) 20 (closeView 21 false) := by
  intro c r u t z
  have ok : Range c := ⟨by decide,by decide⟩
  have admit : Admissible c := by simp [c,oneTurn,fixture,Admissible,Option.mem_def]
  have grant : (ticket c (initial c)).isSome = true := rfl
  have path : Path c t 0 19 [] (closeView 19 false) := .done (.inr (.inl (Nat.le_refl 1)))
  have plain := (certified ok admit grant (.ordinary (r := r) rfl (text path))).2
  have single := solo (r := u) ok admit grant rfl
  have safe := suffix ok (submit (r := r) admit grant).2.2.1 (text path) false rfl (fun _ => rfl)
  exact ⟨path,.singleton rfl,plain,single.1,rfl,rfl,rfl,rfl,rfl,rfl,safe.2.2.2.2.2.2,single.2.2.2.2⟩

/-- Tight uniform factor: even 21 misses the final queue in a reachable
one-turn run. The actual 128 policy leaves ample slack on this shape. -/
@[coder_level 3] theorem tight (factor : Nat)
    (covers : ∀ (cfg : Config) (t : State) (k : Nat) (b : Bool) (log : List Entry),
      Range cfg → Certificate cfg t k b log → denied (factor * cfg.limit) 0 log = none) :
    22 ≤ factor := by
  have fit := covers oneTurn _ _ _ _ ⟨by decide,by decide⟩ one_paid.2.2.2.1
  rw [free_iff (Nat.zero_le _)] at fit
  change 0 + 22 ≤ factor * 1 at fit
  omega

@[coder_level 4] theorem two_paid :
    let cfg := {fixture 100 with limit := 2}
    let r := measured .progress
    let u := measured .complete
    let s := first cfg r
    let a := delivered cfg s 0 u
    let t := Turns.next cfg s a
    Report cfg r [a] true mixedLog ∧ Certificate cfg t 2 true mixedLog ∧
    s.tickets.left = 1 ∧ t.tickets.left = 0 ∧ t.goal.used = 54 ∧ t.goal.status = .complete ∧
    SafeSites (cap cfg.limit) 18 (lastTool 19 ++ closeView 40 false) ∧
    SafeSites (cap cfg.limit) 39 (closeView 40 false) := by
  intro cfg r u s a t
  have ok : Range cfg := ⟨by decide,by decide⟩
  have admit : Admissible cfg := by simp [cfg,fixture,Admissible,Option.mem_def]
  have grant : (ticket cfg (initial cfg)).isSome = true := rfl
  have ready := (submit (r := r) admit grant).2.2.1
  have tail : Tail cfg s 0 19 [a] (lastTool 19 ++ closeView 40 false) true := .last rfl rfl
  have report : Report cfg r [a] true mixedLog := .ordinary rfl tail
  have rem := suffix ok ready tail false rfl (by simp)
  have last := (payment (r := u) ready rfl).2.2.2.1
  have done : Tail cfg t 1 40 [] (closeView 40 false) false :=
    .done (.inl (show Goal.Status.complete ≠ .active by decide))
  have endSafe := suffix ok last done true rfl (by simp)
  exact ⟨report,(certified ok admit grant report).2,rfl,rfl,rfl,rfl,
    rem.2.2.2.2.2.2,endSafe.2.2.2.2.2.2⟩

@[coder_level 1] theorem pinpoints :
    denied 7 0 plainLog = some ⟨8,7,"measure","fits"⟩ ∧
    denied (roots plainLog).length 0 plainLog = some (root 20 "queue" "done") ∧
    denied 20 0 plainLog = none ∧ denied 20 0 toolLog = some (root 21 "final" "ready") ∧
    denied 21 0 toolLog = some (root 22 "queue" "done") ∧ denied 22 0 toolLog = none ∧
    denied (roots mixedLog).length 0 mixedLog = some (root 40 "final" "ready") ∧
    denied 40 0 mixedLog = some (root 41 "queue" "done") ∧ denied 41 0 mixedLog = none ∧
    denied 39 18 (lastTool 19 ++ closeView 40 false) = some (root 40 "final" "ready") ∧
    denied 39 0 (lastTool 19 ++ closeView 40 false) = none := by decide

@[coder_level 0] theorem limits :
    cap 0 = 0 ∧ cap 1 = 128 ∧ cap 65535 = 8388480 ∧ cap 65536 = 8388608 ∧
    cap 65537 = 8388608 ∧ allocation (2^32-1) 65536 = 8388608 ∧
    19 * 65536 + 3 = 1245187 ∧ 1245187 < cap 65536 := by decide

end Demo
end Coder.System.VisitFuel
