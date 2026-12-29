import Coder.Connection
import Coder.CoreContext
import Coder.Sigil.Projection

/-! Structural context only. Envelope references resolve in a fixed host
catalog. Untrusted prose can change neither an envelope's kind nor its
reference. A summary is NOT an oracle for reconstructing a tool pair.
The protected suffix is never input to any shortening pass. -/
namespace Coder.System.ViewPairs
open CoreContext (Item)
open SigilCompaction (Trigger)

@[coder_level 1] structure Catalog where
  kind : Nat → Connection.Item
  size : Nat → Nat
  result : Nat → Option CoreContext.Result
  evidence : Nat → List Nat
  tail : List Nat
  cut : Pairs.Boundary

-- An opaque prose item cannot become a projectable result by supplying
-- candidate metadata. Normalized result metadata comes from the host.
@[coder_level 1] def load (c : Catalog) (k : Nat) : Item :=
  ⟨k,c.size k,match c.kind k with | .result _ => c.result k | _ => none⟩

@[coder_level 1] def protect (c : Catalog) (k : Nat) : Bool :=
  match c.kind k with
  | .user _ | .call _ | .result _ => true
  | _ => !(c.evidence k).isEmpty

@[coder_level 1] def pins (c : Catalog) (xs : List Nat) := xs.filter (protect c)
@[coder_level 0] def refs (xs : List Item) := xs.map Item.envelope
@[coder_level 0] def size (xs : List Item) := (xs.map Item.chars).sum
@[coder_level 1] def events (c : Catalog) (id : Nat) (xs : List Nat) :=
  Connection.events id (xs.map c.kind)

variable (c : Catalog)

@[coder_level 1] theorem load_refs (xs : List Nat) : refs (xs.map (load c)) = xs := by
  simp [refs,List.map_map,Function.comp_def,load]

-- The check is on references, not counts, sets of IDs or slot verdicts.
-- In particular all prompt barriers and all duplicate occurrences survive.
@[coder_level 2] theorem filter_events (id : Nat) (xs : List Nat) :
    events c id (pins c xs) = events c id xs := by
  induction xs with
  | nil => rfl
  | cons k xs ih =>
    unfold events pins Connection.events at *
    by_cases keep : protect c k = true
    · simp [keep,List.filterMap_cons,ih]
    · simp only [List.filter_cons,keep,Bool.false_eq_true,↓reduceIte,List.map_cons,List.filterMap_cons,ih]
      cases e : c.kind k <;> first | rfl | simp [protect,e] at keep

@[coder_level 2] theorem filter_evidence (xs : List Nat) :
    (pins c xs).flatMap c.evidence = xs.flatMap c.evidence := by
  induction xs with
  | nil => rfl
  | cons k xs ih =>
    unfold pins at *
    by_cases h : protect c k = true
    · simp [h,ih]
    · have empty : c.evidence k = [] := by
        unfold protect at h; split at h <;> simp_all
      simp [h,ih,empty]

@[coder_level 1] inductive View where
  | full | projected | compacted (prefixRows : List Nat)

@[coder_level 1] structure State where
  full : List Nat
  view : View := .full
  recalled : Bool := false
  forced : Bool := false

@[coder_level 1] def selected (s : State) : List Nat :=
  match s.view with | .compacted xs => xs | _ => s.full

@[coder_level 2] def front (s : State) : List Item :=
  match s.view with
  | .projected => CoreContext.project (Pairs.eligible c.cut) (s.full.map (load c))
  | _ => (selected s).map (load c)

@[coder_level 2] def render (s : State) := front c s ++ c.tail.map (load c)

@[coder_level 2] theorem enveloped (s : State) : refs (front c s) = selected s := by
  unfold front
  cases h : s.view with
  | projected =>
    have eq := CoreContext.pairing (Pairs.eligible c.cut) (s.full.map (load c))
    rw [selected,h]; exact eq.trans (load_refs c _)
  | _ => exact load_refs c _

@[coder_level 2] theorem projection (xs : List Nat) :
    let p : State := ⟨xs,.projected,false,false⟩
    size (render c p) ≤ size (render c {full := xs}) ∧
    (Pairs.eligible c.cut = false → render c p = render c {full := xs}) := by
  intro p
  constructor
  · simp only [size,render,List.map_append,List.sum_append]
    exact Nat.add_le_add_right (CoreContext.bounded _ _) _
  · intro blocked; simp [render,front,p,blocked,CoreContext.fallback,selected]

-- Even a result chosen for shortening keeps its normalized metadata.
-- Pairing alone says only that envelope identifiers survive.
@[coder_level 2] theorem metadata (closed : Bool) (xs : List Item) :
    (CoreContext.project closed xs).map (fun i => (i.envelope,i.result)) =
      xs.map (fun i => (i.envelope,i.result)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [CoreContext.project,List.map_cons,ih]
    unfold CoreContext.step; split <;> first | rfl | split <;> rfl

-- Projected text can be smaller; an evidence-bearing result must still
-- resolve to the same catalog metadata at the same protected occurrence.
@[coder_level 1] def records (xs : List Item) :=
  (xs.map (fun i => (i.envelope,i.result))).filter fun row => protect c row.1

@[coder_level 1] theorem originals (xs : List Nat) :
    records c (xs.map (load c)) = (pins c xs).map (fun k => (k,(load c k).result)) := by
  induction xs with
  | nil => rfl
  | cons k xs ih =>
    unfold records pins at *
    have key : (load c k).envelope = k := rfl
    cases h : protect c k <;> simp [key,h] <;> simpa only [List.map_map] using ih

@[coder_level 3] theorem record_order (s : State) :
    records c (front c s) = (pins c (selected s)).map (fun k => (k,(load c k).result)) := by
  unfold front
  cases h : s.view with
  | projected =>
    rw [selected,h]; unfold records; rw [metadata]; exact originals c _
  | _ => exact originals c _

-- Strict inequality at the individual Core result boundary as well as
-- at compaction: a tie or expansion never changes that raw row.
@[coder_level 1] theorem not_smaller (closed : Bool) (i : Item) (later : List CoreContext.Result)
    (r : CoreContext.Result) (slot : i.result = some r) (large : i.chars ≤ r.candidate) :
    CoreContext.step closed i later = i := by
  have unchanged := CoreContext.fresh {r with size := i.chars} later closed (.inr (.inr large))
  simp [CoreContext.step,slot,unchanged]

@[coder_invariant, coder_level 3] def Valid (initial : List Nat) (s : State) : Prop :=
  pins c s.full = pins c initial ∧ pins c (selected s) = pins c initial

-- No assumption that initial is well formed. Even an unmatched occurrence
-- must stay unmatched. The tail survives as literal full items, not just IDs.
@[coder_invariant, coder_level 3] def Preserved (initial : List Nat) (out : List Item) : Prop :=
  (∃ pre, out = pre ++ c.tail.map (load c) ∧ pins c (refs pre) = pins c initial ∧
    records c pre = records c (initial.map (load c))) ∧
  (refs out).flatMap c.evidence = (initial ++ c.tail).flatMap c.evidence ∧
  ∀ id, let original := events c id (initial ++ c.tail)
        let shown := events c id (refs out)
        shown = original ∧ Pairs.scan shown = Pairs.scan original ∧
        (Pairs.scan shown).slots.map Pairs.reopen = (Pairs.scan original).slots ∧
        (Pairs.scan shown).slots.count .saved + (Pairs.scan shown).available +
          (Pairs.scan shown).discarded = original.count .result

variable {initial : List Nat} {s t : State}

@[coder_level 3] theorem preserved (ok : Valid c initial s) : Preserved c initial (render c s) := by
  have eq : pins c (refs (render c s)) = pins c (initial ++ c.tail) := by
    have same := ok.2
    change (selected s).filter (protect c) = _ at same
    have word : refs (render c s) = selected s ++ c.tail := by
      unfold render refs; rw [List.map_append]
      change refs (front c s) ++ refs (c.tail.map (load c)) = _
      rw [enveloped,load_refs]
    rw [word]; unfold pins; rw [List.filter_append,List.filter_append,same]; rfl
  refine ⟨⟨front c s,rfl,by rw [enveloped]; exact ok.2,?_⟩,?_,?_⟩
  · rw [record_order,originals,ok.2]
  · rw [← filter_evidence c,eq,filter_evidence]
  · intro id original shown
    have eventsEq : shown = original := by
      unfold shown original; rw [← filter_events c,eq,filter_events]
    rw [eventsEq]; exact ⟨rfl,rfl,Pairs.idempotent _,Pairs.conservation _⟩

-- Manual and overflow offers have separate eligibility. A compacted
-- prefix is not a checkpoint. Use only the host batch usability field;
-- this consumer neither creates authority nor re-evaluates any charge.
@[coder_level 1] structure Offer where
  trigger : Trigger
  batch : Compaction.Batch
  snapshot : List Item
  proposed : List Nat

@[coder_level 1] inductive Choice where
  | full | project | recall (marker : Bool)
  | edit (expected proposed : List Nat)
  | compact (offer : Offer)

@[coder_level 2] def route (s : State) (limit : Nat) : SigilCompaction.Context :=
  let mode := match s.view with | .projected => SigilCompaction.Mode.projected | _ => .full
  let full := render c {s with view := .full}
  ⟨mode,s.forced,decide (limit < size full),decide (size (render c s) ≤ limit)⟩

@[coder_level 2] def smaller (s : State) (o : Offer) :=
  decide (size (render c {s with view := .compacted o.proposed}) < size (render c s))

@[coder_level 3] def replacement (s : State) (o : Offer) :=
  Compaction.replace o.batch (o.snapshot == render c s) (smaller c s o) (selected s) o.proposed

@[coder_level 3] def compact (s : State) (limit : Nat) (o : Offer) : Option State :=
  let new := replacement c s o
  let cfg := route c s limit
  if SigilCompaction.eligible cfg o.trigger && Pairs.eligible c.cut &&
      new != selected s && pins c new == pins c (selected s) then
    let change := if o.trigger == .overflow then SigilCompaction.Event.forcedReplacement
                  else .automaticReplacement
    some {s with view := .compacted new,forced := (SigilCompaction.update cfg change).latched}
  else none

-- Only an explicit edit can change the retained Full prefix. A summary
-- never becomes the new Full source. Restoring Full bypasses no size gate.
@[coder_level 3] def plan (s : State) (limit : Nat) : Choice → Option State
  | .full => some {s with view := .full}
  | .project => some {s with view := .projected}
  | .recall marker => if SigilProjection.mayRecall s.recalled marker then
      some {s with view := .full,recalled := true} else none
  | .edit old new => if old == s.full && pins c new == pins c s.full then
      some {s with full := new,view := .full} else none
  | .compact o => compact c s limit o

-- The failure outcome contains no wire image. Even a formerly valid
-- view may be too large under the new limit, so never silently resend it.
@[coder_level 3] def attempt (s : State) (limit : Nat) (a : Choice) : State × Option (List Item) :=
  match plan c s limit a with
  | none => (s,none)
  | some u => if size (render c u) ≤ limit then (u,some (render c u)) else (s,none)

variable {n : Nat} {o : Offer} {a : Choice} {out : List Item}

@[coder_level 2] theorem refused (s : State) (n : Nat) (a : Choice) :
    (attempt c s n a).2 = none → attempt c s n a = (s,none) := by
  unfold attempt; split
  · simp
  · split <;> simp

@[coder_level 3] theorem failure (s : State) (n : Nat) (o : Offer)
    (bad : o.batch.usable = false ∨ o.snapshot ≠ render c s ∨
      size (render c s) ≤ size (render c {s with view := .compacted o.proposed})) :
    replacement c s o = selected s ∧ attempt c s n (.compact o) = (s,none) := by
  have same : replacement c s o = selected s := by
    apply Compaction.preserve
    simpa [smaller] using bad
  exact ⟨same,by simp [attempt,plan,compact,same]⟩

@[coder_level 3] theorem replaced (hit : compact c s n o = some t) :
    o.batch.usable ∧ o.snapshot = render c s ∧
    size (render c {s with view := .compacted o.proposed}) < size (render c s) ∧
    SigilCompaction.eligible (route c s n) o.trigger ∧
    c.cut .pending = false ∧ c.cut .result = false ∧
    t.full = s.full ∧ t.recalled = s.recalled ∧ t.view = .compacted o.proposed ∧
    pins c (selected t) = pins c (selected s) ∧
    t.forced = (s.forced || o.trigger == .overflow) := by
  simp only [compact,Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at hit
  split at hit
  · rename_i guard
    obtain ⟨⟨⟨eligible,cut⟩,diff⟩,same⟩ := guard
    obtain ⟨pending,result,_⟩ := (Pairs.eligible_iff _).mp cut
    have pass : o.batch.usable = true ∧ o.snapshot = render c s ∧ smaller c s o = true := by
      unfold replacement Compaction.replace at diff
      split at diff
      · rename_i ok; simpa [and_assoc] using ok
      · contradiction
    obtain ⟨usable,current,shrink⟩ := pass
    have accepted : replacement c s o = o.proposed := by
      simp [replacement,Compaction.replace,usable,current,shrink]
    cases hit
    refine ⟨usable,current,of_decide_eq_true shrink,eligible,pending,result,rfl,rfl,
      congrArg View.compacted accepted,same,?_⟩
    cases et : o.trigger <;> simp [SigilCompaction.update,route]
  · contradiction

@[coder_level 3] theorem planned (ok : Valid c initial s) (hit : plan c s n a = some t) :
    Valid c initial t ∧ (s.recalled → t.recalled) ∧ (s.forced → t.forced) := by
  cases a with
  | full | project =>
    cases hit; exact ⟨⟨ok.1,ok.1⟩,id,id⟩
  | «recall» marker =>
    simp only [plan] at hit; split at hit
    · cases hit; exact ⟨⟨ok.1,ok.1⟩,fun _ => rfl,id⟩
    · contradiction
  | edit old new =>
    simp only [plan] at hit; split at hit
    · rename_i guard
      have same := beq_iff_eq.mp (Bool.and_eq_true _ _ |>.mp guard).2
      cases hit; exact ⟨⟨same.trans ok.1,same.trans ok.1⟩,id,id⟩
    · contradiction
  | compact o =>
    obtain ⟨_,_,_,_,_,_,full,latch,_,same,lock⟩ := replaced c hit
    exact ⟨⟨by rw [full]; exact ok.1,same.trans ok.2⟩,fun h => latch.trans h,fun h => by simp [lock,h]⟩

-- Structural lower bound, not a token estimate. A paired result may be
-- shortened, but even the cheaper of its two sizes is still pinned.
@[coder_level 1] def weight (k : Nat) :=
  let i := load c k
  match i.result with | none => i.chars | some r => min i.chars r.candidate

@[coder_level 2] def minimum (initial : List Nat) :=
  ((pins c initial).map (weight c)).sum + size (c.tail.map (load c))

@[coder_level 1] theorem weight_le (b : Bool) (k : Nat) (later : List CoreContext.Result) :
    weight c k ≤ (CoreContext.step b (load c k) later).chars := by
  simp only [weight,CoreContext.step]
  cases (load c k).result with
  | none => exact Nat.le_refl _
  | some r => simp; split
              · exact Nat.min_le_left ..
              · exact Nat.min_le_right ..

@[coder_level 2] theorem lower (b : Bool) (xs : List Nat) :
    ((pins c xs).map (weight c)).sum ≤ size (CoreContext.project b (xs.map (load c))) := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons k xs ih =>
    simp only [pins,size,List.filter_cons,List.map_cons,CoreContext.project,List.sum_cons] at ih ⊢
    split
    · exact Nat.add_le_add (weight_le c _ k _) ih
    · exact Nat.le_trans ih (Nat.le_add_left _ _)

@[coder_level 3] theorem bound (ok : Valid c initial s) : minimum c initial ≤ size (render c s) := by
  have fit : ((pins c (selected s)).map (weight c)).sum ≤ size (front c s) := by
    unfold front
    cases h : s.view with
    | projected => rw [selected,h]; exact lower c _ _
    | _ => simpa only [CoreContext.fallback] using lower c false (selected s)
  rw [ok.2] at fit
  simp only [render,size,List.map_append,List.sum_append,minimum]
  exact Nat.add_le_add_right fit _

@[coder_level 2] theorem issued (hit : (attempt c s n a).2 = some out) :
    plan c s n a = some (attempt c s n a).1 ∧ out = render c (attempt c s n a).1 ∧ size out ≤ n := by
  unfold attempt at hit ⊢
  split at hit
  · contradiction
  · rename_i u h
    rw [h]; split at hit
    · rename_i fit; cases hit; simp [fit]
    · contradiction

@[coder_invariant, coder_level 3] def Safe (initial : List Nat) (s : State) (limit : Nat) (a : Choice) : Prop :=
  let (t,published) := attempt c s limit a
  Valid c initial t ∧ (s.recalled → t.recalled) ∧ (s.forced → t.forced) ∧
  match published with
  | none => t = s
  | some out => out = render c t ∧ Preserved c initial out ∧ minimum c initial ≤ size out ∧ size out ≤ limit

@[coder_level 3] theorem one (ok : Valid c initial s) (n : Nat) (a : Choice) : Safe c initial s n a := by
  unfold Safe
  cases e : attempt c s n a with
  | mk u published =>
    cases published with
    | none =>
      have eq := refused c s n a (by rw [e])
      rw [e] at eq; cases eq; exact ⟨ok,id,id,rfl⟩
    | some out =>
      have record : (attempt c s n a).2 = some out := by rw [e]
      have info := issued c record
      rw [e] at info
      obtain ⟨hit,image,fits⟩ := info
      obtain ⟨valid,used,latch⟩ := planned c ok hit
      change out = render c u at image; subst out
      exact ⟨valid,used,latch,rfl,preserved c valid,bound c valid,fits⟩

@[coder_level 3] theorem impossible (ok : Valid c initial s) (short : n < minimum c initial) (a : Choice) :
    attempt c s n a = (s,none) := by
  apply refused
  cases h : (attempt c s n a).2 with
  | none => rfl
  | some out =>
    obtain ⟨hit,image,fits⟩ := issued c h
    rw [image] at fits
    exact (Nat.not_le_of_lt short (Nat.le_trans (bound c (planned c ok hit).1) fits)).elim

-- Equality fits the outer bound. Replacement, by contrast, requires a
-- strict decrease. A projection failure does not send an old Full image.
@[coder_level 2] theorem edge (s : State) (n : Nat) :
    let u := {s with view := View.projected}
    (attempt c s n .project = (s,none) ↔ n < size (render c u)) ∧
    attempt c s (size (render c u)) .project = (u,some (render c u)) := by
  intro u; simp [u,attempt,plan]

@[coder_level 2] theorem bad_edit (s : State) (n : Nat) (old new : List Nat)
    (bad : old ≠ s.full ∨ pins c new ≠ pins c s.full) :
    attempt c s n (.edit old new) = (s,none) := by
  rcases bad with h|h <;> simp [attempt,plan,h]

@[coder_level 2] theorem bad_summary (s : State) (n : Nat) (o : Offer)
    (bad : pins c o.proposed ≠ pins c (selected s)) : attempt c s n (.compact o) = (s,none) := by
  cases h : compact c s n o with
  | none => simp [attempt,plan,h]
  | some u =>
    obtain ⟨_,_,_,_,_,_,_,_,view,same,_⟩ := replaced c h
    rw [selected,view] at same
    exact (bad same).elim

@[coder_level 1] structure Request where
  limit : Nat
  choice : Choice

@[coder_level 3] def run (s : State) (xs : List Request) :=
  xs.foldl (fun u x => (attempt c u x.limit x.choice).1) s

@[coder_level 3] def deliveries (s : State) : List Request → List (Option (List Item))
  | [] => []
  | x :: xs => let (u,out) := attempt c s x.limit x.choice
               out :: deliveries u xs

@[coder_level 2] theorem split (s : State) (xs ys : List Request) :
    run c s (xs ++ ys) = run c (run c s xs) ys ∧
    deliveries c s (xs ++ ys) = deliveries c s xs ++ deliveries c (run c s xs) ys := by
  refine ⟨List.foldl_append,?_⟩
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => simp only [List.cons_append,deliveries,ih]; rfl

@[coder_level 3] theorem suffix (ok : Valid c initial s) (xs : List Request) :
    Valid c initial (run c s xs) ∧ (s.recalled → (run c s xs).recalled) ∧
    (s.forced → (run c s xs).forced) := by
  induction xs generalizing s with
  | nil => exact ⟨ok,id,id⟩
  | cons x xs ih =>
    obtain ⟨valid,used,latch,_⟩ := one c ok x.limit x.choice
    obtain ⟨last,more,stay⟩ := ih valid
    exact ⟨last,fun h => more (used h),fun h => stay (latch h)⟩

-- Every attempted output, not just the endpoint. Failed entries remain
-- visible at their actual position and leave the suffix on the old state.
@[coder_level 3] theorem history (initial : List Nat) (xs : List Request) :
    let s : State := {full := initial}
    let t := run c s xs
    Valid c initial t ∧ Preserved c initial (render c t) ∧
    ∀ pre q post, xs = pre ++ q :: post →
      let u := run c s pre
      let (v,out) := attempt c u q.limit q.choice
      Safe c initial u q.limit q.choice ∧ t = run c v post ∧
      deliveries c s xs = deliveries c s pre ++ out :: deliveries c v post := by
  intro s t
  have ok : Valid c initial s := ⟨rfl,rfl⟩
  have good := (suffix c ok xs).1
  refine ⟨good,preserved c good,?_⟩
  intro pre q post word u
  refine ⟨one c (suffix c ok pre).1 _ _,?_,?_⟩
  · unfold t; rw [word,(split c s pre _).1]; rfl
  · rw [word,(split c s pre _).2]; rfl

-- Recall returns the current editable Full prefix, not the summary.
-- A rejected request does not consume the latch. This history is one
-- invocation / forced-compaction epoch, with no intervening decode.
@[coder_level 3] theorem recalled (ok : Valid c initial s) {marker : Bool}
    (hit : (attempt c s n (.recall marker)).2 = some out) (xs : List Request)
    (other : Nat) (again : Bool) :
    let t := (attempt c s n (.recall marker)).1
    let u := run c t xs
    marker = true ∧ s.recalled = false ∧ t.recalled = true ∧
    out = (s.full ++ c.tail).map (load c) ∧ attempt c u other (.recall again) = (u,none) := by
  intro t u
  obtain ⟨hitPlan,pub,_⟩ := issued c hit
  have valid : Valid c initial t := (planned c ok hitPlan).1
  change plan c s n (.recall marker) = some t at hitPlan
  change out = render c t at pub
  simp only [plan] at hitPlan
  split at hitPlan
  · rename_i may
    have empty : s.recalled = false := by simpa [SigilProjection.mayRecall] using
      (show (!s.recalled) = true from (Bool.and_eq_true .. |>.mp may).2)
    have set : t.recalled = true := by rw [← Option.some.inj hitPlan]
    have used : u.recalled = true := (suffix c valid xs).2.1 set
    have deny : SigilProjection.mayRecall u.recalled again = false := by
      rw [show u.recalled = (s.recalled || SigilProjection.mayRecall s.recalled marker) by simp [used,may]]
      exact SigilProjection.not_twice _ _ _ may
    refine ⟨(Bool.and_eq_true .. |>.mp may).1,empty,set,?_,?_⟩
    · rw [pub,← Option.some.inj hitPlan,List.map_append]; rfl
    · simp [attempt,plan,deny]
  · contradiction

@[coder_level 3] theorem forced (ok : Valid c initial s) (trigger : o.trigger = .overflow)
    (hit : (attempt c s n (.compact o)).2 = some out) (xs : List Request) (m : Nat) (next : Offer)
    (automatic : next.trigger ≠ .manual) :
    let t := (attempt c s n (.compact o)).1
    let u := run c t xs
    t.full = s.full ∧ t.view = .compacted o.proposed ∧
    size out < size (render c s) ∧ attempt c u m (.compact next) = (u,none) := by
  intro t u
  obtain ⟨approved,image,_⟩ := issued c hit
  have valid : Valid c initial t := (planned c ok approved).1
  change compact c s n o = some t at approved
  obtain ⟨_,_,smaller,_,_,_,full,_,view,_,set⟩ := replaced c approved
  have locked : u.forced = true := (suffix c valid xs).2.2 (by simp [set,trigger])
  have no : SigilCompaction.eligible (route c u m) next.trigger = false := by
    cases e : next.trigger <;> simp [e,SigilCompaction.eligible,route,locked] at automatic ⊢
  refine ⟨full,view,?_,by simp [attempt,plan,compact,no]⟩
  change out = render c t at image
  rw [image]; simpa [render,front,view,selected] using smaller

@[coder_level 3] theorem fits_avoids (s : State) (n : Nat) (o : Offer)
    (projected : s.view = .projected) (fits : size (render c s) ≤ n) (auto : o.trigger = .automatic) :
    attempt c s n (.compact o) = (s,none) := by
  have blocked : SigilCompaction.eligible (route c s n) .automatic = false :=
    SigilCompaction.avoid_summary _ (by simp [route,projected]) (by simp [route,fits])
  simp [attempt,plan,compact,auto,blocked]

-- A failure at one unit below the projected size leaves the entire
-- continuation unchanged. At exact fit it publishes only this projection.
@[coder_level 3] theorem boundary (s : State) (n : Nat) (later : List Request)
    (atSize : size (render c {s with view := .projected}) = n + 1) :
    let q : Request := ⟨n,.project⟩
    let u := {s with view := View.projected}
    run c s (q :: later) = run c s later ∧
    deliveries c s (q :: later) = none :: deliveries c s later ∧
    attempt c s (n+1) .project = (u,some (render c u)) := by
  intro q u
  have refusedAt : attempt c s q.limit q.choice = (s,none) :=
    (edge c s n).1.mpr (by rw [atSize]; omega)
  have fit := (edge c s n).2
  rw [atSize] at fit
  exact ⟨by simp [run,refusedAt],by simp [deliveries,refusedAt],fit⟩

-- Only committed edits can explain a changed Full prefix. The witness
-- actually installed the final value, not merely a candidate in the log.
@[coder_level 3] theorem source (s : State) (xs : List Request) :
    let t := run c s xs
    t.full = s.full ∨ ∃ pre post n old,
      xs = pre ++ ⟨n,.edit old t.full⟩ :: post ∧
      let u := run c s pre
      old = u.full ∧ pins c t.full = pins c old ∧
      attempt c u n (.edit old t.full) =
        ({u with full := t.full,view := .full},some ((t.full ++ c.tail).map (load c))) := by
  induction xs generalizing s with
  | nil => exact .inl rfl
  | cons q xs ih =>
    let u := (attempt c s q.limit q.choice).1
    rcases ih u with same | ⟨pre,post,n,old,word,was,guard,hit⟩
    · change (run c u xs).full = u.full at same
      change (run c u xs).full = _ ∨ ∃ pre post n old, _
      by_cases keep : u.full = s.full
      · exact .inl (same.trans keep)
      cases eq : (attempt c s q.limit q.choice).2 with
      | none => exact (keep (by unfold u; rw [refused c _ _ _ eq])).elim
      | some out =>
        obtain ⟨approved,image,_⟩ := issued c eq
        change plan c s q.limit q.choice = some u at approved
        obtain ⟨n,a⟩ := q
        change plan c s n a = some u at approved
        cases a with
        | full | project => exact (keep (by rw [← Option.some.inj approved])).elim
        | «recall» marker =>
          simp only [plan] at approved; split at approved
          · exact (keep (by rw [← Option.some.inj approved])).elim
          · contradiction
        | compact o => exact (keep (replaced c approved).2.2.2.2.2.2.1).elim
        | edit old new =>
          simp only [plan] at approved; split at approved
          · rename_i guard
            obtain ⟨was,pinsEq⟩ := Bool.and_eq_true .. |>.mp guard
            have actual := Option.some.inj approved
            have final : (run c u xs).full = new := same.trans (congrArg State.full actual.symm)
            change (run c s (⟨n,.edit old new⟩ :: xs)).full = new at final
            right; refine ⟨[],xs,n,old,?_,?_,?_,?_⟩
            · rw [final]; rfl
            · exact beq_iff_eq.mp was
            · rw [final,beq_iff_eq.mp was]; exact beq_iff_eq.mp pinsEq
            · rw [final,List.map_append]
              apply Prod.ext
              · exact actual.symm
              · change out = render c u at image
                rw [← actual] at image
                exact eq.trans (congrArg some image)
          · contradiction
    · exact .inr ⟨q :: pre,post,n,old,congrArg (List.cons q) word,was,guard,hit⟩

-- Reject a dropped prompt even when the number and order of call and
-- result IDs alone would agree. This control is parametric in the entire
-- suffix: visibility of a later result cannot repair the missing barrier.
@[coder_level 3] theorem barrier (s : State) (n : Nat) (new : List Nat) (id : Nat)
    (rest : List Pairs.Event)
    (oldWord : events c id s.full = .call :: .prompt :: .result :: rest)
    (changed : events c id new = .call :: .result :: rest) :
    (events c id new).count .call = (events c id s.full).count .call ∧
    (events c id new).count .result = (events c id s.full).count .result ∧
    (Pairs.scan (events c id new)).slots ≠ (Pairs.scan (events c id s.full)).slots ∧
    attempt c s n (.edit s.full new) = (s,none) := by
  have diff : (Pairs.scan (events c id new)).slots ≠ (Pairs.scan (events c id s.full)).slots := by
    rw [oldWord,changed,Pairs.separated,Pairs.matched]; simp
  refine ⟨by simp [oldWord,changed],by simp [oldWord,changed],diff,bad_edit c _ _ _ _ (.inr ?_)⟩
  intro same
  apply diff; rw [← filter_events c id new,same,filter_events]

-- Even identical slot verdicts would be insufficient if a proposal
-- silently changed evidence references. No prose interpretation is used.
@[coder_level 3] theorem evidence_veto (s : State) (n : Nat) (o : Offer)
    (lost : o.proposed.flatMap c.evidence ≠ (selected s).flatMap c.evidence) :
    attempt c s n (.compact o) = (s,none) := by
  apply bad_summary
  intro same; apply lost; rw [← filter_evidence c o.proposed,same,filter_evidence]

@[coder_level 3] theorem portable (ok : Preserved c initial out) (id : Nat) :
    let xs := Connection.convert ((refs out).map c.kind)
    Connection.events id xs = events c id (initial ++ c.tail) ∧
    (Pairs.scan (Connection.events id xs)).slots =
      (Pairs.scan (events c id (initial ++ c.tail))).slots := by
  intro xs
  have eq := (Connection.slots id ((refs out).map c.kind)).trans (ok.2.2 id).1
  exact ⟨eq,by rw [show Connection.events id xs = _ from eq]⟩

-- Size is measured on the actually rendered input, not the larger
-- unprojected source. Reinstalling its original rows cannot be smaller.
@[coder_level 2] theorem unshortened (s : State) :
    size (render c s) ≤ size (render c {s with view := .compacted (selected s)}) := by
  obtain ⟨full,v,used,forced⟩ := s
  cases v with
  | projected => exact (projection c full).1
  | _ => exact Nat.le_refl _

@[coder_level 3] theorem install (s : State) (n : Nat) (o : Offer)
    (routeOk : SigilCompaction.eligible (route c s n) o.trigger)
    (cutOk : Pairs.eligible c.cut) (usable : o.batch.usable)
    (current : o.snapshot = render c s) (keep : pins c o.proposed = pins c (selected s))
    (shrink : size (render c {s with view := .compacted o.proposed}) < size (render c s))
    (fits : size (render c {s with view := .compacted o.proposed}) ≤ n) :
    let t := {s with view := View.compacted o.proposed,forced := s.forced || o.trigger == .overflow}
    attempt c s n (.compact o) = (t,some (render c t)) := by
  intro t
  have diff : o.proposed ≠ selected s := by
    intro same; rw [same] at shrink; exact Nat.not_lt_of_le (unshortened c s) shrink
  have win : replacement c s o = o.proposed := by
    simp [replacement,Compaction.replace,smaller,usable,current,shrink]
  have planned : plan c s n (.compact o) = some t := by
    simp [plan,compact,win,diff,keep,routeOk,cutOk,t]
    cases o.trigger <;> simp [SigilCompaction.update,route]
  have fit : size (render c t) ≤ n := fits
  simp [attempt,planned,fit]

-- A family of successful histories, not a premise that a publication
-- already passed. Edit Full, project, force a smaller replacement, then
-- recall the edited Full source at a limit that accommodates it.
@[coder_level 3] theorem roundtrip (old new : List Nat) (o : Offer) (limit : Nat)
    (edited : pins c new = pins c old) (kept : pins c o.proposed = pins c new)
    (overflow : o.trigger = .overflow) (cutOk : Pairs.eligible c.cut) (usable : o.batch.usable)
    (current : o.snapshot = render c {full := new,view := .projected})
    (shrink : size (render c {full := new,view := .compacted o.proposed}) < size o.snapshot)
    (fits : size (render c {full := new}) ≤ limit) :
    let s : State := {full := old}
    let f : State := {full := new}
    let p := {f with view := View.projected}
    let k := {p with view := View.compacted o.proposed,forced := true}
    let xs : List Request := [⟨limit,.edit old new⟩,⟨limit,.project⟩,
      ⟨limit,.compact o⟩,⟨limit,.recall true⟩]
    run c s xs = {f with forced := true,recalled := true} ∧
    deliveries c s xs = [some (render c f),some (render c p),some (render c k),some (render c f)] ∧
    Preserved c old (render c k) ∧ Preserved c old (render c f) := by
  intro s f p k xs
  have enough : size (render c f) ≤ limit := fits
  have projected : size (render c p) ≤ limit := Nat.le_trans (projection c new).1 fits
  have smaller : size (render c {p with view := .compacted o.proposed}) < size (render c p) :=
    by rw [current] at shrink; exact shrink
  have routeOk : SigilCompaction.eligible (route c p limit) o.trigger := by rw [overflow]; rfl
  have commit : attempt c p limit (.compact o) = (k,some (render c k)) := by
    have success := install c p limit o routeOk cutOk usable current kept smaller
      (Nat.le_trans (Nat.le_of_lt smaller) projected)
    simp only [overflow,beq_self_eq_true,Bool.or_true] at success
    exact success
  have edit : attempt c s limit (.edit old new) = (f,some (render c f)) := by
    change size (render c {full := new}) ≤ limit at enough
    simp [attempt,plan,s,f,edited,enough]
  have project : attempt c f limit .project = (p,some (render c p)) := by
    change size (render c {f with view := .projected}) ≤ limit at projected
    simp [attempt,plan,p,projected]
  have back : attempt c k limit (.recall true) = ({f with forced := true,recalled := true},some (render c f)) := by
    have ok : size (render c {k with view := .full,recalled := true}) ≤ limit := enough
    have may : SigilProjection.mayRecall k.recalled true = true := rfl
    simp only [attempt,plan,may,↓reduceIte,ok]; rfl
  refine ⟨?_,?_,preserved c (s := k) ⟨edited,kept.trans edited⟩,preserved c (s := f) ⟨edited,edited⟩⟩
  · simp only [run,xs,List.foldl_cons,List.foldl_nil,edit,project,commit,back]
  · simp only [deliveries,xs,edit,project,commit,back]

end Coder.System.ViewPairs
