import Coder.System.Reservation

/-! A restricted Full foreground session. Ordinary visible final text is
settled without a tool checkpoint. The only admitted tool batch is one
validated update_goal(complete). No cut is modeled outside its reservation.
Shape, normalized receipt, billing allocation and transcript basis are
external inputs, not extracted from the requested goal update. -/
namespace Coder.System.Selective
open Session Recovery
open Reservation (Binding Phase)

/-- Text excludes cutoff, empty and recall. Calls are decoded separately
from the normalized receipt. Unsupported includes malformed other replies. -/
@[coder_level 0] inductive Shape where
  | text
  | batch (calls : List GoalBatch.Call)
  | unsupported

@[coder_level 0] def singleton : Shape := .batch [.update .complete]

@[coder_level 1] def Ordinary (shape : Shape) (r : Receipt) : Prop :=
  shape = .text ∧ r.update = .progress

@[coder_level 1] def Tool (shape : Shape) (r : Receipt) : Prop :=
  shape = singleton ∧ r.update = .complete

/-- The host associates one billing ID with each logical call (zero-based)
and supplies the current transcript basis. This is not a UUID generator.
The basis can reflect other saves; do not equate generation to call count. -/
@[coder_level 1] structure Supply where
  stamp : Nat → Nat
  unique : ∀ i j, stamp i = stamp j → i = j
  base : State → Journal.Ledger

@[coder_level 1] def Allocated (u : Supply) (s : State) (b : Binding) : Prop :=
  b.stamp = u.stamp s.bill.calls ∧ b.base = u.base s

@[coder_level 1] def Offer (c : Config) (u : Supply) (s : State) (shape : Shape) (b : Binding) : Prop :=
  Tool shape b.receipt ∧ Allocated u s b ∧ s.pending = true ∧ b.id = fresh c s

/-- `reject` is a Session verdict. A failed local policy check is not
necessarily a rejected Session event, and remains visible in the full log. -/
@[coder_level 1] inductive Action where
  | accept (e : Event)
  | reject (e : Event)
  | direct (shape : Shape) (id : Sigil.Visit) (r : Receipt)
  | denyDirect (shape : Shape) (id : Sigil.Visit) (r : Receipt)
  | reserve (shape : Shape) (b : Binding)
  | denyReserve (shape : Shape) (b : Binding)
  | settle (b : Binding)
  | crash (b : Binding) (k : Cut)
  | mismatch (b : Binding)
  | recover

@[coder_level 1] def project : Action → Option Slice.Action
  | .accept e => some (.accept e)
  | .reject e => some (.reject e)
  | .direct _ id r => some (.accept (.post id r))
  | .settle b => some (.accept b.post)
  | .crash b k => some (.crash b.id b.receipt b.stamp b.base k)
  | .recover => some .recover
  | .reserve .. | .denyDirect .. | .denyReserve .. | .mismatch _ => none

@[coder_level 0] def view (p : Phase) : Slice.Phase := (Reservation.view p).1

variable (c : Config) (u : Supply)

@[coder_level 2] inductive Step : Phase → Action → Phase → Prop where
  | accept {s t e} : Reservation.Direct e → step c s e = some t →
      Step (.live s) (.accept e) (.live t)
  | reject {s e} : step c s e = none → Step (.live s) (.reject e) (.live s)
  | direct {s t shape id r} : Ordinary shape r → step c s (.post id r) = some t →
      Step (.live s) (.direct shape id r) (.live t)
  | denyDirect {s shape id r} : ¬ Ordinary shape r →
      Step (.live s) (.denyDirect shape id r) (.live s)
  | reserve {s shape b} : Offer c u s shape b →
      Step (.live s) (.reserve shape b) (.held s b (Image.capture (b.job c s)))
  | denyReserve {s shape b} : ¬ Offer c u s shape b →
      Step (.live s) (.denyReserve shape b) (.live s)
  | settle {s b p} : Step (.held s b p) (.settle b) (.live (posted c s b.receipt))
  | crash {s b k p} : Step (.held s b p) (.crash b k)
      (.down (b.job c s) k (interrupt (b.job c s) k) p)
  | mismatch {s b x p} : x ≠ b → Step (.held s b p) (.mismatch x) (.held s b p)
  | recover {j k d p} : Step (.down j k d p) .recover (.stopped j k (Image.load c d p) p)
  | again {j k d p} : Step (.stopped j k d p) .recover (.stopped j k (Image.load c d p) p)

@[coder_invariant, coder_level 2] def Frozen : Phase → Prop
  | .live _ => True
  | .held s b _ => b.receipt.update = .complete ∧ Allocated u s b
  | .down j _ _ _ | .stopped j _ _ _ =>
      j.receipt.update = .complete ∧ j.stamp = u.stamp j.source.bill.calls ∧ j.base = u.base j.source

@[coder_invariant, coder_level 3] def Valid (p : Phase) : Prop :=
  Reservation.Valid c p ∧ Frozen u p

/-- Independent pre-state permission, in addition to Slice dispatch. -/
@[coder_level 2] def Guard : Phase → Action → Prop
  | .live _, .accept e => Reservation.Direct e
  | .live _, .reject _ => True
  | .live _, .direct shape _ r => Ordinary shape r
  | .live _, .denyDirect shape _ r => ¬ Ordinary shape r
  | .live s, .reserve shape b => Tool shape b.receipt ∧ Allocated u s b ∧ Permit c s b.post
  | .live s, .denyReserve shape b => ¬ Offer c u s shape b
  | .held _ held _, .settle b | .held _ held _, .crash b _ => b = held
  | .held _ held _, .mismatch b => b ≠ held
  | .down .., .recover | .stopped .., .recover => True
  | _, _ => False

@[coder_level 3] def Allowed (p : Phase) (a : Action) : Prop :=
  Guard c u p a ∧ ∀ e, project a = some e → Slice.Allowed c (view p) e

@[coder_level 3] def system : Machine Phase Action where
  init := (Reservation.system c).init
  step := Step c u
  valid := Valid c u
  permitted := Allowed c u

@[coder_level 3] def Moves (p : Phase) (e : Option Slice.Action) (q : Phase) : Prop :=
  match e with
  | none => view q = view p
  | some a => Slice.Step c (view p) a (view q)

/-- Reuse the reservation proof for non-post controls, the held branch
and image-based recovery. Its transition lemma needs validity, not a
claim that earlier direct text was accepted by Reservation. -/
@[coder_level 3] theorem reuse {p q : Phase} {a : Reservation.Action}
    (valid : Reservation.Valid c p) (hit : Reservation.Step c p a q) :
    Reservation.Valid c q ∧ Moves c p (Reservation.underlying a) q := by
  have next := ((Reservation.safe c).transition p a q valid hit).2
  have effect : Reservation.Effect c (view p) a (view q) :=
    (Reservation.simulate c valid hit).1.1
  refine ⟨next, ?_⟩
  generalize left : view p = v at effect
  generalize right : view q = w at effect
  unfold Moves
  rw [left, right]
  cases effect with
  | delegated eq h => rw [eq]; exact h
  | reserve => rfl
  | refuse => rfl

@[coder_level 3] theorem simulate {p q : Phase} {a : Action}
    (valid : Valid c u p) (hit : Step c u p a q) :
    Guard c u p a ∧ Valid c u q ∧ Moves c p (project a) q := by
  obtain ⟨r, f⟩ := valid
  cases hit with
  | accept shape ok =>
    obtain ⟨v, move⟩ := reuse c r (.accept shape ok)
    exact ⟨shape, ⟨v, trivial⟩, move⟩
  | reject bad => exact ⟨trivial, ⟨r, f⟩, Slice.Step.reject bad⟩
  | @direct s t shape id receipt ordinary ok =>
    have edge : Slice.Step c (.live s) (.accept (.post id receipt)) (.live t) := .accept ok
    have next := ((Slice.safe_slice c).transition (.live s) (.accept (.post id receipt)) (.live t) r.1.1 edge).2
    exact ⟨ordinary, ⟨⟨⟨next, fun _ h => by cases h⟩, trivial⟩, trivial⟩, edge⟩
  | denyDirect bad => exact ⟨bad, ⟨r, f⟩, rfl⟩
  | @reserve s shape b offer =>
    obtain ⟨tool, basis, pending, key⟩ := offer
    obtain ⟨next, move⟩ := reuse c r (Reservation.Step.reserve (b := b) pending key)
    exact ⟨⟨tool, basis, next.1.2 b rfl⟩, ⟨next, tool.2, basis⟩, move⟩
  | denyReserve bad => exact ⟨bad, ⟨r, f⟩, rfl⟩
  | settle =>
    obtain ⟨v, move⟩ := reuse c r .settle
    exact ⟨rfl, ⟨v, trivial⟩, move⟩
  | @crash s b k p =>
    obtain ⟨v, move⟩ := reuse c r (.crash (k := k))
    exact ⟨rfl, ⟨v, f⟩, move⟩
  | mismatch diff => exact ⟨diff, ⟨r, f⟩, rfl⟩
  | recover =>
    obtain ⟨v, move⟩ := reuse c r .recover
    exact ⟨trivial, ⟨v, f⟩, move⟩
  | again =>
    obtain ⟨v, move⟩ := reuse c r .again
    exact ⟨trivial, ⟨v, f⟩, move⟩

@[coder_level 4] theorem safe : Safe (system c u) := by
  constructor
  · intro p init
    obtain ⟨s, start, rfl⟩ := init
    exact ⟨(Reservation.safe c).initial _ ⟨s, start, rfl⟩, trivial⟩
  · intro p a q valid hit
    obtain ⟨guard, next, move⟩ := simulate c u valid hit
    refine ⟨⟨guard, ?_⟩, next⟩
    intro e eq
    rw [eq] at move
    exact ((Slice.safe_slice c).transition (view p) e (view q) valid.1.1.1 move).1

/-- Coarse observation for the Slice refinement only. The full concrete
trace below retains the reservation and every local denial. -/
@[coder_level 0] def emit (a : Action) := (project a).toList

@[coder_level 3] def refinement : Refinement (system c u) (Slice.system c) emit (fun a => [a]) where
  state := view
  event := project
  start := by
    rintro _ ⟨s, start, rfl⟩
    exact ⟨s, start, rfl⟩
  simulate := by
    intro p a q reach hit
    have move := (simulate c u ((safe c u).reachable reach) hit).2.2
    have permit := (safe c u).dispatch reach hit
    cases h : project a with
    | none => rw [h] at move; exact ⟨move, by simp [emit,h], permit⟩
    | some e => rw [h] at move; exact ⟨move, by simp [emit,h], fun _ => permit⟩

@[coder_level 2] abbrev Trace := Execution (system c u) (fun a => [a])

@[coder_level 3] theorem forward {p q xs} (reach : Reachable (system c u) p)
    (run : Trace c u p xs q) : Slice.Trace c (view p) (xs.filterMap project) (view q) := by
  have log : Execution (system c u) emit p (xs.filterMap project) q := by
    clear reach
    induction run with
    | nil => exact .nil
    | @cons s a t xs v hit _ ih =>
      have join := Execution.cons (e := a) hit ih
      cases eq : project a <;> simpa [emit, eq, List.filterMap_cons] using join
  exact (refinement c u).trace reach log

@[coder_level 4] theorem prefixes {p q xs ys} (reach : Reachable (system c u) p)
    (run : Trace c u p (xs ++ ys) q) :
    ∃ t, Trace c u p xs t ∧ Trace c u t ys q ∧ Reachable (system c u) t ∧ Valid c u t ∧
      Slice.Trace c (view p) (xs.filterMap project) (view t) ∧
      ∀ a rest, ys = a :: rest → Allowed c u t a := by
  suffices ∃ t, Trace c u p xs t ∧ Trace c u t ys q by
    obtain ⟨t, before, after⟩ := this
    have reached := before.reachable reach
    refine ⟨t, before, after, reached, (safe c u).reachable reached, forward c u reach before, ?_⟩
    intro a rest eq
    subst ys
    cases after with
    | cons h _ => exact (safe c u).dispatch reached h
  induction xs generalizing p with
  | nil => exact ⟨p,.nil,run⟩
  | cons a xs ih =>
    cases run with
    | cons h tail =>
      obtain ⟨t, before, after⟩ := ih (.next reach h) tail
      exact ⟨t, .cons h before, after⟩

@[coder_level 1] theorem exclusive {shape : Shape} {r : Receipt} (text : Ordinary shape r) :
    ¬ Tool shape r := by
  intro tool
  have eq := text.1.symm.trans tool.1
  contradiction

@[coder_level 1] theorem fresh_stamp {s : State} {b : Binding} (a : Allocated u s b)
    (i : Nat) (earlier : i < s.bill.calls) : b.stamp ≠ u.stamp i := by
  intro eq
  exact (Nat.ne_of_lt earlier) (u.unique _ _ (eq.symm.trans a.1))

@[coder_level 1] theorem ordinary_iff {s : State} {shape : Shape} {id : Sigil.Visit} {r : Receipt}
    {q : Phase} : Step c u (.live s) (.direct shape id r) q ↔
      Ordinary shape r ∧ s.pending = true ∧ id = fresh c s ∧ q = .live (posted c s r) := by
  constructor
  · intro h
    cases h with
    | direct text hit =>
      simp [step] at hit
      obtain ⟨⟨pending, key⟩, rfl⟩ := hit
      exact ⟨text, pending, key, rfl⟩
  · rintro ⟨text, pending, key, rfl⟩
    exact .direct text (by simp [step, pending, key])

@[coder_level 1] theorem reserve_iff {s : State} {shape : Shape} {b : Binding} {q : Phase} :
    Step c u (.live s) (.reserve shape b) q ↔ Offer c u s shape b ∧
      q = .held s b (Image.capture (b.job c s)) := by
  constructor
  · intro h; cases h with | reserve offer => exact ⟨offer, rfl⟩
  · rintro ⟨offer, rfl⟩; exact .reserve offer

@[coder_level 1] theorem disjoint {s : State} {shape : Shape} {b : Binding} {p : Phase}
    (accepted : Step c u (.live s) (.direct shape b.id b.receipt) p) :
    (∀ q, ¬ Step c u (.live s) (.reserve shape b) q) ∧
      Step c u (.live s) (.denyReserve shape b) (.live s) := by
  have bad : ¬ Offer c u s shape b := fun h => exclusive ((ordinary_iff c u).mp accepted).1 h.1
  exact ⟨fun _ h => bad ((reserve_iff c u).mp h).1, .denyReserve bad⟩

@[coder_level 2] theorem no_bypass (p : Phase) (shape : Shape) (id : Sigil.Visit) (r : Receipt)
    (stop : r.update = .complete) :
    ¬ Allowed c u p (.direct shape id r) ∧ ¬ Allowed c u p (.accept (.post id r)) ∧
    (∀ q, ¬ Step c u p (.direct shape id r) q) ∧
    (∀ q, ¬ Step c u p (.accept (.post id r)) q) := by
  have bad : ¬ Ordinary shape r := by simp [Ordinary, stop]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h; cases p <;> exact False.elim (by first | exact bad h.1 | exact h.1)
  · intro h; cases p <;> exact h.1
  · intro q hit; cases hit with | direct text _ => exact bad text
  · intro q hit; cases hit with | accept direct _ => exact direct

@[coder_level 1] def Refusal (b : Binding) (a : Action) : Prop :=
  ∃ x, a = .mismatch x ∧ x ≠ b

@[coder_level 2] theorem locked (s : State) (b x : Binding) (p : Image.Pending) (k : Cut)
    (diff : x ≠ b) :
    let held := Phase.held s b p
    ¬ Allowed c u held (.settle x) ∧ ¬ Allowed c u held (.crash x k) ∧
    (∀ q, ¬ Step c u held (.settle x) q) ∧ (∀ q, ¬ Step c u held (.crash x k) q) ∧
    Step c u held (.mismatch x) held := by
  intro held
  refine ⟨fun h => diff h.1, fun h => diff h.1, ?_, ?_, .mismatch diff⟩
  · intro q hit; unfold held at hit; cases hit; exact diff rfl
  · intro q hit; unfold held at hit; cases hit; exact diff rfl

/-- Bare Slice accepts any fresh post. This converse classifies every
successful post in the selective projection, not just the named actions. -/
@[coder_level 3] theorem classify {p q : Phase} {a : Action} {id : Sigil.Visit} {r : Receipt}
    (valid : Valid c u p) (hit : Step c u p a q)
    (post : project a = some (.accept (.post id r))) :
    (r.update = .progress ∧ a = .direct .text id r ∧
      ∃ s, p = .live s ∧ q = .live (posted c s r)) ∨
    (r.update = .complete ∧ ∃ s b, b.id = id ∧ b.receipt = r ∧ Allocated u s b ∧
      p = .held s b (Image.capture (b.job c s)) ∧ a = .settle b ∧ q = .live (posted c s r)) := by
  cases hit with
  | accept no _ => simp [project] at post; subst_vars; exact False.elim no
  | @direct s t shape key receipt text h =>
    simp [project] at post
    obtain ⟨rfl, rfl⟩ := post
    obtain ⟨rfl, progress⟩ := text
    simp [step] at h
    exact .inl ⟨progress, rfl, s, rfl, by rw [h.2]⟩
  | @settle s b img =>
    simp [project, Reservation.Binding.post] at post
    obtain ⟨rfl, rfl⟩ := post
    have image : img = Image.capture (b.job c s) := valid.1.2
    exact .inr ⟨valid.2.1, s, b, rfl, rfl, valid.2.2, by rw [image], rfl, rfl⟩
  | _ => simp [project] at post

/-- The last reserve must still be present unless the trace starts held.
No other interleaving changes the live state, charge, stamp or basis. -/
@[coder_level 2] theorem held_origin {t s b img xs} (run : Trace c u t xs (.held s b img)) :
    (t = .held s b img ∧ ∀ a ∈ xs, Refusal b a) ∨
    ∃ pre rest, xs = pre ++ .reserve singleton b :: rest ∧ Trace c u t pre (.live s) ∧
      Offer c u s singleton b ∧ img = Image.capture (b.job c s) ∧ ∀ a ∈ rest, Refusal b a := by
  induction xs generalizing t with
  | nil => cases run; exact .inl ⟨rfl,by simp⟩
  | cons a xs ih =>
    cases run with
    | @cons _ _ _ xs _ hit tail =>
      rcases ih tail with ⟨rfl, only⟩ | ⟨pre, rest, eq, before, offer, record, only⟩
      · change Step c u _ _ _ at hit
        cases hit with
        | @reserve _ shape _ offer =>
          have same := offer.1.1
          subst shape
          exact .inr ⟨[], xs, rfl, .nil, offer, rfl, only⟩
        | @mismatch _ _ x _ diff =>
          refine .inl ⟨rfl,?_⟩
          intro e mem
          rcases List.mem_cons.mp mem with rfl | later
          · exact ⟨x,rfl,diff⟩
          · exact only _ later
      · exact .inr ⟨a :: pre,rest,by rw [eq]; rfl,.cons hit before,offer,record,only⟩

@[coder_level 1] def close (b : Binding) : Option Cut → Action
  | none => .settle b
  | some k => .crash b k

@[coder_level 2] def target (s : State) (b : Binding) : Option Cut → Phase
  | none => .live (posted c s b.receipt)
  | some k => let j := b.job c s; .down j k (interrupt j k) (Image.capture j)

/-- Order and full binding equality at every live settlement or crash.
The prefix and suffix are in concrete (unfiltered) observation order. -/
@[coder_level 4] theorem prior_reserve {t q xs ys b} (cut : Option Cut) (init : (system c u).init t)
    (run : Trace c u t (xs ++ close b cut :: ys) q) :
    ∃ s pre rest, xs = pre ++ .reserve singleton b :: rest ∧ Trace c u t pre (.live s) ∧
      Offer c u s singleton b ∧ Permit c s b.post ∧ (∀ a ∈ rest, Refusal b a) ∧
      Trace c u (target c s b cut) ys q := by
  obtain ⟨mid, head, tail, _, valid, _⟩ := prefixes c u (.start init) run
  have source : ∃ s img, mid = .held s b img := by
    cases tail with
    | cons hit _ =>
      change Step c u _ _ _ at hit
      cases cut <;> cases hit <;> exact ⟨_, _, rfl⟩
  obtain ⟨s, img, rfl⟩ := source
  rcases held_origin c u head with ⟨eq, _⟩ | ⟨pre, rest, eq, before, offer, rfl, only⟩
  · obtain ⟨_, _, rfl⟩ := init; contradiction
  refine ⟨s, pre, rest, eq, before, offer, valid.1.1.2 b rfl, only, ?_⟩
  cases tail with
  | cons hit after =>
    change Step c u _ _ _ at hit
    cases cut <;> cases hit <;> exact after

@[coder_level 3] theorem frozen {s b img} (reach : Reachable (system c u) (.held s b img)) :
    Offer c u s singleton b ∧ Permit c s b.post ∧ img = Image.capture (b.job c s) ∧
    (∀ i, i < s.bill.calls → b.stamp ≠ u.stamp i) ∧
    (∀ shape id r q, ¬ Step c u (.held s b img) (.direct shape id r) q) ∧
    (∀ shape x q, ¬ Step c u (.held s b img) (.reserve shape x) q) := by
  have ok : Valid c u (.held s b img) := (safe c u).reachable reach
  have permit : Permit c s b.post := ok.1.1.2 b rfl
  refine ⟨⟨⟨rfl,ok.2.1⟩,ok.2.2,permit.1,permit.2.1⟩,permit,ok.1.2,
    fresh_stamp u ok.2.2, ?_, ?_⟩
  · intro shape id r q hit; cases hit
  · intro shape x q hit; cases hit

@[coder_level 3] theorem direct_debit {s t : State} {shape id r}
    (reach : Reachable (system c u) (.live s))
    (hit : Step c u (.live s) (.direct shape id r) (.live t)) :
    shape = .text ∧ r.update = .progress ∧ Permit c s (.post id r) ∧
    Balanced t ∧ t.bill = Accounting.record s.bill r.call ∧ t.bill.calls = s.bill.calls + 1 ∧
    t.goal.used = s.goal.used + r.amount.getD 0 ∧ t.pending = false ∧
    ∀ other extra, step c t (.post other extra) = none := by
  have before : Slice.Active c s := ((safe c u).reachable reach).1.1.1
  have next : Slice.Active c t := ((safe c u).reachable (.next reach hit)).1.1.1
  obtain ⟨text, pending, key, eq⟩ := (ordinary_iff c u).mp hit
  have auth : Permit c s (.post id r) := ((safe c u).dispatch reach hit).2 _ rfl
  cases eq
  refine ⟨text.1, text.2, auth, next.2.2, rfl, rfl, ?_, rfl, fun _ _ => rfl⟩
  simp [posted, Goal.settle, before.2.2.1 pending]

/-- A held completion consumes one reply, not a separate receipt per tool.
The goal may hit a limit instead of becoming complete. -/
@[coder_level 3] theorem live_tool {s b img} (reach : Reachable (system c u) (.held s b img)) :
    let t := posted c s b.receipt
    Step c u (.held s b img) (.settle b) (.live t) ∧ Balanced t ∧
    t.bill = Accounting.record s.bill b.receipt.call ∧ t.bill.calls = s.bill.calls + 1 ∧
    t.goal.used = s.goal.used + b.receipt.amount.getD 0 ∧
    t.goal.status ≠ .active ∧ ticket c t = none ∧ nativeTicket c t = none ∧
    ∀ id r, step c t (.post id r) = none := by
  intro t
  have valid : Valid c u (.held s b img) := (safe c u).reachable reach
  have active : Slice.Active c s := valid.1.1.1
  have auth : Permit c s b.post := valid.1.1.2 b rfl
  have done : b.receipt.update = .complete := valid.2.1
  have after : Slice.Active c t := ((safe c u).reachable (.next reach Step.settle)).1.1.1
  have stop : t.goal.status ≠ .active := by
    have closed := (GoalBatch.stop_closes s.goal b.receipt.amount false {} .complete rfl rfl).2
    change (Goal.settle s.goal b.receipt.amount b.receipt.update).status ≠ .active
    rw [done]; exact closed
  have off := blocked c t (.inr (.inr (.inr (.inl stop))))
  refine ⟨.settle, after.2.2, rfl, rfl, ?_, stop, off, (native_agrees c after.1).symm.trans off,
    fun _ _ => rfl⟩
  simp [t, posted, Goal.settle, active.2.2.1 auth.1]

/-- An arbitrary live text prefix is allowed. Only the reserved tool is exposed
to the six cuts. `Image.load` reads its captured record, not a new reply. -/
@[coder_level 4] theorem recovery {s b img} (reach : Reachable (system c u) (.held s b img)) (k : Cut) :
    let j := b.job c s
    let d := Image.load c (interrupt j k) img
    let live := posted c s b.receipt
    Trace c u (.held s b img) [.crash b k,.recover,.recover] (.stopped j k d img) ∧
    d = settled j k ∧ Durable j d ∧ Balanced d.session ∧
    d.session.bill = live.bill ∧ d.session.goal.used = live.goal.used ∧
    d.session.bill.calls = s.bill.calls + 1 ∧ d.billing.entries = 1 ∧
    (∀ extra, Image.load c d extra = d) ∧
    ((Goal.settle s.goal b.receipt.amount .progress).status = .active →
      d.session.goal.status = if committed k then .complete else .paused) := by
  intro j d live
  have valid : Valid c u (.held s b img) := (safe c u).reachable reach
  have active : Slice.Active c s := valid.1.1.1
  have auth : Permit c s b.post := valid.1.1.2 b rfl
  have record : img = Image.capture j := valid.1.2
  have done : d = settled j k := by unfold d; rw [record]; exact Image.sufficient j k
  have stable (extra : Image.Pending) : Image.load c d extra = d := by
    rw [done]; exact Image.closed j k extra
  have stop : Reachable (system c u) (.stopped j k d img) :=
    .next (.next reach (Step.crash (k := k))) Step.recover
  have disk : Slice.Valid c (.stopped j k d) := ((safe c u).reachable stop).1.1.1
  have again : Step c u (.stopped j k d img) .recover (.stopped j k (Image.load c d img) img) := .again
  rw [stable] at again
  have units := (usage_once j k (active.2.2.1 auth.1)).1
  rw [normalize] at units
  have debit : d.session.bill = live.bill := by rw [done]; rfl
  refine ⟨.cons (Step.crash (k := k)) (.cons Step.recover (.cons again .nil)), done,
    disk.2.2.1, disk.2.2.2, debit, ?_, by rw [debit]; rfl, disk.2.2.1.2.2.2.1, stable, ?_⟩
  · rw [done, units]; exact (live_tool c u reach).2.2.2.2.1.symm
  · intro room
    rw [done, ← normalize]
    exact completion_boundary j k valid.2.1 room

@[coder_level 3] theorem closed {j k d img a q}
    (reach : Reachable (system c u) (.stopped j k d img)) (hit : Step c u (.stopped j k d img) a q) :
    a = .recover ∧ q = .stopped j k d img ∧ Durable j d ∧ Balanced d.session := by
  have valid : Slice.Valid c (.stopped j k d) := ((safe c u).reachable reach).1.1.1
  obtain ⟨⟨rfl, _, _⟩, rfl, dur, bal⟩ := valid
  cases hit with
  | again => exact ⟨rfl, by rw [Image.closed], dur, bal⟩

/-- Executable shape screen, with no normalization from `update` alone. -/
@[coder_level 0] inductive Route | text | tool | outside deriving DecidableEq

@[coder_level 1] def choose (shape : Shape) (r : Receipt) : Route :=
  match shape, r.update with
  | .text, .progress => .text
  | .batch [.update .complete], .complete => .tool
  | _, _ => .outside

@[coder_level 1] theorem routes (shape : Shape) (r : Receipt) :
    (choose shape r = .text ↔ Ordinary shape r) ∧
    (choose shape r = .tool ↔ Tool shape r) ∧
    (choose shape r = .outside ↔ ¬ Ordinary shape r ∧ ¬ Tool shape r) := by
  unfold choose Ordinary Tool singleton
  split <;> grind

@[coder_level 1] def bind (s : State) (id : Sigil.Visit) (r : Receipt) : Binding :=
  ⟨id, r, u.stamp s.bill.calls, u.base s⟩

/-- Single proposed decoded response in a live state. A successful session
check for a tool is permission to reserve, *not* to post immediately. -/
@[coder_level 2] def offer (s : State) (shape : Shape) (id : Sigil.Visit) (r : Receipt) : Action × Phase :=
  match step c s (.post id r) with
  | none => (.reject (.post id r), .live s)
  | some t => match choose shape r with
    | .text => (.direct shape id r, .live t)
    | .tool => let b := bind u s id r
               (.reserve shape b, .held s b (Image.capture (b.job c s)))
    | .outside => (.denyDirect shape id r, .live s)

@[coder_level 2] theorem offer_step (s : State) (shape : Shape) (id : Sigil.Visit) (r : Receipt) :
    let out := offer c u s shape id r
    Step c u (.live s) out.1 out.2 := by
  unfold offer
  cases h : step c s (.post id r) with
  | none => exact .reject h
  | some t =>
    cases route : choose shape r with
    | text => exact .direct ((routes shape r).1.mp route) h
    | outside => exact .denyDirect (((routes shape r).2.2.mp route).1)
    | tool =>
      simp [step] at h
      exact .reserve ⟨(routes shape r).2.1.mp route, ⟨rfl,rfl⟩, h.1.1, h.1.2⟩

/-- The ordinary validator can accept a candidate which is only reserved
here, or which is outside the selective profile. Its post-state is *not*
used for either of those outcomes. -/
@[coder_level 3] theorem checked {s : State} (reach : Reachable (system c u) (.live s))
    (shape : Shape) (id : Sigil.Visit) (r : Receipt) :
    let e := Event.post id r
    let o := Attempts.check (Attempts.session c) s e
    let out := offer c u s shape id r
    (o.verdict = .rejected → out = (.reject e, .live s)) ∧
    (o.verdict = .accepted →
      (Ordinary shape r → out = (.direct shape id r, .live o.after)) ∧
      (Tool shape r → let b := bind u s id r; out = (.reserve shape b, .held s b (Image.capture (b.job c s)))) ∧
      (choose shape r = .outside → out = (.denyDirect shape id r, .live s))) := by
  have active : Slice.Active c s := ((safe c u).reachable reach).1.1.1
  have check := Attempts.checked (Attempts.session c) (Session.safe c) active.1 (.post id r)
  dsimp only
  rw [check, show (Attempts.session c).eval s (.post id r) = step c s (.post id r) from rfl]
  cases h : step c s (.post id r) with
  | none => simp [offer, h]
  | some t =>
    refine ⟨by simp, fun _ => ⟨?_,?_,?_⟩⟩
    · intro text; simp [offer, h, (routes shape r).1.mpr text]
    · intro tool; simp [offer, h, (routes shape r).2.1.mpr tool]
    · intro bad; simp [offer, h, bad]

@[coder_level 2] theorem join {p q t xs ys} (first : Trace c u p xs q) (last : Trace c u q ys t) :
    Trace c u p (xs ++ ys) t := by
  induction first with
  | nil => exact last
  | cons hit _ ih => exact .cons hit (ih last)

/-- Absence of a live crash edge is a domain restriction, not a crash
safety claim about ordinary text or an uncheckpointed tool reply. -/
@[coder_level 1] theorem no_live_cut (s : State) (b : Binding) (k : Cut) :
    ¬ Allowed c u (.live s) (.crash b k) ∧ ∀ q, ¬ Step c u (.live s) (.crash b k) q := by
  refine ⟨fun h => h.1, ?_⟩
  intro q hit; cases hit

/-- Every exact offer takes the held route rather than the direct one;
a change in any normalized field, including base totals, changes the binding. -/
@[coder_level 2] theorem capture_exact {s : State} {shape : Shape} {b : Binding}
    (accepted : Offer c u s shape b) :
    offer c u s shape b.id b.receipt =
      (.reserve singleton b, .held s b (Image.capture (b.job c s))) ∧
    Step c u (.live s) (.denyDirect shape b.id b.receipt) (.live s) ∧
    ∀ q, ¬ Step c u (.live s) (.direct shape b.id b.receipt) q := by
  obtain ⟨tool, allocated, pending, key⟩ := accepted
  have same : bind u s b.id b.receipt = b := by
    obtain ⟨stamp, basis⟩ := allocated
    unfold bind
    rw [← stamp, ← basis]
  have post : step c s b.post = some (posted c s b.receipt) := by
    simp [Reservation.Binding.post, step, pending, key]
  have noText : ¬ Ordinary shape b.receipt := fun h => exclusive h tool
  refine ⟨?_, .denyDirect noText, fun _ h => noText ((ordinary_iff c u).mp h).1⟩
  unfold Reservation.Binding.post at post
  simp only [offer, post, (routes shape b.receipt).2.1.mpr tool, same]
  rw [tool.1]

namespace Demo

@[coder_level 0] def cfg := Session.fixture 100

/-- Illustrative allocator; a transcript save can also occur between replies. -/
@[coder_level 1] def supply : Supply where
  stamp i := 70 + i
  unique := by intro i j h; omega
  base s := ⟨9 + 2 * s.bill.calls, {}, s.bill.calls⟩

@[coder_level 1] def seed := initial cfg
@[coder_level 0] def first := fresh cfg seed
@[coder_level 1] def waiting := dispatched seed ⟨63, [first]⟩
@[coder_level 0] def text := measured .progress
@[coder_level 1] def progress := posted cfg waiting text
@[coder_level 0] def second := fresh cfg progress
@[coder_level 1] def source := dispatched progress ⟨62, [second, first]⟩
@[coder_level 1] def tool := bind supply source second (measured .complete)
@[coder_level 1] def job := tool.job cfg source
@[coder_level 1] def held := Phase.held source tool (Image.capture job)
@[coder_level 1] def done := posted cfg source tool.receipt
@[coder_level 0] def changed := {tool with receipt := {tool.receipt with update := .pause}}
@[coder_level 0] def oldStamp := {tool with stamp := 70}
@[coder_level 0] def oldBase := {tool with base := {tool.base with replies := 0}}

@[coder_level 1] def mixed : List Action :=
  [.accept (.send first), .direct .text first text, .accept (.send second),
   .reject (.post first text), .denyDirect .text second tool.receipt,
   .denyReserve singleton oldStamp, .denyReserve singleton oldBase,
   .reserve singleton tool, .mismatch changed]

@[coder_level 1] theorem shapes :
    choose .text text = .text ∧ choose singleton tool.receipt = .tool ∧
    choose .text tool.receipt = .outside ∧ choose singleton text = .outside ∧
    choose (.batch [.read]) text = .outside ∧ choose (.batch [.shell 7]) text = .outside ∧
    choose (.batch [.update .complete, .read]) tool.receipt = .outside ∧
    choose (.batch [.update .pause]) tool.receipt = .outside ∧
    choose (.batch []) text = .outside ∧ choose .unsupported text = .outside := by decide

@[coder_level 3] theorem denied :
    step cfg source tool.post = some done ∧
    Step cfg supply (.live source) (.denyDirect .text second tool.receipt) (.live source) ∧
    (∀ q, ¬ Step cfg supply (.live source) (.direct singleton second tool.receipt) q) ∧
    (∀ q, ¬ Step cfg supply (.live source) (.accept tool.post) q) ∧
    oldStamp.stamp = supply.stamp 0 ∧ oldBase.base.generation = tool.base.generation ∧
    ¬ Offer cfg supply source singleton oldStamp ∧ ¬ Offer cfg supply source singleton oldBase := by
  have deny := no_bypass cfg supply (.live source) singleton second tool.receipt rfl
  refine ⟨rfl, .denyDirect ?_, deny.2.2.1, deny.2.2.2, rfl, rfl, ?_, ?_⟩
  · intro h; have bad : Goal.Update.complete = .progress := h.2; contradiction
  · intro h; have bad : 70 = (71 : Nat) := h.2.1.1; contradiction
  · intro h; have bad : 0 = (1 : Nat) := congrArg Journal.Ledger.replies h.2.1.2; contradiction

@[coder_level 3] theorem swapped :
    Image.capture (changed.job cfg source) = Image.capture job ∧ changed ≠ tool ∧
    (∀ q, ¬ Step cfg supply held (.settle changed) q) ∧
    ∀ k q, ¬ Step cfg supply held (.crash changed k) q := by
  have diff : changed ≠ tool := by
    intro eq
    have bad : Goal.Update.pause = .complete := congrArg (fun b => b.receipt.update) eq
    contradiction
  have deny := fun k => locked cfg supply source tool changed (Image.capture job) k diff
  exact ⟨rfl, diff, (deny .reserved).2.2.1, fun k => (deny k).2.2.2.1⟩

@[coder_level 4] theorem path :
    (system cfg supply).init (.live seed) ∧ Trace cfg supply (.live seed) mixed held ∧
    Reachable (system cfg supply) held ∧
    mixed.filterMap project = [.accept (.send first), .accept (.post first text),
      .accept (.send second), .reject (.post first text)] ∧
    progress.bill.calls = 1 ∧ progress.goal.used = 27 ∧ progress.goal.status = .active ∧
    second.serial = 2 ∧ tool.stamp = 71 ∧ tool.base.replies = 1 := by
  have init : (system cfg supply).init (.live seed) :=
    ⟨seed, ⟨rfl, by simp [Admissible, cfg, Session.fixture, Option.mem_def]⟩, rfl⟩
  have send : Step cfg supply (.live seed) (.accept (.send first)) (.live waiting) := .accept trivial rfl
  have paid : Step cfg supply (.live waiting) (.direct .text first text) (.live progress) :=
    .direct ⟨rfl,rfl⟩ rfl
  have send2 : Step cfg supply (.live progress) (.accept (.send second)) (.live source) :=
    .accept trivial rfl
  have stale : Step cfg supply (.live source) (.reject (.post first text)) (.live source) := .reject rfl
  have reserve : Step cfg supply (.live source) (.reserve singleton tool) held :=
    .reserve ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl,rfl⟩
  have badStamp := denied.2.2.2.2.2.2.1
  have badBase := denied.2.2.2.2.2.2.2
  have run : Trace cfg supply (.live seed) mixed held :=
    .cons send (.cons paid (.cons send2 (.cons stale (.cons denied.2.1
      (.cons (Step.denyReserve badStamp) (.cons (Step.denyReserve badBase)
        (.cons reserve (.cons (Step.mismatch swapped.2.1) .nil))))))))
  exact ⟨init, run, run.reachable (.start init), rfl, rfl,rfl,rfl,rfl,rfl,rfl⟩

@[coder_level 4] theorem live :
    Trace cfg supply (.live seed) (mixed ++ [.settle tool, .reject tool.post]) (.live done) ∧
    done.goal.status = .complete ∧ done.goal.used = 54 ∧ done.bill.calls = 2 ∧
    done.bill.input = 200 ∧ done.bill.cached = 160 ∧ done.bill.output = 14 ∧
    done.tickets.used = [second,first] ∧ ticket cfg done = none := by
  have post : Step cfg supply held (.settle tool) (.live done) := .settle
  have dup : Step cfg supply (.live done) (.reject tool.post) (.live done) := .reject rfl
  exact ⟨join cfg supply path.2.1 (.cons post (.cons dup .nil)),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

@[coder_level 4] theorem recovered (k : Cut) :
    let d := settled job k
    Trace cfg supply (.live seed) (mixed ++ [.crash tool k,.recover,.recover])
      (.stopped job k d (Image.capture job)) ∧
    Durable job d ∧ Balanced d.session ∧ d.session.bill = done.bill ∧
    d.session.bill.calls = 2 ∧ d.session.goal.used = 54 ∧ d.billing.entries = 1 ∧
    d.session.goal.status = (if committed k then .complete else .paused) := by
  intro d
  obtain ⟨run, eq, dur, bal, bill, units, calls, entries, _, status⟩ :=
    recovery cfg supply (s := source) (b := tool) (img := Image.capture job) path.2.2.1 k
  rw [eq] at run dur bal bill units calls entries status
  exact ⟨join cfg supply path.2.1 run, dur, bal, bill, calls, units, entries, status rfl⟩

/-- Small observable predictions for the executable live admission boundary. -/
@[coder_level 0] def reading : Action × Phase → List Nat
  | (.direct .., .live s) => [1, s.bill.calls, s.goal.used, s.pending.toNat]
  | (.reserve .., .held s b p) => [2, s.bill.calls, s.goal.used, s.pending.toNat,
      b.id.serial, b.stamp, b.base.replies, p.generation, p.stamp, p.output.getD 0]
  | (.reject _, .live s) => [3, s.bill.calls, s.goal.used, s.pending.toNat]
  | (.denyDirect .., .live s) => [4, s.bill.calls, s.goal.used, s.pending.toNat]
  | _ => []

@[coder_level 2] theorem screen :
    reading (offer cfg supply waiting .text first text) = [1,1,27,0] ∧
    reading (offer cfg supply source .text first text) = [3,1,27,1] ∧
    reading (offer cfg supply source .text second tool.receipt) = [4,1,27,1] ∧
    reading (offer cfg supply source (.batch [.read]) second text) = [4,1,27,1] ∧
    reading (offer cfg supply source singleton second tool.receipt) = [2,1,27,1,2,71,1,11,71,7] := by
  decide

end Demo
end Coder.System.Selective
