import Coder.System.Chronology
import Coder.System.Handles
import Coder.System.RuntimeCut

/-! The saved reminder matters to authority, not only to event order.
Recover the reservation basis from the *prefix* of the mixed observations
and test it against the unique pre-reserve state. One successful attempt per
logical turn, no concurrent saves. No observer supplies absolute identity,
a price, the normalized receipt or the writer's stamp allocation. -/
namespace Coder.System.MixedJoin
open Session VisitBridge
open Common (Rows)
open Reservation (Binding)

-- A booking coordinate, not a private handle or a physical attempt ID.
@[coder_level 0] structure Anchor where
  generation : Nat
  replies : Nat
  turn : Nat
  deriving DecidableEq

@[coder_level 1] def Anchor.bind (a : Anchor) (c : Config) (o : Lineage.Origin) (u : Receipt) : Binding :=
  ⟨key c a.turn,u,o.stamp a.replies,⟨o.generation + a.generation,{},a.replies⟩⟩

-- The merged clock carries two tagged schemas. The admission generation
-- counts the initial save; delivery deltas are relative to that save.
@[coder_level 0] def tag (r : List Nat) : Option (Nat × Nat × Nat) := do
  match ← r[0]? with
  | 0 => return (0,← r[1]?,← r[2]?)
  | 1 => return (1,← r[3]?,← r[4]?)
  | _ => none

-- Case 4, tagged common chronology: 16..27 = Consider through Received.
-- Neither a settlement sample for this tool nor later rows are read.
@[coder_level 2] def read (rows : Rows) : Option Anchor := do
  let block := (rows.drop 15).take 12
  let [consider,cost,save,start,check1,check2,prepared,send,request,peer,wire,received] := block | none
  let number ← start[2]?
  guard (block.mapM tag == some [(0,14,0),(1,1,1),(0,16,0),(0,5,number),(1,1,1),(1,1,1),
    (0,6,0),(0,7,0),(1,3,0),(0,18,200),(1,4,200),(0,8,0)])
  let delta ← save[5]?
  let prior ← received[9]?
  let items ← save[6]?
  guard (delta != 0 && consider[5]? == some (delta-1) && cost[11]? == some delta && save[12]? == some 1)
  guard ([save,start,prepared,send,peer,received].all fun x =>
    x[5]? == some delta && x[6]? == some items && x[9]? == some prior && x[17]? == some prior)
  guard ([check1,check2,request,wire].all fun x =>
    x[11]? == some (delta+1) && x[12]? == some items && x[14]? == some prior && x[17]? == some 1)
  guard (request[13]? == some number && wire[21]? == some number &&
    wire[20]? == peer[15]? && peer[15]? == received[16]? && received[16]? == some number)
  return ⟨delta,prior,number⟩

@[coder_level 2] theorem no_future (xs ys : Rows) (enough : 27 ≤ xs.length) :
    read (xs ++ ys) = read xs := by
  have h : ((xs ++ ys).drop 15).take 12 = (xs.drop 15).take 12 := by
    rw [List.drop_append_of_le_length (by omega),List.take_append_of_le_length (by simp; omega)]
  unfold read; rw [h]

@[coder_level 0] def plan := VisitSettlement.plan
@[coder_level 0] def cfg := {fixture plan.budget with limit := plan.limit}
@[coder_level 0] def text := measured .progress
@[coder_level 0] def tool := measured .complete
@[coder_level 4] def beforeReserve (g : Bool) := (Chronology.pair g 4 plan).2.take 27

@[coder_level 4] theorem observed (g : Bool) (future : Rows) :
    read (beforeReserve g ++ future) = some ⟨2,1,2⟩ := by
  have same : (Chronology.pair false 4 plan).2 = (Chronology.pair true 4 plan).2 :=
    (Chronology.joined ⟨4,by decide⟩).2.2
  have eq : beforeReserve g = beforeReserve false := by
    cases g
    · rfl
    · unfold beforeReserve; rw [same]
  rw [eq,no_future _ _ (by decide +kernel)]
  decide +kernel

-- Deterministic normalized participant transitions: the whole state,
-- not just the final total, is fixed by a concrete action prefix.
@[coder_level 1] theorem functional {c : Config} {o : Lineage.Origin} {s t u : Lineage.Node}
    {a : Lineage.Action} (h : Lineage.Step c o s a t) (k : Lineage.Step c o s a u) : t = u := by
  cases h with
  | repairLoss => cases k; rfl
  | run left =>
    cases k with
    | run right =>
      cases left <;> cases right <;> first | rfl | grind

@[coder_level 2] theorem unique {c : Config} {o : Lineage.Origin} {s t u : Lineage.Node}
    {xs : List Lineage.Action} (h : Lineage.Trace c o s xs t) (k : Lineage.Trace c o s xs u) : t = u := by
  induction h with
  | nil => cases k; rfl
  | cons first _ ih =>
    cases k with
    | cons other rest =>
      cases functional first other
      exact ih rest

-- Recover graph callbacks from the tagged chronology of EITHER engine.
-- This is a check on the entire schedule, separate from the prefix reader.
@[coder_level 0] def untag : List Nat → Option Common.Event
  | 0 :: p :: r :: xs => some ⟨p,r,xs⟩
  | _ => none

@[coder_level 2] def recoverVisits (rows : Rows) : Option Rows := do
  let shared ← (rows.filter fun r => r.head? == some 0).mapM untag
  let graph ← Common.recover true 4 plan shared
  return graph.filterMap VisitSettlement.callback

@[coder_level 0] theorem invert (xs : List Common.Event) :
    (xs.map (fun e => 0 :: e.phase :: e.result :: e.state)).mapM untag = some xs := by
  induction xs with
  | nil => rfl
  | cons e xs ih => simp [List.mapM_cons,untag,ih]

@[coder_level 1] def events := VisitLink.notifications cfg VisitSettlement.report

@[coder_level 4] theorem callbacks (g : Bool) :
    recoverVisits (Chronology.pair g 4 plan).2 = some (events.map VisitSettlement.encode) ∧
    VisitLink.accepts cfg VisitSettlement.report events = true := by
  have joined := Chronology.joined ⟨4,by decide⟩
  have whole : Chronology.complete g 4 plan := by cases g; exact joined.1; exact joined.2.1
  have check := (Common.certified (i := 4) (p := plan) rfl).1
  obtain ⟨xs,_,left,right,_,inverse⟩ := (Common.checked ..).mp (Bool.and_eq_true_iff.mp check).1
  have stream : Common.trace g plan (VisitReplay.history g 4 plan) = xs := by
    cases g; exact left; exact right
  obtain ⟨_,_,_,_,echo,_,ok,_⟩ := Common.joined
  refine ⟨?_,ok⟩
  unfold recoverVisits
  rw [whole.2.2.2.1,invert,stream]
  change (Common.recover true 4 plan xs).bind (fun gr => some (gr.filterMap VisitSettlement.callback)) = _
  rw [inverse]
  exact congrArg some echo

@[coder_level 3] def paid := first cfg text
@[coder_level 1] def round := delivered cfg paid 0 tool
@[coder_level 3] def done := Turns.next cfg paid round

-- Derive the premise of the private handle proof via the actual admission
-- grant on the saved Sample. No assumed queue bit or permit for request 2.
@[coder_level 4] theorem enabled (g : Bool) : ¬ Progress.Denial cfg paid := by
  let x : VisitReplay.Sample := {state := initial cfg}
  let y := Admission.reminder (Admission.settle cfg true x 0 false text)
  have ok : Admissible cfg := by simp [cfg,plan,VisitSettlement.plan,fixture,Admissible,Option.mem_def]
  have openGrant : Admission.grant cfg true x.state = some ⟨2,[key cfg 1]⟩ := rfl
  have sync : Admission.Synced cfg y :=
    (Admission.saved (Admission.preserve (Admission.start cfg ok) openGrant 0 false text).1).1
  have next : Admission.grant cfg g y.state = some ⟨1,[key cfg 2,key cfg 1]⟩ := by cases g <;> rfl
  have allowed : Permit cfg paid (.send (fresh cfg paid)) := (Admission.preserve sync next 0 true tool).2.1
  exact fun no => (Progress.stopped cfg (v := 0) ⟨sync.1,sync.2.1,by decide⟩ no).permit _ allowed

@[coder_level 0] def prior (o : Lineage.Origin) : Lineage.Book := [⟨o.stamp 0,text.call⟩]
@[coder_level 1] def start : Lineage.Node := (.live (initial cfg),[])
@[coder_level 1] def waiting (o : Lineage.Origin) (w : State) : Lineage.Node := (.live w,prior o)
@[coder_level 2] def held (o : Lineage.Origin) (w : State) (b : Binding) : Lineage.Node :=
  (.held w b (Image.capture (b.job cfg w)),prior o)
@[coder_level 3] def endAt (o : Lineage.Origin) : Lineage.Node := (.live done,VisitSettlement.book o text tool)
@[coder_level 3] def actions (o : Lineage.Origin) (n : Nat) :=
  RuntimeCut.ledger cfg o text tool (RuntimeCut.cut n)

-- Exact local phase boundaries, including the silent (for the charge
-- participant) Perform step. There is no third provider action at 41.
@[coder_level 2] def node (o : Lineage.Origin) (w : State) (b : Binding) (n : Nat) : Lineage.Node :=
  if n < 37 then waiting o w else if n < 39 then held o w b else endAt o

@[coder_level 3] theorem localize (o : Lineage.Origin) {w : State}
    (window : Continuation.Issued cfg paid round [] w done) :
    Lineage.Trace cfg o start (actions o 36) (waiting o w) := by
  have send : step cfg paid (.send (key cfg 2)) = some w := by
    obtain ⟨p,h,tail⟩ := (PendingInputs.cons_iff ..).mp window.run
    cases tail; exact h
  have ok : Admissible cfg := by simp [cfg,plan,VisitSettlement.plan,fixture,Admissible,Option.mem_def]
  obtain ⟨firstPending,firstHit,firstPost⟩ := (submit (r := text) ok rfl).2.1
  have ordinary : Selective.Step cfg o.supply (.live firstPending)
      (.direct .text (key cfg 1) text) (.live paid) := .direct ⟨rfl,rfl⟩ firstPost
  have firstSend : Selective.Step cfg o.supply (.live (initial cfg))
      (.accept (.send (key cfg 1))) (.live firstPending) := .accept trivial firstHit
  have again : Selective.Step cfg o.supply (.live paid)
      (.accept (.send (key cfg 2))) (.live w) := .accept trivial send
  exact .cons (Lineage.Step.run firstSend) (.cons (Lineage.Step.run ordinary)
    (.cons (Lineage.Step.run again) .nil))

-- Invert the concrete successor actions at an identified cut. In
-- particular the trailing proof challenge cannot be counted as a write.
@[coder_level 2] theorem reject {o : Lineage.Origin} {p q : Lineage.Node} {e : Event}
    (run : Lineage.Trace cfg o p [.run (.reject e)] q) : p = q := by
  cases run with
  | cons hit rest =>
    cases rest
    change Lineage.Step _ _ _ _ _ at hit
    cases hit with | run sub => cases sub; rfl

@[coder_level 3] theorem edges {o : Lineage.Origin} {w : State} {b : Binding} {q : Lineage.Node}
    (tail : Lineage.Trace cfg o (waiting o w) [.run (.reserve Selective.singleton b),
      .run (.settle b),.run (.reject (.send (key cfg 3)))] q) :
    Lineage.Step cfg o (waiting o w) (.run (.reserve Selective.singleton b)) (held o w b) ∧
    Lineage.Step cfg o (held o w b) (.run (.settle b)) q := by
  cases tail with
  | cons hit rest =>
    change Lineage.Step _ _ _ _ _ at hit
    cases hit with
    | run sub =>
      cases sub with
      | reserve offer =>
        cases rest with
        | cons paid last =>
          rw [← reject last]
          exact ⟨.run (.reserve offer),paid⟩

-- Before booking, identity is unique for the supplied normalized receipt.
-- After booking the entire binding is frozen, including the receipt.
@[coder_level 3] theorem exclusive {c : Config} {o : Lineage.Origin} {xs : Lineage.Book}
    {w : State} {b : Binding} (guarded : Lineage.Guard c o xs (.live w)
      (.run (.reserve Selective.singleton b))) (x : Binding) (same : x.receipt = b.receipt) :
    Lineage.Guard c o xs (.live w) (.run (.reserve Selective.singleton x)) ↔ x = b := by
  refine ⟨fun ok => ?_,fun eq => eq.symm ▸ guarded⟩
  obtain ⟨_,⟨stamp,base⟩,_,id,_⟩ := guarded.1.1
  obtain ⟨_,⟨stamp',base'⟩,_,id',_⟩ := ok.1.1
  have sid := id'.trans id.symm
  have st := stamp'.trans stamp.symm
  have bs := base'.trans base.symm
  cases x; cases b; congr

@[coder_level 2] theorem snoc {c : Config} {o : Lineage.Origin} {p q z : Lineage.Node}
    {xs : List Lineage.Action} {a : Lineage.Action}
    (head : Lineage.Trace c o p xs q) (hit : Lineage.Step c o q a z) :
    Lineage.Trace c o p (xs ++ [a]) z := by
  induction head with
  | nil => exact .cons hit .nil
  | cons first _ ih => exact .cons first (ih hit)

-- Every budget from the second returned ask onward. The graph sites
-- before reserve are not a debit; neither is completed tool performance.
@[coder_level 4] theorem cuts {o : Lineage.Origin} {w : State} {b : Binding}
    (id : b = Selective.bind o.supply paid (key cfg 2) tool)
    (pre : Lineage.Trace cfg o start (actions o 36) (waiting o w))
    (reserve : Lineage.Step cfg o (waiting o w) (.run (.reserve Selective.singleton b)) (held o w b))
    (post : Lineage.Step cfg o (held o w b) (.run (.settle b)) (endAt o))
    (n : Nat) (asked : 32 ≤ n) (q : Lineage.Node) :
    Lineage.Trace cfg o start (actions o n) q ↔ q = node o w b n := by
  subst b
  suffices run : Lineage.Trace cfg o start (actions o n) (node o w _ n) from
    ⟨fun h => unique h run,fun eq => eq.symm ▸ run⟩
  have heldRun := snoc pre reserve
  have closed := snoc heldRun post
  by_cases large : 41 ≤ n
  · rw [actions,(RuntimeCut.boundary n).2.2.2.1.mpr large,node,ite_eq_right (by omega),ite_eq_right (by omega)]
    exact closed
  have nums : n=32 ∨ n=33 ∨ n=34 ∨ n=35 ∨ n=36 ∨ n=37 ∨ n=38 ∨ n=39 ∨ n=40 := by omega
  rcases nums with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact pre
  · exact pre
  · exact pre
  · exact pre
  · exact pre
  · exact heldRun
  · exact heldRun
  · exact closed
  · exact closed

@[coder_level 1] theorem submitted (o : Lineage.Origin) : Reachable (Lineage.system cfg o) start :=
  .start ⟨⟨_,⟨rfl,by simp [cfg,plan,VisitSettlement.plan,fixture,Admissible,Option.mem_def]⟩,rfl⟩,rfl⟩

-- Contract of this one reservation, including the prefix states at all
-- budgets. This is not an invariant of arbitrary reservation machines.
@[coder_level 4] def Booking (o : Lineage.Origin) (w : State) (b : Binding) : Prop :=
    Lineage.Linked o (prior o) w ∧ b.base = Lineage.basis o (prior o) ∧
    b.stamp ∉ (prior o).map Lineage.Entry.stamp ∧ Permit cfg w b.post ∧
    (∀ x : Binding, x.receipt = tool →
      (Lineage.Guard cfg o (prior o) (.live w) (.run (.reserve Selective.singleton x)) ↔ x = b) ∧
      ((∃ q, Lineage.Step cfg o (waiting o w) (.run (.reserve Selective.singleton x)) q) ↔ x = b)) ∧
    (∀ x, (∃ q, Lineage.Step cfg o (held o w b) (.run (.settle x)) q) ↔ x = b) ∧
    (∀ n, 32 ≤ n → ∀ q, Lineage.Trace cfg o start (actions o n) q ↔ q = node o w b n) ∧
    Lineage.Linked o (prior o ++ [⟨b.stamp,b.receipt.call⟩]) done

-- Establish the exact state of the booking from a completed history, not
-- from the presence of a classify or reserve label in isolation.
@[coder_level 4] theorem booking {o : Lineage.Origin} {w : State} {b : Binding}
    (id : b = Selective.bind o.supply paid (key cfg 2) tool)
    (window : Continuation.Issued cfg paid round [] w done)
    (run : Lineage.Trace cfg o start (VisitSettlement.actions cfg o text tool) (endAt o)) :
    Booking o w b := by
  have full : Lineage.Trace cfg o start (actions o 36 ++ [.run (.reserve Selective.singleton b),
      .run (.settle b),.run (.reject (.send (key cfg 3)))]) (endAt o) := by
    rw [← RuntimeCut.split cfg o text tool 36] at run
    rw [id]; exact run
  have pre := localize o window
  obtain ⟨mid,head,tail,_,_,_,_⟩ := Lineage.prefixes cfg o (submitted o) full
  rw [unique head pre] at tail
  obtain ⟨reserve,post⟩ := edges tail
  have reach := pre.reachable (submitted o)
  have good := Lineage.safe cfg o
  have guardAt : Lineage.Guard cfg o (prior o) (.live w) (.run (.reserve Selective.singleton b)) :=
    good.dispatch reach reserve
  have final := good.reachable (Reachable.next (.next reach reserve) post)
  refine ⟨(good.reachable reach).2,guardAt.2.1,guardAt.2.2,guardAt.1.1.2.2,?_,?_,
    cuts id pre reserve post,?_⟩
  · intro x same
    have eq := exclusive guardAt x (show x.receipt = b.receipt by rw [id]; exact same)
    exact ⟨eq,fun ⟨_,hit⟩ => eq.mp (good.dispatch reach hit),fun h => h.symm ▸ ⟨_,reserve⟩⟩
  · intro x
    refine ⟨fun ⟨q,hit⟩ => ?_,fun h => h.symm ▸ ⟨_,post⟩⟩
    cases hit with | run sub => cases sub; rfl
  · rw [id]; exact final.2

-- A stale generation still allows a Session post for the identical
-- logical key and receipt. Only the booking boundary sees the stale base.
@[coder_level 0] def stale (b : Binding) : Binding :=
  {b with base := {b.base with generation := b.base.generation - 1}}

@[coder_level 4] theorem reject_stale {o : Lineage.Origin} {w : State} {b : Binding}
    (book : Booking o w b) :
    Permit cfg w (stale b).post ∧
    Lineage.Step cfg o (waiting o w) (.run (.denyReserve Selective.singleton (stale b))) (waiting o w) ∧
    ¬ Lineage.Guard cfg o (prior o) (.live w) (.run (.reserve Selective.singleton (stale b))) ∧
    ∀ q, ¬ Lineage.Step cfg o (waiting o w) (.run (.reserve Selective.singleton (stale b))) q := by
  have run := (book.2.2.2.2.2.2.1 36 (by decide) (waiting o w)).mpr rfl
  have reach := run.reachable (submitted o)
  have gen : b.base.generation = o.generation + 2 := by
    rw [book.2.1,Lineage.reconstruct]; rfl
  have bad : (stale b).base ≠ Lineage.basis o (prior o) := by
    rw [← book.2.1]
    intro eq
    have drop : b.base.generation - 1 = b.base.generation := congrArg Journal.Ledger.generation eq
    omega
  exact ⟨book.2.2.2.1,Lineage.stale cfg o (shape := Selective.singleton) reach (.inl bad)⟩

-- A code-level iff for any supplied alternative coordinates. This uses
-- the origin only after decoding, never to choose a row or generation.
@[coder_level 4] theorem coordinates {o : Lineage.Origin} {w : State} {a : Anchor}
    (book : Booking o w (a.bind cfg o tool)) (x : Anchor) :
    Lineage.Guard cfg o (prior o) (.live w) (.run (.reserve Selective.singleton (x.bind cfg o tool))) ↔
      x = a := by
  rw [(book.2.2.2.2.1 (x.bind cfg o tool) rfl).1]
  refine ⟨fun eq => ?_,fun h => h ▸ rfl⟩
  have g : o.generation + x.generation = o.generation + a.generation :=
    congrArg (fun b => b.base.generation) eq
  have r : x.replies = a.replies := congrArg (fun b => b.base.replies) eq
  have t : x.turn = a.turn := congrArg (fun b => b.id.serial) eq
  cases x; cases a; simp_all only [Nat.add_left_cancel_iff]

-- Same observable preparation, same pending state, same exact booking and
-- settlement for the supplied origin. No completion rows used to choose b.
@[coder_level 4] theorem joined (g : Bool) (o : Lineage.Origin) :
    let f := Handles.expected cfg.limit 0
    let h := Handles.Completion.ending cfg.limit
    recoverVisits (Chronology.pair g 4 plan).2 = some (events.map VisitSettlement.encode) ∧
    ∃ a w, (∀ future, read (beforeReserve g ++ future) = some a) ∧
      Continuation.Issued cfg paid round [] w done ∧
      Handles.Completion.last cfg paid done f = some (h,⟨h.result.visit,.calls a.turn⟩) ∧
      VisitSettlement.starts events "ask" = [f.ask.visit,h.ask.visit] ∧
      VisitSettlement.starts events "reserve" = [h.result.visit+1] ∧
      VisitSettlement.starts events "finish" = [f.answer.visit,h.answer.visit] ∧
      let b := a.bind cfg o tool
      Booking o w b ∧
      (∀ x : Anchor, Lineage.Guard cfg o (prior o) (.live w)
        (.run (.reserve Selective.singleton (x.bind cfg o tool))) ↔ x = a) ∧
      Permit cfg w (stale b).post ∧
      Lineage.Step cfg o (waiting o w) (.run (.denyReserve Selective.singleton (stale b))) (waiting o w) ∧
      ¬ Lineage.Guard cfg o (prior o) (.live w) (.run (.reserve Selective.singleton (stale b))) ∧
      ∀ q, ¬ Lineage.Step cfg o (waiting o w) (.run (.reserve Selective.singleton (stale b))) q := by
  intro f h
  obtain ⟨echo,checked⟩ := callbacks g
  have range : VisitFuel.Range cfg := by unfold VisitFuel.Range; decide
  have ok : Admissible cfg := by simp [cfg,plan,VisitSettlement.plan,fixture,Admissible,Option.mem_def]
  have cap : ∀ m ∈ cfg.cap, 0 < m := by simp [cfg,plan,VisitSettlement.plan,fixture]
  obtain ⟨_,_,_,⟨w,issued⟩,last,asks,_,reserve,_,finish,_,_,run,_⟩ :=
    Handles.Completion.joint (r := text) (u := tool) o range ok cap ⟨rfl,rfl⟩ ⟨rfl,rfl⟩ (enabled g) checked
  rw [VisitSettlement.projection o text tool checked] at run
  let a := Anchor.mk 2 1 2
  have book : Booking o w (a.bind cfg o tool) := booking rfl issued run
  exact ⟨echo,a,w,observed g,issued,last,asks,reserve,finish,book,coordinates book,reject_stale book⟩

-- Stop a replay at the graph budget, supplying only the first thirteen
-- admission samples (up to and including the second held peer). This is
-- the common clock, not the raw callback stream or its failure messages.
@[coder_level 4] def through (n : Nat) : Rows :=
  let admitted := (RuntimeCut.cut n).map Entry.id
  let d := (VisitReplay.history true 4 plan).takeWhile fun r =>
    (r[5]?).any admitted.contains
  let a := (Admission.history true 4 plan).take 13
  (a.take 3).map (fun x => 1 :: x.drop 1) ++ (Chronology.weave true false 0 (a.drop 3) d).2

@[coder_level 4] theorem plateau (n : Nat) (sent : 32 ≤ n) (unpaid : n < 39) :
    through n = beforeReserve true := by
  have small : ∀ k : Fin 7, through (32+k.val) = beforeReserve true := by decide +kernel
  simpa only [Nat.add_sub_of_le sent] using small ⟨n-32,by omega⟩

-- The anchor is recoverable, but *whether* reserve has occurred is not.
-- No decoder of just this common history can be correct at both cuts.
@[coder_level 4] theorem no_decoder (o : Lineage.Origin) (decode : Rows → Lineage.Node) :
    ¬ (Lineage.Trace cfg o start (actions o 36) (decode (through 36)) ∧
       Lineage.Trace cfg o start (actions o 37) (decode (through 37))) := by
  obtain ⟨_,a,w,_,_,_,_,_,_,book,_⟩ := joined true o
  have locate := book.2.2.2.2.2.2.1
  rintro ⟨pre,post⟩
  have live := (locate 36 (by decide) _).mp pre
  have heldAt := (locate 37 (by decide) _).mp post
  rw [plateau 36 (by decide) (by decide)] at live
  rw [plateau 37 (by decide) (by decide)] at heldAt
  have bad := live.symm.trans heldAt
  simp [node,waiting,held] at bad

namespace Controls

-- Move both clocks back by one save across the whole read window. Local
-- equality and the offset between clocks still hold. This is not a
-- simulated session edit: it challenges the independent binding check.
@[coder_level 1] def shift (rows : Rows) : Rows := rows.mapIdx fun i r =>
  if i < 15 then r else r.modify (if r.head? == some 0 then 5 else 11) Nat.pred

@[coder_level 4] theorem counterexample (g : Bool) (o : Lineage.Origin) :
    let fake := shift (beforeReserve g)
    ∃ x w, read fake = some x ∧ Continuation.Issued cfg paid round [] w done ∧
      Permit cfg w (x.bind cfg o tool).post ∧
      ¬ Lineage.Guard cfg o (prior o) (.live w) (.run (.reserve Selective.singleton (x.bind cfg o tool))) := by
  intro fake
  obtain ⟨_,a,w,decode,issued,_,_,_,_,_,auth,post,_⟩ := joined g o
  have actual : a = ⟨2,1,2⟩ := Option.some.inj ((decode []).symm.trans (observed g []))
  subst a
  refine ⟨⟨1,1,2⟩,w,?_,issued,post,fun hit => ?_⟩
  · cases g <;> decide +kernel
  · have bad := (auth ⟨1,1,2⟩).mp hit
    contradiction

-- Missing or shifted milestones, wrong attempts, and a false cost result.
@[coder_level 4] theorem malformed :
    let rows := beforeReserve true
    let edit := Common.Controls.put rows
    (rows.take 26).length = 26 ∧
    [rows.take 26,rows.eraseIdx 17,rows.eraseIdx 18,rows.take 14 ++ rows.drop 13,
      edit 17 4 3,edit 18 5 1,edit 19 2 1,edit 24 17 0,edit 26 20 1,edit 27 17 2].all
      (fun xs => (read xs).isNone) = true := by decide +kernel

-- A second normalized completion with a different output is a possible
-- external input BEFORE booking, but cannot replace what was reserved.
@[coder_level 4] theorem receipt_boundary (o : Lineage.Origin) :
    ∃ b w, Booking o w b ∧ b.receipt = tool ∧
    let alt := {b with receipt := {tool with output := some 8}}
    (∃ q, Lineage.Step cfg o (waiting o w) (.run (.reserve Selective.singleton alt)) q) ∧
    ¬ ∃ q, Lineage.Step cfg o (held o w b) (.run (.settle alt)) q := by
  obtain ⟨_,a,w,_,_,_,_,_,_,book,_⟩ := joined true o
  let b := a.bind cfg o tool
  refine ⟨b,w,book,rfl,?_⟩
  intro alt
  have guarded := (book.2.2.2.2.1 b rfl).1.mpr rfl
  obtain ⟨_,allocation,pending,key,_⟩ := guarded.1.1
  have offer : Selective.Offer cfg o.supply w Selective.singleton alt :=
    ⟨⟨rfl,rfl⟩,allocation,pending,key⟩
  refine ⟨⟨_,.run (.reserve offer)⟩,fun hit => ?_⟩
  have eq := (book.2.2.2.2.2.1 alt).mp hit
  have impossible : some 8 = (some 7 : Option Nat) := congrArg (fun x => x.receipt.output) eq
  exact (by decide : (some 8 : Option Nat) ≠ some 7) impossible

end Controls
end Coder.System.MixedJoin
