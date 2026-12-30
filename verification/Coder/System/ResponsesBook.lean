import Coder.System.VisitBook
import Coder.System.ResponsesPort

/-! Serial ordinary Responses operations with independent retry windows.
Each block retains the entire physical word, including failed attempts.
An unfinished block need not have consumed a reply. -/
namespace Coder.System.ResponsesBook
open ResponsesPort

@[coder_level 1] structure Block where
  visit : Sigil.Visit
  wire : List Event

@[coder_level 1] def localWord (b : Block) : List Session.Event :=
  .send b.visit :: b.wire.filterMap localEvent

@[coder_level 1] def paid : Event → Option (Sigil.Visit × Session.Receipt)
  | .consume k (.ok r) => some (k.visit,r)
  | _ => none

-- Reachability and payment are conclusions. The parent supplies only the
-- actual session dispatch and port transitions; a new block must start on
-- the previous live state, not an independently initialized ledger.
@[coder_level 3] inductive Run (c : Session.Config) : Session.State → List Block → Session.State → Prop
  | nil {s} : Run c s [] s
  | cons {s v w n cap es t bs u} : Session.step c s (.send v) = some w →
      Trace ⟨c,s,v,w,n,cap⟩ (start ⟨c,s,v,w,n,cap⟩) es t →
      Run c t.live bs u → Run c s (⟨v,es⟩ :: bs) u

variable {c : Session.Config} {s t u : Session.State} {bs : List Block}

@[coder_level 3] theorem project (run : Run c s bs t) :
    VisitBook.Trace c s (bs.flatMap localWord) t := by
  have join {a b d : Session.State} {xs ys} (h : VisitBook.Trace c a xs b)
      (k : VisitBook.Trace c b ys d) : VisitBook.Trace c a (xs ++ ys) d := by
    induction h with
    | nil => exact k
    | cons hit _ ih => exact .cons hit (ih k)
  induction run with
  | nil => exact .nil
  | @cons s v w n cap es z bs u send wire _ ih =>
    exact .cons (e := .send v) (t := w) send (join (ResponsesPort.project _ wire).2.2 ih)

@[coder_level 1] theorem readings (bs : List Block) :
    (bs.flatMap localWord).filterMap VisitBook.issue = bs.map Block.visit ∧
    (bs.flatMap localWord).filterMap VisitBook.payment = (bs.flatMap Block.wire).filterMap paid := by
  induction bs with
  | nil => exact ⟨rfl,rfl⟩
  | cons b bs ih =>
    have law : (b.wire.filterMap localEvent).filterMap VisitBook.issue = [] ∧
        (b.wire.filterMap localEvent).filterMap VisitBook.payment = b.wire.filterMap paid := by
      induction b.wire with
      | nil => exact ⟨rfl,rfl⟩
      | cons e es h =>
        cases e with
        | consume k r => cases r <;> simp [List.filterMap_cons,localEvent,VisitBook.issue,
            VisitBook.payment,paid,h.1,h.2]
        | _ => exact h
    simp only [List.flatMap_cons,List.filterMap_append,ih.1,ih.2,localWord,List.filterMap_cons,
      VisitBook.issue,VisitBook.payment,law.1,law.2,List.map_cons]
    exact ⟨rfl,trivial⟩

@[coder_level 3] theorem history (reach : Reachable (Session.machine c) s) (run : Run c s bs t) :
    let ps := (bs.flatMap Block.wire).filterMap paid
    VisitBook.due c s ++ bs.map Block.visit = ps.map Prod.fst ++ VisitBook.due c t ∧
    (ps.map Prod.fst ++ VisitBook.due c t).Nodup ∧
    t.bill = (ps.map fun p => p.2.call).foldl Accounting.record s.bill ∧
    t.goal.used = s.goal.used + (ps.map fun p => p.2.amount.getD 0).sum ∧
    Session.Balanced t ∧
    (Session.spent t ≠ none ↔ s.bill.priced = true ∧ ∀ p ∈ ps, p.2.charge ≠ none) := by
  have path := project run
  obtain ⟨order,_,bill,units⟩ := VisitBook.history reach path
  obtain ⟨once,meter⟩ := VisitBook.unique reach path
  have known := VisitBook.complete reach path
  simp only [(readings bs).1,(readings bs).2] at order bill units once known
  exact ⟨order,once,bill,units,meter,known⟩

@[coder_level 3] theorem no_reopen (due : s.pending = true) (run : Run c s bs t) :
    bs = [] ∧ t = s := by
  cases run with
  | nil => exact ⟨rfl,rfl⟩
  | cons send _ _ =>
    obtain ⟨_,_,grant,_⟩ := Session.sent c send
    simp [Session.ticket,due] at grant

end Coder.System.ResponsesBook

/-! Join a receipt to both the absolute logical serial and its physical
position in the observed segment. Busy replies are retained in the wire
count, while only a successful consume can advance the next turn. -/
namespace Coder.System.ResponsesBook
open ResponsesPort

@[coder_level 1] theorem silent {es : List Event} (h : es.filter PortHistory.effect = []) :
    es.filterMap wire = [] := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases e <;> simp only [List.filter_cons,PortHistory.effect,↓reduceIte,
      Bool.false_eq_true,List.cons_ne_nil] at h <;> try contradiction
    exact ih h

@[coder_level 3] theorem last_launch (q : Request) (opened : Opened q) {k r es fs t}
    (run : Trace q (start q) (es ++ .consume k (.ok r) :: fs) t) :
    k.visit = q.visit ∧ k.attempt = (es.filterMap wire).length ∧
    ∃ earlier, es.filterMap wire = earlier ++ [k] := by
  obtain ⟨u,_,_,_,auth,_,_,num,_,_,_,_,past,a,b,c,d,eq,_,hb,hc,hd⟩ :=
    accepted q opened run
  refine ⟨auth.1.1.trans (Session.sent q.cfg opened.2).1.symm,num,?_⟩
  refine ⟨past.filterMap wire ++ a.filterMap wire,?_⟩
  rw [eq]
  simp only [List.filterMap_append,List.filterMap_cons,wire,silent hb,silent hc,silent hd,
    List.nil_append,List.append_assoc]

variable {c : Session.Config} {s t : Session.State} {pre post : List Block}

@[coder_level 3] theorem at_post {v es fs k r} (reach : Reachable (Session.machine c) s)
    (run : Run c s (pre ++ ⟨v,es ++ .consume k (.ok r) :: fs⟩ :: post) t) :
    k.visit = v ∧ v = Session.key c (s.bill.calls + pre.length + 1) ∧
    k.attempt = (es.filterMap wire).length ∧
    let launches := ((pre.flatMap Block.wire) ++ es).filterMap wire
    launches.length = ((pre.flatMap Block.wire).filterMap wire).length + k.attempt ∧
    ∃ earlier, launches = earlier ++ [k] := by
  have localCut : k.visit = v ∧ v = Session.key c (s.bill.calls + pre.length + 1) ∧
      k.attempt = (es.filterMap wire).length ∧ ∃ earlier, es.filterMap wire = earlier ++ [k] := by
    induction pre generalizing s with
    | nil =>
      cases run with
      | @cons _ _ w n cap _ z _ _ send path _ =>
        have h := last_launch ⟨c,s,v,w,n,cap⟩ ⟨reach,send⟩ path
        exact ⟨h.1,(Session.sent c send).1,h.2⟩
    | cons b bs ih =>
      cases run with
      | @cons _ j w n cap events z _ _ send path suffix =>
        let q : Request := ⟨c,s,j,w,n,cap⟩
        have op : Opened q := ⟨reach,send⟩
        have valid := (safe q).initial _ ⟨op,rfl⟩
        have next := ((safe q).reachable (path.reachable (.start ⟨op,rfl⟩))).reach
        obtain ⟨id,turn,rest⟩ := ih next suffix
        refine ⟨id,?_,rest⟩
        rcases posting q valid path with ⟨_,same⟩ | ⟨a,_,_,_,_,bill,_⟩
        · have bad := (no_reopen (same.symm ▸ (admission q op).2.1) suffix).1
          simp at bad
        · rw [turn,bill]
          change Session.key c (s.bill.calls + 1 + bs.length + 1) = _
          simp [Nat.add_assoc,Nat.add_comm 1]
  obtain ⟨id,turn,num,earlier,eq⟩ := localCut
  refine ⟨id,turn,num,?_,(pre.flatMap Block.wire).filterMap wire ++ earlier,?_⟩
  · simp [num]
  · simp [eq]

end Coder.System.ResponsesBook
