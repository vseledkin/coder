import Coder.System.Turns

/-! Project a Full report in admission order, not in observer return order.
The restricted route has one successful automatic measurement per turn,
no repairs, no summary, and an ordinary text reply. `n` is the next report
id; neither `v` (logical view) nor the billing or ticket serial is that id. -/
namespace Coder.System.VisitBridge
open Session

@[coder_level 0] structure Entry where
  id : Nat
  frame : Nat
  site : String
  outcome : String
  deriving DecidableEq, Repr

@[coder_level 0] def root (n : Nat) (site outcome : String) : Entry := ⟨n,0,site,outcome⟩

-- `auto` is entered first but returns after its child. The report indexes
-- the child under the parent's global serial, not under its turn number.
@[coder_level 1] def before (n : Nat) : List Entry :=
  [root n "turn" "ready", root (n+1) "edit" "ready", root (n+2) "budget" "allowed",
   root (n+3) "drain" "ready", root (n+4) "gate" "probe", root (n+5) "auto" "done",
   ⟨n+6,n+5,"measure","fits"⟩, root (n+7) "recheck" "allowed", root (n+8) "progress" "ready",
   root (n+9) "context" "ready", root (n+10) "fit" "ready", root (n+11) "ask" "returned"]

@[coder_level 1] def after (n : Nat) (tool : Bool) : List Entry :=
  [root n "prior" "drained", root (n+1) "decode" "valid", root (n+2) "accept" "ready"] ++
  (if tool then [root (n+3) "classify" "tools", root (n+4) "reserve" "durable",
                 root (n+5) "tools" "completed", root (n+6) "finish" "final"]
   else [root (n+3) "classify" "final", root (n+4) "finish" "final"])

@[coder_level 1] def closeView (n : Nat) (more : Bool) : List Entry :=
  [root n "final" "ready",root (n+1) "queue" (if more then "delivered" else "done")]

@[coder_level 1] def window (n : Nat) := closeView n true ++ before (n+2) ++ after (n+14) false

@[coder_level 0] def asks (xs : List Entry) : List Nat :=
  xs.filterMap fun e => if e.frame = 0 ∧ e.site = "ask" then some e.id else none

@[coder_level 0] theorem append (xs ys : List Entry) : asks (xs ++ ys) = asks xs ++ asks ys := by
  simp [asks]

@[coder_level 1] theorem one (n : Nat) : asks (window n) = [n+13] := by rfl

variable (c : Config)

@[coder_level 2] def delivered (s : State) (v : Nat) (r : Receipt) : Turns.Round :=
  ⟨v, Delivery.success c ⟨s,v⟩, r⟩

-- End at a clean stop, not at an error. Neither a missing response nor a
-- failed cost check is a successful queue.done. The gate is recomputed on
-- each posted ledger, rather than supplied as a list of permission bits.
@[coder_invariant, coder_level 3] inductive Path : State → Nat → Nat → List Turns.Round → List Entry → Prop
  | done {s : State} {v n} :
      s.goal.status ≠ .active ∨ c.limit ≤ s.bill.calls ∨ s.queued = true →
      Path s v n [] (closeView n false)
  | more {s : State} {v n r rs xs} :
      Sigil.route SigilGoal.edges (SigilGoal.signal s.goal (gate c s)) = some .turn →
      r.update = .progress →
      Path (Turns.next c s (delivered c s v r)) (v+1) (n+19) rs xs →
      Path s v n (delivered c s v r :: rs) (window n ++ xs)

variable {c} {s : State} {v n : Nat} {rs : List Turns.Round} {xs : List Entry}

@[coder_level 3] theorem project (path : Path c s v n rs xs) : Turns.Chain c s v rs ∧
    ticket c (rs.foldl (Turns.next c) s) = none := by
  induction path with
  | done stop => exact ⟨.nil, blocked c _ (by grind)⟩
  | more route _ _ ih =>
    have owner := ((SigilGoal.routes ..).mp route).1
    have ok := (SigilGoal.native_agreement _ _ owner).mp route
    exact ⟨.cons rfl (Turns.enabled c _ _ _ ok) ih.1,ih.2⟩

@[coder_level 2] theorem ids (path : Path c s v n rs xs) :
    asks xs = List.range' (n+13) rs.length 19 := by
  induction path with
  | done => rfl
  | @more s v n r rs xs _ _ _ ih =>
    rw [append, one, ih, List.length_cons, List.range'_succ]
    rfl

@[coder_level 3] theorem cut {us ws : List Turns.Round} (path : Path c s v n (us ++ ws) xs) :
    ∃ front back, xs = front ++ back ∧ front.length = 19 * us.length ∧
      asks front = List.range' (n+13) us.length 19 ∧
      Path c (us.foldl (Turns.next c) s) (v+us.length) (n+19*us.length) ws back := by
  induction us generalizing s v n xs with
  | nil => exact ⟨[],xs,rfl,rfl,rfl,by simpa⟩
  | cons a us ih =>
    rw [List.cons_append] at path
    cases path with
    | @more s v n r rs ys route text tail =>
      obtain ⟨front,back,eq,len,q,rem⟩ := ih tail
      refine ⟨window n ++ front,back,?_,?_,?_,?_⟩
      · rw [List.append_assoc,eq]
      · have size : (window n).length = 19 := rfl
        rw [List.length_append,size,List.length_cons]; omega
      · rw [append,one,q,List.length_cons,List.range'_succ]; rfl
      · rw [List.foldl_cons,List.length_cons, show v + (us.length + 1) = v + 1 + us.length by omega,
          show n + 19 * (us.length + 1) = n + 19 + 19 * us.length by omega]
        exact rem

-- The two projections are indexed by the same occurrence, not by equal ids.
-- Keep the whole surrounding segment: queue.done, a duplicate final, an
-- omitted begin or a second request at the same site cannot fit this cut.
@[coder_level 3] theorem binding {us ws : List Turns.Round} {a : Turns.Round}
    (ready : Delivery.Settled c ⟨s,v⟩) (path : Path c s v n (us ++ a :: ws) xs) :
    let t := us.foldl (Turns.next c) s
    let id := n + 19 * us.length
    let logical := key c (s.bill.calls + us.length + 1)
    (∃ front back, front.length = 19 * us.length ∧ xs = front ++ window id ++ back) ∧
    (asks xs)[us.length]? = some (id+13) ∧
    a.events = [(.finish (s.bill.calls + us.length) (v + us.length),.sealed),
      (.deliver c.owner,.reminder),(.beginTurn,.began),(.ask,.sent)] ∧
    Permit c t (.send logical) ∧ logical ∉ t.tickets.used ∧
    ∃ p, step c t (.send logical) = some p ∧
      step c p (.post logical a.receipt) = some (Turns.next c t a) ∧
      (Turns.next c t a).tickets.used = logical :: t.tickets.used := by
  intro t id logical
  have chain := (project path).1
  obtain ⟨first,rest⟩ := Turns.split c s v us (a :: ws) chain
  obtain ⟨settled,_,calls,_⟩ := Turns.history c s v us ready first
  have current : logical = fresh c t := by unfold logical; rw [← calls]; rfl
  refine ⟨?_,?_,Turns.fresh_finish c s v us a ws ready chain,?_⟩
  · obtain ⟨front,back,eq,len,_,tail⟩ := cut path
    cases tail with
    | more _ _ _ => exact ⟨front,_,len,by rw [List.append_assoc]; exact eq⟩
  · rw [ids path,List.getElem?_range' (by simp)]
    congr 1; unfold id; omega
  · cases rest with
    | cons view host _ =>
      obtain ⟨_,permit,l,grant,_,send,post,_⟩ := Turns.admitted c t a settled host
      have eq : Turns.next c t a = posted c (dispatched t l) a.receipt := by
        simp [Turns.next,advance,grant,post]
      rw [current,eq]
      exact ⟨permit,permit.2.1,_,send,post,(ticket_spec c t l grant).2.2.2⟩

@[coder_level 3] theorem ledger (ready : Delivery.Settled c ⟨s,v⟩) (path : Path c s v n rs xs) :
    let t := rs.foldl (Turns.next c) s
    (asks xs).Pairwise (· < ·) ∧ t.bill.calls = s.bill.calls + (asks xs).length ∧
    t.tickets.left + (asks xs).length = s.tickets.left ∧ Balanced t ∧
    t.bill = (rs.map fun r => r.receipt.call).foldl Accounting.record s.bill ∧
    t.goal.used = s.goal.used + (rs.map fun r => r.receipt.amount.getD 0).sum ∧
    ticket c t = none ∧ nativeTicket c t = none := by
  intro t
  obtain ⟨chain,stop⟩ := project path
  obtain ⟨last,tokens,calls,room,bill,units,_⟩ := Turns.history c s v rs ready chain
  rw [ids path,List.length_range',← native_agrees c last.1]
  exact ⟨List.pairwise_lt_range' 19,calls,room,tokens,bill,units,stop,stop⟩

-- OpenSession and the first BeginTurn precede every finalization. A user
-- submission, rather than a fabricated queue.delivered, starts this turn.
@[coder_level 1] def submission := root 1 "open" "ready" :: (before 2 ++ after 14 false)

@[coder_level 2] def first (c : Config) (r : Receipt) :=
  (advance c true {state := initial c} r).state

@[coder_level 3] theorem submit {r : Receipt} (admit : Admissible c)
    (grant : (ticket c (initial c)).isSome = true) :
    Permit c (initial c) (.send (key c 1)) ∧
    (∃ p, step c (initial c) (.send (key c 1)) = some p ∧
      step c p (.post (key c 1) r) = some (first c r)) ∧
    Delivery.Settled c ⟨first c r,0⟩ ∧ (first c r).bill.calls = 1 := by
  obtain ⟨l,hit⟩ := Option.isSome_iff_exists.mp grant
  have init : Reachable (machine c) (initial c) := .start ⟨rfl,admit⟩
  have send : step c (initial c) (.send (fresh c (initial c))) = some (dispatched (initial c) l) := by
    simp [step,hit]
  have post : step c (dispatched (initial c) l) (.post (fresh c (initial c)) r) =
      some (posted c (dispatched (initial c) l) r) := by simp [step,dispatched,fresh]
  have eq : first c r = posted c (dispatched (initial c) l) r := by simp [first,advance,hit,post]
  rw [eq]
  exact ⟨(ticket_spec c _ _ hit).1, ⟨_,send,post⟩,
    Delivery.from_post c (.next init (show (machine c).step _ (.send _) _ from send)) post 0,rfl⟩

@[coder_level 4] theorem foreground {r : Receipt} (admit : Admissible c)
    (grant : (ticket c (initial c)).isSome = true)
    (path : Path c (first c r) 0 19 rs xs) :
    let t := rs.foldl (Turns.next c) (first c r)
    let log := submission ++ xs
    asks log = List.range' 13 (1+rs.length) 19 ∧ t.bill.calls = (asks log).length ∧
    Balanced t ∧ ticket c t = none ∧ nativeTicket c t = none ∧
    (∀ graph, (r :: rs.map Turns.Round.receipt).foldl (advance c graph) {state := initial c} =
      ⟨t,2 :: rs.map (fun _ => 2),[10,20] ++ rs.flatMap (fun _ => [30,20])⟩) := by
  intro t log
  obtain ⟨_,_,ready,calls⟩ := submit (r := r) admit grant
  obtain ⟨_,count,_,balance,_,_,stop,stop'⟩ := ledger ready path
  have head : asks submission = [13] := rfl
  refine ⟨?_,?_,balance,stop,stop',?_⟩
  · unfold log; rw [append,head,ids path,Nat.add_comm 1,List.range'_succ]; rfl
  · unfold log; rw [append,head,List.length_append,count,calls]; rfl
  · have init : Reachable (machine c) (initial c) := .start ⟨rfl,admit⟩
    have start : advance c true {state := initial c} r = ⟨first c r,[2],[10,20]⟩ := by
      obtain ⟨l,hit⟩ := Option.isSome_iff_exists.mp grant
      simp only [first,advance,hit,ite_true]
      simp [step,dispatched,fresh,initial,SigilGoal.offer]
    intro graph
    suffices same : (r :: rs.map Turns.Round.receipt).foldl (advance c true) {state := initial c} =
        ⟨t,2 :: rs.map (fun _ => 2),[10,20] ++ rs.flatMap (fun _ => [30,20])⟩ by
      cases graph
      · rw [← engines_agree c _ _ init]; exact same
      · exact same
    rw [List.foldl_cons,start]
    exact Turns.replay c ⟨first c r,[2],[10,20]⟩ 0 rs ready (project path).1 true

@[coder_level 1] theorem no_bypass (rs : List Turns.Round) (tail : List Entry) :
    ¬ Path c s v n rs (closeView n true ++ root (n+2) "ask" "returned" :: tail) := by
  intro path
  generalize eq : closeView n true ++ root (n+2) "ask" "returned" :: tail = obs at path
  cases path <;> simp [closeView,window,before,root] at eq

@[coder_level 4] theorem witnesses :
    let cfg := {fixture 54 with limit := 3}
    let r := measured .progress
    let s := first cfg r
    let a := delivered cfg s 0 r
    let obs := window 19 ++ closeView 38 false
    Delivery.Settled cfg ⟨s,0⟩ ∧ Path cfg s 0 19 [a] obs ∧
    asks (submission ++ obs) = [13,32] ∧ (Turns.next cfg s a).goal.used = 54 ∧
    (Turns.next cfg s a).goal.status = .budgetLimited ∧
    ticket cfg (Turns.next cfg s a) = none ∧
    ¬ Path cfg s 0 19 [] (closeView 19 false) := by
  intro cfg r s a obs
  have grant : (ticket cfg (initial cfg)).isSome = true := rfl
  have ready := (submit (r := r) (by simp [cfg,fixture,Admissible,Option.mem_def]) grant).2.2.1
  have path : Path cfg s 0 19 [a] obs :=
    .more rfl rfl (.done (.inl (show Goal.Status.budgetLimited ≠ .active by decide)))
  refine ⟨ready,path,rfl,rfl,rfl,(project path).2,?_⟩
  intro stop
  have bad : ticket cfg s = none := (project stop).2
  have good : (ticket cfg s).isSome = true := rfl
  simp [bad] at good

end Coder.System.VisitBridge
