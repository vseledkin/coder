import Coder.System.VisitLink

/-! The public scripted Full interpreter admits a prefix of a prospective
route. Fuel counts starts, not exits. Unwinding an open auto call does not
undo already returned summary operations or allocate a failed child. -/
namespace Coder.System.Activation
open VisitBridge

@[coder_level 1] structure Block where
  parent : Entry
  children : List Entry := []

@[coder_level 1] def leaves (xs : List Entry) : List Block := xs.map fun e => {parent := e}

@[coder_level 1] def Block.items (b : Block) := b.parent :: b.children

@[coder_level 1] def Block.admit (b : Block) (n : Nat) : List Entry :=
  if n = 0 then [] else
    let p := if b.children.length < n then b.parent else {b.parent with outcome := "failed"}
    p :: b.children.take (n-1)

@[coder_level 1] def admit : List Block → Nat → List Entry
  | [], _ => []
  | b :: bs, n => b.admit n ++ admit bs (n-b.items.length)

@[coder_level 0] def address (e : Entry) := (e.id,e.frame,e.site)

@[coder_level 1] theorem projection (bs : List Block) (n : Nat) :
    (admit bs n).map address = ((bs.flatMap Block.items).take n).map address := by
  induction bs generalizing n with
  | nil => simp [admit]
  | cons b bs ih =>
    rw [admit,List.map_append,ih,List.flatMap_cons,List.take_append,List.map_append]
    congr 1
    cases n with
    | zero => simp [Block.admit]
    | succ n => simp [Block.admit,Block.items]; split <;> rfl

@[coder_level 1] theorem exact_length (bs : List Block) (n : Nat) :
    (admit bs n).length = min n (bs.flatMap Block.items).length := by
  simpa using congrArg List.length (projection bs n)

@[coder_level 1] theorem full (bs : List Block) (n : Nat) (h : (bs.flatMap Block.items).length ≤ n) :
    admit bs n = bs.flatMap Block.items := by
  induction bs generalizing n with
  | nil => rfl
  | cons b bs ih =>
    rw [List.flatMap_cons,List.length_append] at h
    have k : b.items.length = b.children.length + 1 := rfl
    rw [admit,ih _ (by omega),List.flatMap_cons]
    simp [Block.admit,Block.items,show n ≠ 0 by omega,show b.children.length < n by omega,
      List.take_of_length_le (show b.children.length ≤ n-1 by omega)]

@[coder_level 1] theorem boundary (pre post : List Block) (b : Block) (n : Nat) :
    admit (pre ++ b :: post) ((pre.flatMap Block.items).length + n) =
      pre.flatMap Block.items ++ admit (b :: post) n := by
  induction pre with
  | nil => simp
  | cons a pre ih =>
    have k : a.items.length = a.children.length + 1 := rfl
    rw [List.cons_append,List.flatMap_cons,List.length_append,admit,
      show a.items.length + (pre.flatMap Block.items).length + n - a.items.length =
        (pre.flatMap Block.items).length + n by omega,ih,List.append_assoc]
    have spent := full [a] (a.items.length + (pre.flatMap Block.items).length + n)
      (by simp; omega)
    simp only [admit,List.append_nil,List.flatMap_cons,List.flatMap_nil] at spent
    rw [spent]

@[coder_level 1] theorem zero (bs : List Block) : admit bs 0 = [] := by
  simpa using exact_length bs 0

/-- At a cut inside a call, every earlier root keeps its outcome. No
observation of a later root, or of the first refused child, is admitted. -/
@[coder_level 2] theorem unwind (pre post : List Block) (p : Entry) (done : List Entry)
    (missing : Entry) (rest : List Entry) :
    let b : Block := ⟨p,done ++ missing :: rest⟩
    admit (pre ++ b :: post) ((pre.flatMap Block.items).length + (done.length+1)) =
      pre.flatMap Block.items ++ {p with outcome := "failed"} :: done := by
  intro b
  rw [boundary,admit,show done.length+1-b.items.length = 0 by simp [b,Block.items],zero]
  simp [Block.admit,b]

@[coder_level 1] def close (c : Session.Config) (e : Entry) : VisitTrail.Event :=
  .finish ⟨(VisitLink.row c e).visit,if e.outcome == "failed" then .failed else .returned⟩

/-- A root with direct children remains open until the next root or EOF. -/
@[coder_level 1] def callbacks (c : Session.Config) (xs : List Entry) : List VisitTrail.Event :=
  let rec go (pending : Option Entry) : List Entry → List VisitTrail.Event
    | [] => pending.toList.map (close c)
    | e :: es =>
      let start := VisitTrail.Event.running (VisitLink.row c e).visit
      if e.frame = 0 then pending.toList.map (close c) ++ start :: go (some e) es
      else start :: close c e :: go pending es
  go none xs

@[coder_level 1] def summary (id : Nat) : List Entry :=
  [("measure","required"),("plan","ready"),("check","clear"),("chunk","available"),
   ("admit","ready"),("send","returned"),("settle","reported"),("append","valid"),
   ("chunk","complete"),("validate","ready"),("commit","saved")].mapIdx fun i (s,o) =>
      ⟨id+i+1,id,s,o⟩

@[coder_level 1] def prepare (n : Nat) (compact : Bool) :=
  let kids := if compact then summary (n+5) else [⟨n+6,n+5,"measure","fits"⟩]
  leaves ((before n).take 5) ++ [⟨root (n+5) "auto" "done",kids⟩] ++
    leaves (((before (n+kids.length-1)).drop 7).take 4)

@[coder_level 1] inductive Reply where
  | cutoff | answer

@[coder_level 1] structure Route where
  blocks : List Block
  exit : Nat

@[coder_level 1] def turns (n : Nat) (compact : Bool) (rs : List Reply) : Nat → Route
  | 0 => ⟨leaves [root n "turn" "exhausted"],2⟩
  | left+1 =>
    let pre := prepare n compact
    let ask := n + (pre.flatMap Block.items).length
    match rs with
    | [] => ⟨pre ++ leaves [root ask "ask" "failed"],5⟩
    | r :: more =>
      let sent := pre ++ leaves [root ask "ask" "returned"]
      match r with
      | .answer => ⟨sent ++ leaves (after (ask+1) false ++ closeView (ask+6) false),0⟩
      | .cutoff =>
        let tail := turns (ask+7) false more left
        let body := ((after (ask+1) false).take 3) ++ [root (ask+4) "classify" "cutoff",
          root (ask+5) "finish" "more",root (ask+6) "tail" "ready"]
        ⟨sent ++ leaves body ++ tail.blocks,tail.exit⟩

@[coder_level 1] def route (limit : Nat) (compact : Bool) (rs : List Reply) :=
  let r := turns 2 compact rs limit
  {r with blocks := leaves [root 1 "open" "ready"] ++ r.blocks}

@[coder_level 1] def exit (r : Route) (n : Nat) :=
  if n < (r.blocks.flatMap Block.items).length then 4 else r.exit

@[coder_level 0] def sites := ["open","turn","edit","budget","drain","gate","auto","measure","recheck",
  "progress","context","fit","ask","prior","decode","accept","classify","finish","tail","final","queue",
  "plan","check","chunk","admit","send","settle","append","validate","commit"]
@[coder_level 0] def outcomes := ["ready","allowed","probe","done","fits","returned","drained","valid",
  "cutoff","more","final","exhausted","failed","required","clear","available","reported","complete","saved"]

@[coder_level 1] def count (xs : List Entry) (site outcome : String) :=
  (xs.filter fun e => e.site == site && e.outcome == outcome).length

@[coder_level 1] def fields (events : List VisitTrail.Event) (e : Entry) :=
  [e.id,if e.frame = 0 then 1 else 2,sites.idxOf e.site + 1,e.frame,outcomes.idxOf e.outcome + 1,
    events.idxOf (close VisitLink.cfg e) + 1]

@[coder_level 2] def row (i limit : Nat) (compact : Bool) (rs : List Reply) (n : Nat) :=
  let r := route limit compact rs
  let xs := admit r.blocks n
  let events := callbacks VisitLink.cfg xs
  let result := exit r n
  [i,limit,n,result,count xs "ask" "returned",(result == 0).toNat,count xs "send" "returned",
    count xs "settle" "reported",count xs "commit" "saved",xs.length] ++ xs.flatMap (fields events)


/-- Every report address has a start. The pending caller contributes just
one outstanding close, not an extra activation or an extra charge. -/
@[coder_level 1] theorem callbacks_exact (c : Session.Config) (xs : List Entry) :
    (callbacks c xs).filterMap VisitTrail.Event.start =
      (xs.map (VisitLink.row c)).map VisitTrail.Row.visit ∧
    (callbacks c xs).length = 2 * xs.length := by
  suffices ∀ pending : Option Entry,
      (callbacks.go c pending xs).filterMap VisitTrail.Event.start =
        (xs.map (VisitLink.row c)).map VisitTrail.Row.visit ∧
      (callbacks.go c pending xs).length = 2 * xs.length + pending.toList.length by
    simpa [callbacks] using this none
  induction xs with
  | nil => intro p; cases p <;> simp [callbacks.go,close,VisitTrail.Event.start]
  | cons e xs ih =>
    intro p
    by_cases root : e.frame = 0
    · obtain ⟨starts,len⟩ := ih (some e)
      cases p <;> simp only [Option.toList,List.map_cons,List.map_nil,
        List.nil_append,List.cons_append,List.length_cons,List.length_nil,List.filterMap_cons,↓reduceIte,
        callbacks.go,root,starts,len,close,VisitTrail.Event.start,true_and] <;> omega
    · obtain ⟨starts,len⟩ := ih p
      simp only [List.map_cons,List.length_cons,List.filterMap_cons,↓reduceIte,
        callbacks.go,root,starts,len,close,VisitTrail.Event.start,true_and] <;> omega

@[coder_level 1] def compactRun := route 1 true [.answer]
@[coder_level 1] def snapshot (n : Nat) := admit compactRun.blocks n

/-- The child's returned send is retained at the cut, even though the
parent failed. Settling and replacing are separately guarded operations. -/
@[coder_level 2] theorem accounting (n : Nat) :
    count (snapshot n) "send" "returned" = (decide (13 ≤ n)).toNat ∧
    count (snapshot n) "settle" "reported" = (decide (14 ≤ n)).toNat ∧
    count (snapshot n) "commit" "saved" = (decide (18 ≤ n)).toNat ∧
    count (snapshot n) "ask" "returned" = (decide (23 ≤ n)).toNat := by
  have suff : ∀ i : Fin 31, count (snapshot i) "send" "returned" = (decide (13 ≤ i.val)).toNat ∧
      count (snapshot i) "settle" "reported" = (decide (14 ≤ i.val)).toNat ∧
      count (snapshot i) "commit" "saved" = (decide (18 ≤ i.val)).toNat ∧
      count (snapshot i) "ask" "returned" = (decide (23 ≤ i.val)).toNat := by decide
  by_cases small : n < 31
  · exact suff ⟨n,small⟩
  have len : (compactRun.blocks.flatMap Block.items).length = 30 := rfl
  have h : snapshot n = snapshot 30 := by
    unfold snapshot
    rw [full _ _ (by omega),full _ _ (by omega)]
  rw [h]
  simpa [show 13 ≤ n by omega,show 14 ≤ n by omega,show 18 ≤ n by omega,show 23 ≤ n by omega]
    using suff ⟨30,by decide⟩

@[coder_level 2] def paired (r : Route) (n : Nat) :=
  let xs := admit r.blocks n
  VisitLink.accepts VisitLink.cfg xs (callbacks VisitLink.cfg xs)

@[coder_level 2] theorem witnesses :
    paired compactRun 7 = true ∧ paired compactRun 13 = true ∧ paired compactRun 18 = true ∧
    paired (route 2 false [.cutoff]) 31 = true ∧
    exit (route 2 false [.cutoff]) 30 = 4 ∧ exit (route 2 false [.cutoff]) 31 = 5 ∧
    exit (route 1 false [.cutoff,.answer]) 19 = 4 ∧ exit (route 1 false [.cutoff,.answer]) 20 = 2 ∧
    exit (route 2 false [.cutoff,.answer]) 38 = 0 ∧
    VisitLink.accepts VisitLink.cfg (snapshot 13) (callbacks VisitLink.cfg (snapshot 14)) = false := by
  decide

end Coder.System.Activation

open Coder.System.Activation in
@[coder_level 2] def Coder.fullActivationLimit :=
  [0,6,7,8,12,13,17,18,19,20,25,26,30,31,35,36,37,38,39].map (row 0 2 false [.cutoff,.answer]) ++
  [19,20,38].map (row 1 1 false [.cutoff,.answer]) ++
  [30,31].map (row 2 2 false [.cutoff]) ++
  [8,12,13,14,17,18,30].map (row 3 1 true [.answer])
