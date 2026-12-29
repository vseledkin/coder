import Coder.System.ResponsesBook

/-! Measured ordinary Responses. A retry has the same visit but a different
physical ordinal. Exhaustion ends this observation before local teardown. -/
namespace Coder.System.ResponsesReplay
open ResponsesPort ResponsesBook

@[coder_level 0] def cfg := {Session.fixture 100 with limit := 4, cap := some 40000000}
@[coder_level 0] def priced (cents : Nat) := {Session.measured .progress with charge := some (cents * 10000000)}
@[coder_level 1] def first := Session.initial cfg
@[coder_level 1] def wait (s : Session.State) := Session.dispatched s
  ((Session.ticket cfg s).getD s.tickets)
@[coder_level 2] def mid := Session.posted cfg (wait first) (priced 3)
@[coder_level 2] def done := Session.posted cfg (wait mid) (priced 1)
@[coder_level 1] def request (s : Session.State) : Request :=
  ⟨cfg,s,Session.fresh cfg s,wait s,1,some 0⟩
@[coder_level 1] def word (s : Session.State) (n : Nat) (r : Reply) :=
  PortHistory.cycle (Key.mk (Session.fresh cfg s) n,r)
@[coder_level 1] def opening (exhausted : Bool) : Block :=
  ⟨Session.fresh cfg first,word first 1 (.busy 0) ++
    word first 2 (if exhausted then .busy 0 else .ok (priced 3))⟩
@[coder_level 1] def next : Block := ⟨Session.fresh cfg mid,word mid 1 (.ok (priced 1))⟩
@[coder_level 1] def blocks (exhausted : Bool) := opening exhausted :: if exhausted then [] else [next]

@[coder_level 3] theorem opened : Opened (request first) :=
  ⟨.start ⟨rfl,by simp [Session.Admissible,request,cfg,Session.fixture,Option.mem_def]⟩,rfl⟩

@[coder_level 4] theorem success : Run cfg first (blocks false) done := by
  let a := request first
  let b := request mid
  have path : Trace a (start a) (opening false).wire (ResponsesPort.done a [0] (priced 3)) :=
    append a (busy a opened (ds := []) rfl 0)
      (ResponsesPort.success a opened (ds := [0]) rfl (r := priced 3) ⟨rfl,rfl⟩)
  have live : Reachable (system a) (ResponsesPort.done a [0] (priced 3)) :=
    path.reachable (.start ⟨opened,rfl⟩)
  have grant : Opened b := ⟨((safe a).reachable live).reach,rfl⟩
  have suffix := ResponsesPort.success b grant (ds := []) rfl (r := priced 1) ⟨rfl,rfl⟩
  exact .cons (w := wait first) (n := 1) (cap := some 0)
    (t := ResponsesPort.done a [0] (priced 3)) rfl path
    (.cons (w := wait mid) (n := 1) (cap := some 0)
      (t := ResponsesPort.done b [] (priced 1)) grant.2 suffix .nil)

@[coder_level 4] theorem exhaustion : Run cfg first (blocks true) (wait first) ∧
    room (request first) [0,0] = false ∧ (wait first).bill = first.bill ∧
    Session.ticket cfg (wait first) = none := by
  let a := request first
  have path : Trace a (start a) (opening true).wire (idle a [0,0]) :=
    append a (busy a opened (ds := []) rfl 0) (busy a opened (ds := [0]) rfl 0)
  exact ⟨.cons (w := wait first) (n := 1) (cap := some 0) (t := idle a [0,0])
    rfl path .nil,rfl,(exhausted a opened path rfl).2.1,rfl⟩

@[coder_level 4] theorem cap : done.bill.calls = 2 ∧ done.goal.used = 54 ∧
    Session.spent done = some 40000000 ∧ Session.ticket cfg done = none ∧
    Session.nativeTicket cfg done = none ∧ done.tickets.left = 2 := by
  decide +kernel

@[coder_level 1] def observations (exhausted : Bool) :=
  ((blocks exhausted).flatMap Block.wire).filterMap PortHistory.receipt

@[coder_level 1] def debit : Key × Reply → Option Session.Receipt
  | (_, .busy _) => none
  | (_, .ok r) => some r

@[coder_level 4] def row (graph exhausted : Bool) (x : Key × Reply) (i : Nat) :=
  let entries := observations exhausted
  let before := ((entries.take i).filterMap debit).foldl (Session.advance cfg graph) {state := first}
  let after := (entries.filterMap debit).foldl (Session.advance cfg graph) {state := first}
  let s := before.state
  let t := after.state
  let visits := (blocks exhausted).length
  let n := i + 1
  let turn := x.1.visit.serial
  let posting := match debit x with
    | none => [0,503,0,0,0,0]
    | some r => [1,0,n,turn,s.bill.calls+1,(r.charge.map (fun cost => 1 + cost / 1000)).getD 0]
  [graph.toNat,exhausted.toNat,n,n,turn,(turn == 1).toNat,s.bill.calls+1,s.bill.calls,s.goal.used] ++
    posting ++ [entries.length - visits,after.journal.count 10,visits,after.journal.count 30,
    after.journal.count 20,graph.toNat,t.bill.calls,t.goal.used,
    (decide (Spending.policy cfg.cap (Session.spent t) = .reached)).toNat]

@[coder_level 4] def rows (graph exhausted : Bool) :=
  (observations exhausted).zipIdx.map fun (x,i) => row graph exhausted x i

@[coder_level 4] theorem agreement (graph : Bool) :
    let run := fun e => ((observations e).filterMap debit).foldl
      (Session.advance cfg graph) {state := first}
    (run false).state = done ∧ (run true).state = first ∧
    (observations false).map (fun x => (x.1.visit.serial,x.1.attempt)) = [(1,1),(1,2),(2,1)] ∧
    (observations true).map (fun x => (x.1.visit.serial,x.1.attempt)) = [(1,1),(1,2)] := by
  cases graph <;> exact ⟨rfl,rfl,rfl,rfl⟩

end Coder.System.ResponsesReplay

@[coder_level 4] def Coder.goalRequestRetry := [false,true].flatMap fun graph =>
  [false,true].flatMap (System.ResponsesReplay.rows graph)
