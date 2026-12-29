import Coder.System.Delivery

/-! Failure location and callback boundaries for small changes to Full.
A session handle, active turn, and view generation are separate checks.
The adapter always returns a final answer and accepts an offered delivery.
No claim of CLI graph admission, disk state, or physical model dispatch. -/
namespace Coder.System.FailureSites
open Delivery Session

@[coder_level 0] structure Mark where
  site : String
  outcome : String
  action : Nat := 0
  deriving DecidableEq, Repr

@[coder_level 0] def fail (site : String) : Mark := ⟨site,"failed",0⟩

/-- A failed visit is still in the report; its adapter action and the
entire remaining route are suppressed. -/
@[coder_level 1] def execute : List Mark → List Mark
  | [] => []
  | x :: xs => if x.outcome = "failed" then [fail x.site] else x :: execute xs

@[coder_level 1] theorem stop (pre post : List Mark) (m : Mark)
    (ok : ∀ e ∈ pre, e.outcome ≠ "failed") (bad : m.outcome = "failed") :
    execute (pre ++ m :: post) = pre ++ [fail m.site] := by
  induction pre with
  | nil => simp [execute,bad]
  | cons e pre ih =>
    rw [List.cons_append,execute,ite_eq_right (ok e (by simp)),ih (fun x h => ok x (by simp [h]))]
    rfl

@[coder_level 1] structure View where
  turn : Nat
  serial : Nat
  deriving DecidableEq

@[coder_level 1] def prepare (v : View) : View := {v with serial := v.serial+1}

@[coder_level 1] def fit (current supplied : View) : Mark :=
  if current = supplied then ⟨"fit","ready",9⟩ else fail "fit"

@[coder_level 2] theorem superseded (v : View) (pre tail : List Mark)
    (ok : ∀ e ∈ pre, e.outcome ≠ "failed") :
    (prepare v).turn = v.turn ∧
    execute (pre ++ fit (prepare v) v :: tail) = pre ++ [fail "fit"] ∧
    fit (prepare v) (prepare v) = ⟨"fit","ready",9⟩ := by
  have fresh : prepare v ≠ v := fun h => Nat.succ_ne_self _ (congrArg View.serial h)
  simp only [fit,ite_eq_right fresh,↓reduceIte]
  exact ⟨rfl,stop pre tail (fail "fit") ok rfl,True.intro⟩

@[coder_level 1] def event (site : String) : Delivery.Result → Mark
  | .sealed => ⟨site,"ready",15⟩
  | .reminder => ⟨site,"delivered",16⟩
  | .began => ⟨site,"ready",2⟩
  | .sent => ⟨site,"returned",10⟩
  | .limit => ⟨site,"done",0⟩
  | .skipped => ⟨site,"done",16⟩
  | .stale => fail site
  | .revoked => ⟨site,"exhausted",0⟩

@[coder_level 2] def dispatch (c : Config) (w : Window) (p : Phase) (a : Delivery.Action)
    (site : String) := event site (applyAction c w p a).1

@[coder_level 2] theorem refusal (c : Config) (w : Window) (other : Nat) (foreign : other ≠ c.owner) :
    dispatch c w .ready (.deliver other) "queue" = fail "queue" ∧
    dispatch c w .ready (.finish w.session.bill.calls w.view) "final" = fail "final" ∧
    dispatch c w .delivered .ask "ask" = fail "ask" := by
  simp [dispatch,applyAction,foreign,event]

@[coder_level 2] theorem callback (c : Config) (w : Window) (settled : Settled c w)
    (p : Phase) (reachable : Reachable (host c w) p)
    (sent : (dispatch c w p .ask "ask").action = 10) :
    p = .begun ∧ authorized c w := by
  cases p <;> simp [dispatch,applyAction,event,fail] at sent
  have hit : (host c w).step .begun (.ask,.sent) .stopped := ⟨by decide,rfl⟩
  exact ⟨rfl,((refines c w settled).dispatch (protocol_safe c w settled) reachable hit).2⟩

@[coder_level 0] inductive Probe where
  | normal | bypass | duplicate | foreign | original | stale | fresh
  deriving DecidableEq

@[coder_level 1] def front (test : Probe) (turn serial : Nat) :=
  let v := prepare ⟨turn,serial⟩
  let twice := test == .stale || test == .fresh
  let current := if twice then prepare v else v
  let rows : List Mark := [⟨"edit","ready",3⟩,⟨"budget","allowed",4⟩,⟨"drain","ready",5⟩,
    ⟨"gate","skip",6⟩,⟨"progress","ready",7⟩,⟨"context","ready",8⟩] ++
    (if twice then [⟨"again","ready",8⟩] else []) ++ [fit current (if test = .stale then v else current)]
  (rows,current)

@[coder_level 0] def answerBody : List Mark := [⟨"prior","drained",11⟩,⟨"decode","valid",12⟩,
  ⟨"accept","ready",13⟩,⟨"classify","final",0⟩,⟨"finish","final",14⟩]

@[coder_level 2] def endTurn (test : Probe) (w : Window) :=
  let c := config 2
  let finish := Delivery.Action.finish w.session.bill.calls w.view
  let step := applyAction c w .pending finish
  let second := match test with
    | .duplicate => [dispatch c w step.2 finish "final"]
    | .foreign | .original => [Mark.mk "other" "ready" 1]
    | _ => []
  let who := if test = .foreign then c.owner+1 else c.owner
  let deliver := applyAction c w step.2 (.deliver who)
  (answerBody ++ [event "final" step.1] ++ second ++ [event "queue" deliver.1],deliver.2)

@[coder_level 2] def plan (test : Probe) :=
  let (xs,v) := front test 1 0
  let w := {answer 2 false with view := v.serial}
  let (ys,p) := endTurn test w
  let c := config 2
  let first : List Mark := [Mark.mk "open" "ready" 1,Mark.mk "turn" "ready" 2] ++ xs ++ [Mark.mk "ask" "returned" 10] ++ ys
  let begin := applyAction c w p .beginTurn
  let (zs,u) := front test 2 v.serial
  let (beforeAsk,phase) := if test = Probe.bypass then ([],p) else (event "turn" begin.1 :: zs,begin.2)
  let next := advance c true {state := w.session} (measured .progress)
  first ++ beforeAsk ++ [dispatch c w phase .ask "ask"] ++ (endTurn test ⟨next.state,u.serial⟩).1

@[coder_level 0] def sites := ["open","turn","edit","budget","drain","gate","progress","context","fit",
  "ask","prior","decode","accept","classify","finish","final","queue","other","again"]
@[coder_level 0] def outcomes := ["ready","allowed","skip","returned","drained","valid","final","delivered","done","failed"]

@[coder_level 2] def row (i : Nat) (test : Probe) :=
  let xs := execute (plan test)
  let actions := (xs.map Mark.action).filter (· != 0)
  let atFailure := xs.findIdx (·.outcome == "failed")
  let bad := xs[atFailure]?
  let calls := (xs.filter fun x => x.site == "ask" && x.outcome == "returned").length
  [i,if bad.isSome then 103 else 0,bad.isNone.toNat,calls,xs.length,
    if bad.isSome then atFailure+1 else 0,(bad.map fun m => sites.idxOf m.site + 1).getD 0,
    actions.length,actions.count 10,actions.count 16,actions.count 15,xs.length-(atFailure+1)] ++
  (xs.mapIdx fun j m => [j+1,sites.idxOf m.site+1,outcomes.idxOf m.outcome+1,m.action]).flatten

@[coder_level 2] theorem witnesses :
    (row 0 .normal).take 12 = [0,0,1,2,33,0,0,30,2,1,2,0] ∧
    (row 5 .bypass).take 12 = [5,103,0,1,18,18,10,16,1,1,1,0] ∧
    (row 6 .duplicate).take 12 = [6,103,0,1,17,17,16,15,1,0,1,0] ∧
    (row 8 .foreign).take 12 = [8,103,0,1,18,18,17,16,1,0,1,0] ∧
    (row 9 .original).take 12 = [9,0,1,2,35,0,0,32,2,1,2,0] ∧
    (row 10 .stale).take 12 = [10,103,0,0,10,10,9,9,0,0,0,0] ∧
    (row 11 .fresh).take 12 = [11,0,1,2,35,0,0,32,2,1,2,0] := by
  decide

end Coder.System.FailureSites

open Coder.System.FailureSites in
@[coder_level 2] def Coder.deliveryFailureSites :=
  [row 0 .normal,row 5 .bypass,row 6 .duplicate,row 8 .foreign,row 9 .original,row 10 .stale,row 11 .fresh]
