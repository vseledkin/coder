import Coder.System.Physical
import Coder.System.UnknownWindow

/-! Discharge packet legality from a real sequence of model attempts.
Scope: one serialized pending turn, no prices invented from token totals. -/
namespace Coder.System.Posting
open Physical Exchanges

@[coder_level 1] def beginTurn (s : AccountedGoal.Joint) (g : Goal.State) (estimated : Bool) : State :=
  {turn := Lifecycle.key s.localState, data := ⟨g,s.meter⟩,estimated}

variable {cap : Option Nat} {s : AccountedGoal.Joint} {g : Goal.State} {i : Nat}
    {seen : Bool} {xs : List Effect} {t : State} {ps : List Packet} {last : Packet}

@[coder_level 3] theorem initial (ok : AccountedGoal.Valid i s) (goal : s.localState.goal = some g) :
    Valid cap (beginTurn s g seen) := by
  refine ⟨?_,by simp [beginTurn]⟩
  simpa [beginTurn,Lifecycle.used,goal] using ok.2

@[coder_level 3] theorem missing (ok : AccountedGoal.Valid i s) (goal : s.localState.goal = some g)
    (pending : s.localState.pending) (run : Run cap (beginTurn s g seen) xs t)
    (events : xs.filterMap packet = ps ++ [last]) {limit : Nat} (budget : g.budget = some limit)
    (miss : last.receipt.amount = none) :
    let u := ps.foldl pay ⟨g,s.meter⟩
    let r := UnknownWindow.terminal s.localState u last
    let prior := UnknownWindow.stage s.localState u
    let done := AccountedGoal.advance prior ⟨cap,.reply r⟩
    t.phase = .closed ∧ t.estimated = true ∧ t.turn = Lifecycle.key s.localState ∧
    xs.filterMap launched = xs.filterMap paid ∧ (xs.filterMap paid).Nodup ∧
    complete ps ∧ r.payload.amount = none ∧ done.meter = t.data.meter ∧
    done.localState.goal = some t.data.goal ∧ AccountedGoal.Valid i done ∧
    Lifecycle.Retired done.localState t.turn ∧
    t.data.goal = {g with used := g.used + (ps.map units).sum,status := .usageLimited} ∧
    t.data.meter.bill.complete = false ∧
    t.data.meter.bill = ((ps ++ [last]).map charge).foldl Accounting.record s.meter.bill ∧
    (∀ n, Accounting.publish t.data.meter.bill.complete n = none) ∧
    ∀ other pass, perform other t (.ask pass) = (.refuse,t) := by
  intro u r prior done
  have init : Valid cap (beginTurn s g seen) := initial ok goal
  obtain ⟨_,legal,eq,id,est,_⟩ := history init run
  obtain ⟨uniq,order,bill,_⟩ := conserved init rfl run
  rw [events] at legal eq est bill
  obtain ⟨known,missing,stop,meter,valid,retired,posted,_,_⟩ :=
    UnknownWindow.missing_turn ok goal pending legal budget miss
  have onDisk : done.localState.goal = some t.data.goal := by
    rw [eq]; exact (UnknownWindow.commit ok goal pending legal).2.2.2.2.2.2.1
  have usage : t.data.goal = {g with used := g.used + (ps.map units).sum,status := .usageLimited} :=
    Option.some.inj (onDisk.symm.trans stop)
  have closed : t.phase = .closed := by
    exact stopped run (.inl (UnknownWindow.starts legal).1) (by simp [usage])
  have incomplete : t.data.meter.bill.complete = false := by rw [eq]; exact posted.2.2.2.2.2.2.1
  refine ⟨closed,?_,id,?_,uniq,known,missing,?_,onDisk,valid,?_,usage,incomplete,bill,?_,?_⟩
  · simp [est,estimate,miss]
  · simpa [debt,closed] using order
  · rw [eq]; exact meter
  · rw [id]; exact retired
  · simp [Accounting.publish,incomplete]
  · simp [perform,admit,closed]

-- A full attempt log is retained: a refused input is not identified with
-- a different rejected input. Only the accounting lemmas project effects.
@[coder_level 2] abbrev Attempts (cap : Option Nat) := Execution (machine cap) (fun e => [e])

@[coder_level 2] theorem effects {u : State} {log : List (Event × Effect)} (run : Attempts cap t log u) :
    Run cap t (log.map Prod.snd) u := by
  induction run with
  | nil => exact .nil
  | @cons a e b tail c step _ ih => exact .cons (e := e) step ih

@[coder_level 2] theorem snoc {s₀ u : State} {e : Event} {f : Effect}
    (run : Run cap s₀ xs t) (step : perform cap t e = (f,u)) : Run cap s₀ (xs ++ [f]) u := by
  induction run with
  | nil => exact .cons (e := (e,f)) step .nil
  | @cons a b c ys d hit _ ih => exact .cons (e := b) hit (ih step)

-- A last *post*, not an intervening park or an arbitrary cut after a
-- read, must close this turn. Budget and price knowledge are independent.
@[coder_level 3] theorem settle (ok : AccountedGoal.Valid i s) (goal : s.localState.goal = some g)
    (pending : s.localState.pending) (run : Run cap (beginTurn s g seen) xs t)
    (owed : t.phase = .owed) (closed : (record t last).phase = .closed) :
    let a := UnknownWindow.terminal s.localState t.data last
    let prior := UnknownWindow.stage s.localState t.data
    let done := AccountedGoal.advance prior ⟨cap,.reply a⟩
    let ps := xs.filterMap packet ++ [last]
    perform cap t (.callback (stamp t) last) = (.post (stamp t) last,record t last) ∧
    Legal cap ⟨g,s.meter⟩ ps ∧ xs.filterMap launched = xs.filterMap paid ++ [stamp t] ∧
    AccountedGoal.Valid i done ∧ done.localState.goal = some (record t last).data.goal ∧
    done.meter = (record t last).data.meter ∧ Lifecycle.Retired done.localState t.turn ∧
    AccountedGoal.advance done ⟨cap,.reply a⟩ = done ∧
    done.meter.bill = (ps.map charge).foldl Accounting.record s.meter.bill ∧
    (∀ c b, perform c (record t last) (.ask b) = (.refuse,record t last)) := by
  intro a prior done ps
  have hit : perform cap t (.callback (stamp t) last) = (.post (stamp t) last,record t last) := by
    simp [perform,owed]
  have init : Valid cap (beginTurn s g seen) := initial ok goal
  obtain ⟨_,_,eq,id,_,order,_⟩ := history init run
  have finish : Run cap (beginTurn s g seen) (xs ++ [.post (stamp t) last]) (record t last) :=
    snoc run hit
  have legal : Legal cap ⟨g,s.meter⟩ ps := by
    simpa [ps,packet,beginTurn] using (history init finish).2.1
  obtain ⟨_,_,_,_,_,_,matchGoal,matchMeter,valid,gone,_,again⟩ :=
    UnknownWindow.commit ok goal pending legal
  have base : t.data = (xs.filterMap packet).foldl pay ⟨g,s.meter⟩ := eq
  have doneEq : done = AccountedGoal.advance
      (UnknownWindow.stage s.localState ((xs.filterMap packet).foldl pay ⟨g,s.meter⟩))
      ⟨cap,.reply (UnknownWindow.terminal s.localState ((xs.filterMap packet).foldl pay ⟨g,s.meter⟩) last)⟩ := by
    unfold done a prior; rw [base]
  refine ⟨hit,legal,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · simpa [debt,beginTurn,owed] using order
  · rw [doneEq]; exact valid
  · rw [doneEq,record,base]; simpa only [List.foldl_append,List.foldl_cons,List.foldl_nil] using matchGoal
  · rw [doneEq,record,base]; simpa only [List.foldl_append,List.foldl_cons,List.foldl_nil] using matchMeter
  · rw [doneEq,id]; exact gone
  · rw [doneEq]; unfold a; rw [base]; exact again
  · rw [doneEq,matchMeter]; exact (Exchanges.history cap _ _ init.1 legal).2.2.2.2.2.1
  · simp [perform,admit,closed]
namespace Demo
open UnknownWindow.Demo

@[coder_level 1] def start := beginTurn held here.goal false
@[coder_level 0] def one := stamp start
@[coder_level 0] def sent := {start with phase := Phase.owed}
@[coder_level 2] def mid := record sent first
@[coder_level 0] def two := stamp mid
@[coder_level 0] def wait := {mid with phase := Phase.owed}
@[coder_level 2] def endState := record wait UnknownWindow.Demo.missing

@[coder_level 1] def trace : List (Event × Effect) :=
  [(.ask false,.refuse),(.ask true,.send one),(.stop,.refuse),
   (.callback one first,.post one first),(.ask true,.send two),
   (.callback one first,.refuse),(.ask true,.refuse),(.callback two UnknownWindow.Demo.missing,.post two UnknownWindow.Demo.missing),
   (.callback two UnknownWindow.Demo.missing,.refuse),(.ask true,.refuse)]

@[coder_level 2] theorem path : Attempts none start trace endState := by
  unfold trace
  refine .cons (e := (Event.ask false,Effect.refuse)) (t := start) rfl ?_
  refine .cons (e := (Event.ask true,Effect.send one)) (t := sent) rfl ?_
  refine .cons (e := (Event.stop,Effect.refuse)) (t := sent) rfl ?_
  refine .cons (e := (Event.callback one first,Effect.post one first)) (t := mid) rfl ?_
  refine .cons (e := (Event.ask true,Effect.send two)) (t := wait) rfl ?_
  refine .cons (e := (Event.callback one first,Effect.refuse)) (t := wait) rfl ?_
  refine .cons (e := (Event.ask true,Effect.refuse)) (t := wait) rfl ?_
  refine .cons (e := (Event.callback two UnknownWindow.Demo.missing,Effect.post two UnknownWindow.Demo.missing)) (t := endState) rfl ?_
  refine .cons (e := (Event.callback two UnknownWindow.Demo.missing,Effect.refuse)) (t := endState) rfl ?_
  exact .cons (e := (Event.ask true,Effect.refuse)) rfl .nil

@[coder_level 3] theorem witness :
    Reachable (machine none) endState ∧ one ≠ two ∧
    (trace.map Prod.snd).filterMap launched = [one,two] ∧
    (trace.map Prod.snd).filterMap Physical.paid = [one,two] ∧
    endState.data.goal.status = .usageLimited ∧ endState.data.goal.used = 27 ∧
    endState.data.meter.bill.calls = 2 ∧ endState.estimated = true ∧
    endState.data.meter.bill.complete = false ∧ endState.data.meter.bill.priced = true ∧
    (∀ c b, perform c endState (.ask b) = (.refuse,endState)) := by
  obtain ⟨_,ok,goal,pend,_⟩ := UnknownWindow.Demo.witness
  have init : Valid none start := initial ok goal
  have run := effects path
  have events : (trace.map Prod.snd).filterMap packet = [first] ++ [UnknownWindow.Demo.missing] := rfl
  have post := Posting.missing ok goal pend run events (limit := 100) rfl rfl
  have uniq := post.2.2.2.2.1
  change [one,two].Nodup at uniq
  have diff := (List.nodup_cons.mp uniq).1
  refine ⟨path.reachable (.start ⟨init.1,rfl⟩),by simpa using diff,rfl,rfl,rfl,rfl,rfl,
          post.2.1,rfl,rfl,?_⟩
  simp [perform,admit,post.1]

-- Same first reply, but an exact one-microdollar cap. Authorization
-- to run the read tool does not prepay a second exchange.
@[coder_level 3] theorem capped :
    Reachable (machine (some 1000)) mid ∧ mid.phase = .ready ∧
    mid.data.goal.status = .active ∧ perform (some 1000) mid (.ask true) = (.refuse,mid) := by
  have init : Valid (some 1000) start := initial UnknownWindow.Demo.witness.2.1
    UnknownWindow.Demo.witness.2.2.1
  have firstSend : Reachable (machine (some 1000)) sent :=
    .next (s := start) (e := (Event.ask true,Effect.send one)) (.start ⟨init.1,rfl⟩) rfl
  refine ⟨.next (e := (Event.callback one first,Effect.post one first)) firstSend rfl,rfl,rfl,?_⟩
  have bill : mid.data.meter.bill = ⟨1,25,3,5,1000,0,true,true⟩ := by
    change Accounting.record {} first.receipt.call = _
    have c : first.receipt.call = ⟨25,3,5,true,some 1000,0⟩ := rfl
    rw [c]; simp [Accounting.record,Accounting.rounded]
  simp [perform,admit,AccountedGoal.allowed,bill,Accounting.publish,Spending.policy]
  intro _ _; decide

end Demo
end Coder.System.Posting
