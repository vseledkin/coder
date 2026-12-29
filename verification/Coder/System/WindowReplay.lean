import Coder.System.Posting

/-! The first read and the following response belong to one logical turn.
The optional third provider exchange must obtain a new dispatch. Charges
are reported cents; no tariff or invented price for missing data. -/
namespace Coder.System.WindowReplay
open Physical Exchanges

@[coder_level 1] def reading (out cents : Nat) : Session.Receipt :=
  {counts := some ⟨100,80,5,0⟩,output := some out,charge := some (cents * 10000000),update := .progress}

@[coder_level 1] def first : Packet := ⟨reading 7 1,[.read]⟩
@[coder_level 1] def answer (miss progress : Bool) : Packet :=
  let r := if miss then Session.Receipt.mk none none none .progress none false else reading 11 2
  ⟨r,if progress then [] else [.update .complete]⟩
@[coder_level 1] def final : Packet := ⟨reading 13 4,[.update .complete]⟩

@[coder_level 3] def dispatch (s : AccountedGoal.Joint) (est : Bool) : Option (AccountedGoal.Joint × State) := do
  let a : AccountedGoal.Proposal := ⟨none,.dispatch true⟩
  guard (AccountedGoal.result s a == .sent)
  let held := AccountedGoal.advance s a
  let g ← held.localState.goal
  return (held,Posting.beginTurn held g est)

@[coder_level 3] def exchange (s : State) (p : Packet) : Option State := do
  let (.send k,u) := perform none s (.ask true) | none
  let (.post _ _,t) := perform none u (.callback k p) | none
  return t

@[coder_level 3] def close (s : AccountedGoal.Joint) (prior : State) (last : Packet) :=
  let reply := UnknownWindow.terminal s.localState prior.data last
  AccountedGoal.advance (UnknownWindow.stage s.localState prior.data) ⟨none,.reply reply⟩

@[coder_level 0] def status : Goal.Status → Nat
  | .active => 1 | .complete => 2 | .usageLimited => 3 | _ => 4

-- Written tokens are a separate receipt projection, not a field of Ledger.
@[coder_level 2] def snapshot (s : State) (ps : List Packet) : List Nat :=
  let b := s.data.meter.bill
  let written := (ps.map fun p => (p.receipt.sample.map (·.written)).getD 0).sum
  [status s.data.goal.status,s.estimated.toNat,s.data.goal.used,b.calls,b.complete.toNat,
   b.priced.toNat,b.cost / 10000000,b.input,b.cached,written,b.output]

@[coder_level 4] def trace (graph : Bool) (budget : Option Nat) (miss progress : Bool) : Option (List Nat) := do
  let start := AccountedGoal.advance (AccountedGoal.start 17)
    ⟨none,.command (.replace ⟨9,8⟩ budget .plain) {}⟩
  let (held,s) ← dispatch start false
  let u ← exchange s first
  let p := answer miss progress
  let mid ← exchange u p
  let done := close held u p
  let ps := [first,p]
  let next := dispatch done mid.estimated
  let (t,all) ← match next with
    | none => some (mid,ps)
    | some (_,opened) => (exchange opened final).map fun endState => (endState,ps ++ [final])
  let preview := if p.tools.isEmpty then 0 else status mid.data.goal.status
  let r := p.receipt
  return [graph.toNat,budget.getD 0,miss.toNat,progress.toNat,all.length,next.isSome.toNat,
          graph.toNat,preview,r.cacheMeasured.toNat,r.amount.isSome.toNat,r.charge.isSome.toNat,
          r.charge.getD 0 / 10000000] ++ snapshot mid ps ++ snapshot t all

end Coder.System.WindowReplay

@[coder_level 4] def Coder.goalWindowUnknown := [false,true].flatMap fun graph =>
  [some 100,none].flatMap fun budget => [false,true].flatMap fun miss =>
  [false,true].map fun progress => (System.WindowReplay.trace graph budget miss progress).getD []
