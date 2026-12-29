import Coder.System.Exchanges
import Coder.System.BlockAudit

/-! Blocking after multiple physical calls: prove both reply causality
and complete ledger projection at the same cut. -/
namespace Coder.System.ExchangeAudit
open Lifecycle Exchanges

@[coder_level 3] theorem blocked (cap : Option Nat) (s : AccountedGoal.Joint) (i : Nat)
    (trace : List (Event (Nat × Goal.Update)))
    (prior : run decode {owner := i} trace = s.localState)
    (balanced : Lifetime.Balanced s.meter (used s.localState)) (pending : s.localState.pending = true)
    (g : Goal.State) (goal : s.localState.goal = some g) (xs : List Packet) (last : Packet)
    (known : complete (xs ++ [last])) (legal : Legal cap ⟨g,s.meter⟩ (xs ++ [last]))
    (stop : ((xs ++ [last]).foldl pay ⟨g,s.meter⟩).goal.status = .blocked) :
    let r := logical s.localState g xs last
    let w := (xs ++ [last]).foldl pay ⟨g,s.meter⟩
    w.meter.bill = ((xs ++ [last]).map charge).foldl Accounting.record s.meter.bill ∧
    update g last = .blocked ∧
    ∃ before cmd checks after,
      trace = before ++ .command cmd checks :: after ∧
      let src := run decode {owner := i} before
      (command src cmd checks).1 = .started ∧
      BlockAudit.Evidence i r (replies decode (command src cmd checks).2 after) := by
  intro r w
  have valid : Valid i s.localState := prior ▸ (history decode (initial i) trace).1
  obtain ⟨yes,_,committed,_,ledger,_⟩ :=
    refine_turn cap s i ⟨valid,balanced⟩ pending g goal xs last known legal
  have hit : BlockAudit.Blocks decode (run decode {owner := i} trace) r := by
    rw [prior]; exact ⟨yes,w.goal,committed,stop⟩
  obtain ⟨_,requested,before,cmd,checks,after,eq,_,launched,_,_,_,_,audit⟩ :=
    BlockAudit.causal decode i trace r hit
  exact ⟨ledger,requested,before,cmd,checks,after,eq,launched,audit⟩

end Coder.System.ExchangeAudit
