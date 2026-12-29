import Coder.System.VisitReplay

/-! Single Full goal on a stable session, uncapped in the replay. Physical
retries here mean a rejected attempt without a receipt, not an uncertain
partial response. Only a logical send consumes a ticket. No price inference. -/
namespace Coder.System.Admission
open Session VisitReplay

@[coder_level 1] def grant (c : Config) (graph : Bool) (s : State) :=
  if graph then ticket c s else nativeTicket c s

@[coder_level 2] theorem common_grant {c : Config} {s : State} (graph : Bool)
    (reach : Reachable (machine c) s) : grant c graph s = ticket c s := by
  simp [grant,native_agrees c reach]

@[coder_level 1] def sent (s : Sample) (misses : Nat) : Sample :=
  {s with starts := s.starts + 1, attempts := s.attempts + misses + 1}

@[coder_level 3] def settle (c : Config) (graph : Bool) (s : Sample) (misses : Nat)
    (tool : Bool) (r : Receipt) : Sample :=
  let wire := sent s misses
  {wire with
    state := (advance c graph {state := s.state} r).state,
    accepted := wire.attempts, billed := wire.attempts, items := s.items + 1 + tool.toNat}

-- At a completed boundary, accepted and billed name physical attempts,
-- not their cardinalities. More attempts than calls is permitted.
@[coder_level 3, coder_invariant] def Synced (c : Config) (s : Sample) : Prop :=
  Reachable (machine c) s.state ∧ s.state.pending = false ∧
  s.starts = s.state.bill.calls ∧ s.starts ≤ s.attempts ∧
  s.accepted = s.attempts ∧ s.billed = s.accepted

@[coder_level 2] theorem start (c : Config) (ok : Admissible c) :
    Synced c {state := initial c} := ⟨.start ⟨rfl,ok⟩,rfl,rfl,Nat.le_refl _,rfl,rfl⟩

@[coder_level 3] theorem preserve {c : Config} {s : Sample} {graph : Bool} {l : Sigil.Ledger}
    (sync : Synced c s) (ok : grant c graph s.state = some l) (n : Nat) (tool : Bool) (r : Receipt) :
    let t := settle c graph s n tool r
    Synced c t ∧ Permit c s.state (.send (fresh c s.state)) ∧
    Spending.policy c.cap (spent s.state) = .allow ∧
    t.state.tickets.left + 1 = s.state.tickets.left ∧
    t.state.bill = Accounting.record s.state.bill r.call ∧ t.billed = s.attempts + n + 1 ∧
    (∀ k, (settle c graph s k tool r).state = t.state) := by
  obtain ⟨reach,_,calls,attempts,_⟩ := sync
  have hit := (common_grant graph reach).symm.trans ok
  obtain ⟨permit,_,fuel,_⟩ := ticket_spec c _ _ hit
  have eq : (advance c graph {state := s.state} r).state = posted c (dispatched s.state l) r := by
    simp [advance,← native_agrees c reach,hit,step,dispatched,fresh]
  have next := advance_reachable c graph {state := s.state} r reach
  have left : (settle c graph s n tool r).state.tickets.left + 1 = s.state.tickets.left := by
    simp only [settle,eq]; exact fuel
  have bill : (settle c graph s n tool r).state.bill = Accounting.record s.state.bill r.call := by
    simp only [settle,eq]; rfl
  refine ⟨⟨next,?_,?_,?_,rfl,rfl⟩,permit,permit.2.2.2.2.2.2.2.2,left,bill,rfl,fun _ => rfl⟩
  · simp only [settle,eq]; rfl
  · change s.starts + 1 = (settle c graph s n tool r).state.bill.calls
    rw [bill,calls]; rfl
  · change s.starts + 1 ≤ s.attempts + n + 1
    omega

@[coder_level 1] def reminder (s : Sample) : Sample :=
  {s with items := s.items + 1, reminders := s.reminders + 1}

@[coder_level 1] theorem saved {c : Config} {s : Sample} (h : Synced c s) :
    Synced c (reminder s) ∧ (reminder s).state = s.state := ⟨h,rfl⟩

@[coder_level 0] def decision : Spending.Decision → Nat
  | .allow => 1 | .unknown => 2 | .reached => 3

-- Rows encode relations, not public identifiers. A peer sees the durable
-- state, not the live ledger. Generation zero predates the user checkpoint.
@[coder_level 1] def event (c : Config) (s : Sample) (kind result : Nat)
    (installed : Bool := true) : List Nat :=
  let peer := kind == 4
  let g := s.state.goal
  let k := s.state.bill.calls
  let status := if !installed then 0 else match g.status with
    | .active => 1 | .budgetLimited => 2 | .complete => 3 | .paused => 4 | _ => 0
  [kind,result,(kind == 1 && c.cap.isSome).toNat,(kind == 1 && (spent s.state).isSome).toNat,
   status,(!peer && status == 1).toNat,if installed then g.budget.getD 0 else 0,g.used,
   (s.items != 0).toNat + k + s.reminders,s.items,s.starts,k,1,1,
   (installed && g.objective == c.objective && g.budget == c.budget).toNat,(!peer).toNat,
   if kind == 5 then 2 else (k != 0).toNat,if peer then s.attempts else 0,
   if peer then s.starts else 0,(peer || kind == 3).toNat]

@[coder_level 2] def cost (c : Config) (s : Sample) (installed : Bool := true) :=
  event c s 1 (decision (Spending.policy c.cap (spent s.state))) installed

@[coder_level 3] def turns (c : Config) (graph : Bool) (plan : Schedule) (s : Sample) :
    Nat → List (List Nat)
  | 0 => []
  | fuel+1 =>
    let checks := [cost c s,cost c s]
    match grant c graph s.state with
    | none => checks
    | some _ =>
      let k := s.starts + 1
      let retry := plan.retry && k == 1
      let tool := plan.completeAt == some k
      let r := measured (if tool then .complete else .progress)
      let t := settle c graph s retry.toNat tool r
      let more := if graph then SigilGoal.signal t.state.goal (gate c t.state)
        else SigilGoal.allowed t.state.goal (gate c t.state)
      checks ++ [event c {s with starts := k} 3 0] ++
        (if retry then [event c (sent s 0) 4 503] else []) ++
        [event c (sent s retry.toNat) 4 200,event c t 5 (if tool then 2 else 1)] ++
        if more then cost c t :: turns c graph plan (reminder t) fuel else []

-- Equality keeps the entire reduced event stream, including duplicate cost
-- checks and every physical attempt. The schedule is a successful-response
-- script, not a model of arbitrary turns or failed submission.
@[coder_level 3] theorem agreement {c : Config} {s : Sample} (sync : Synced c s)
    (plan : Schedule) (fuel : Nat) : turns c true plan s fuel = turns c false plan s fuel := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    simp only [turns, common_grant _ sync.1]
    cases grantEq : ticket c s.state with
    | none => rfl
    | some l =>
      let tool := plan.completeAt == some (s.starts + 1)
      let retry := plan.retry && s.starts + 1 == 1
      let r := measured (if tool then .complete else .progress)
      let t := settle c true s retry.toNat tool r
      have ok : grant c true s.state = some l := grantEq
      have h := preserve sync ok retry.toNat tool r
      have eq : settle c false s retry.toNat tool r = t := by
        simp [t,settle,advance,native_agrees c sync.1]
      have closed : (gate c t.state).finalized = some c.owner := by
        simp [gate,t,settle,advance,grantEq,step,dispatched,fresh,posted,SigilQueue.delivery]
      have same : SigilGoal.signal t.state.goal (gate c t.state) =
          SigilGoal.allowed t.state.goal (gate c t.state) := by
        simp [SigilGoal.signal,SigilQueue.delivery,closed,show (gate c t.state).owner = c.owner from rfl]
      have next : turns c true plan (reminder t) fuel = turns c false plan (reminder t) fuel :=
        ih (saved h.1).1
      simp only [Bool.false_eq_true,↓reduceIte]
      rw [eq,same,next]

@[coder_level 4] def history (graph : Bool) (i : Nat) (plan : Schedule) :=
  let c := {fixture plan.budget with limit := plan.limit}
  let s : Sample := {state := initial c}
  let early := {s with items := 0}
  let rows := [cost c early false,cost c early,event c s 2 0] ++ turns c graph plan s 2
  rows.mapIdx fun j row => graph.toNat :: i :: (j+1) :: row

end Coder.System.Admission
