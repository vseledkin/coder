import Coder.System.UnitHistory

/-! The producer has already validated the terminal occurrences of one
socket. Supersession withdraws update authority, not evidence of usage.
The only outward accounting effect is a single drain. No attempt, send,
retry, continuation grant or consumption of a second visit is modeled. -/
namespace Coder.System.SocketBatch
open Session (Receipt)
open AccountedGoal (Joint)
open PartFuel (ledger units)

-- Keep the most recent report separate. It is eligible to supply an
-- update only if this socket eventually hands off successfully.
@[coder_level 1] inductive Held where
  | empty
  | latest (prior : List Receipt) (last : Receipt)

@[coder_level 1] def Held.rows : Held → List Receipt
  | .empty => []
  | .latest pre r => pre ++ [r]

@[coder_level 1] inductive Phase where
  | collecting (h : Held)
  | aborted
  | handed

@[coder_level 1] inductive Input where
  | retain (r : Receipt)
  | abort
  | handoff

-- Mutually exclusive exits. An empty abort is observable but carries no
-- call. An empty handoff is refused, never a manufactured terminal.
@[coder_level 1] inductive Drain where
  | abort (rs : List Receipt)
  | handoff (prior : List Receipt) (last : Receipt)

@[coder_level 1] def Drain.rows : Drain → List Receipt
  | .abort rs => rs
  | .handoff pre r => pre ++ [r]

@[coder_level 1] def Drain.exit : Drain → Phase
  | .abort _ => .aborted
  | .handoff .. => .handed

@[coder_level 1] def move (p : Phase) (a : Input) : Phase × Option Drain :=
  match p, a with
  | .collecting h, .retain r => (.collecting (.latest h.rows r),none)
  | .collecting h, .abort => (.aborted,some (.abort h.rows))
  | .collecting (.latest pre r), .handoff => (.handed,some (.handoff pre r))
  | _, _ => (p,none)

@[coder_level 1] def run (p : Phase) (xs : List Input) := xs.foldl (fun s a => (move s a).1) p

@[coder_level 1] def drains (p : Phase) : List Input → List Drain
  | [] => []
  | a :: xs => (move p a).2.toList ++ drains (move p a).1 xs

-- Independent input observation. Keep multiplicity, even of identical
-- reports. Only a pre-exit occurrence contributes to this word.
@[coder_level 1] def take : Phase → Input → List Receipt
  | .collecting _, .retain r => [r]
  | _, _ => []

@[coder_level 1] def accepted (p : Phase) : List Input → List Receipt
  | [] => []
  | a :: xs => take p a ++ accepted (move p a).1 xs

@[coder_level 1] def pending : Phase → List Receipt
  | .collecting h => h.rows
  | _ => []

@[coder_level 1] def start := Phase.collecting .empty

variable {p : Phase} {h : Held} {r : Receipt} {d : Drain} {xs ys : List Input}

@[coder_level 2] theorem append (p : Phase) (xs ys : List Input) :
    run p (xs ++ ys) = run (run p xs) ys ∧
    drains p (xs ++ ys) = drains p xs ++ drains (run p xs) ys ∧
    accepted p (xs ++ ys) = accepted p xs ++ accepted (run p xs) ys := by
  refine ⟨List.foldl_append,?_⟩
  induction xs generalizing p with
  | nil => exact ⟨rfl,rfl⟩
  | cons a xs ih =>
    obtain ⟨pay,got⟩ := ih (move p a).1
    constructor
    · simp only [List.cons_append,drains,pay,List.append_assoc]; rfl
    · simp only [List.cons_append,accepted,got,List.append_assoc]; rfl

@[coder_level 2] theorem frozen (d : Drain) (xs : List Input) :
    run d.exit xs = d.exit ∧ drains d.exit xs = [] ∧ accepted d.exit xs = [] := by
  induction xs with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons a _ ih => cases d <;> cases a <;> exact ih

@[coder_level 1] theorem emission (p : Phase) (a : Input) (hit : (move p a).2 = some d) :
    (move p a).1 = d.exit ∧ pending p = d.rows ∧
    ((a = .abort ∧ d = .abort (pending p)) ∨
      ∃ pre last, a = .handoff ∧ p = .collecting (.latest pre last) ∧ d = .handoff pre last) := by
  cases p with
  | collecting h => cases h <;> cases a <;> simp [move] at hit <;> subst d <;>
      simp [move,Drain.exit,pending,Drain.rows,Held.rows]
  | _ => cases a <;> contradiction

@[coder_level 2] theorem conservation (p : Phase) (xs : List Input) :
    pending p ++ accepted p xs = (drains p xs).flatMap Drain.rows ++ pending (run p xs) := by
  induction xs generalizing p with
  | nil => simp [run,drains,accepted]
  | cons a xs ih =>
    have tail := ih (move p a).1
    change _ = _ ++ pending (run (move p a).1 xs)
    rw [drains,accepted,List.flatMap_append,List.append_assoc,← tail]
    cases p with
    | collecting h => cases h <;> cases a <;> simp [move,pending,Held.rows,Drain.rows,take]
    | _ => cases a <;> rfl

-- Either all reports remain held or one drain accounts for the whole
-- accepted input word. Exits do not keep a reusable copy of the debt.
@[coder_level 2] theorem once (h : Held) (xs : List Input) :
    let p := Phase.collecting h
    (∃ k, run p xs = .collecting k ∧ drains p xs = [] ∧ k.rows = h.rows ++ accepted p xs) ∨
    (∃ d, run p xs = d.exit ∧ drains p xs = [d] ∧ d.rows = h.rows ++ accepted p xs) := by
  intro p
  have shape : (∃ k, run p xs = .collecting k ∧ drains p xs = []) ∨
      (∃ d, run p xs = d.exit ∧ drains p xs = [d]) := by
    induction xs generalizing h with
    | nil => exact .inl ⟨h,rfl,rfl⟩
    | cons a xs ih =>
      cases eq : (move p a).2 with
      | none =>
        obtain ⟨k,stay⟩ : ∃ k, (move p a).1 = .collecting k := by
          unfold p at *; cases h <;> cases a <;> first | exact ⟨_,rfl⟩ | contradiction
        change (∃ k, run (move p a).1 xs = _ ∧ drains p (a :: xs) = _) ∨
          (∃ d, run (move p a).1 xs = d.exit ∧ drains p (a :: xs) = [d])
        rw [drains,stay,eq]; exact ih k
      | some d =>
        have endAt := (emission p a eq).1
        obtain ⟨off,silent,_⟩ := frozen d xs
        refine .inr ⟨d,?_,?_⟩
        · change run (move p a).1 xs = _; rw [endAt,off]
        · rw [drains,eq,endAt,silent]; rfl
  have all := conservation p xs
  rcases shape with ⟨k,e,f⟩ | ⟨d,e,f⟩
  · rw [e,f] at all; exact .inl ⟨k,e,f,all.symm⟩
  · rw [e,f] at all
    refine .inr ⟨d,e,f,?_⟩
    cases d <;> simpa [Drain.exit,pending,p] using all.symm

-- No dispatch is interposed between reports. Only the final drain
-- projects the answer onto accounting and (when present) the goal.
@[coder_level 1] structure Frame where
  joint : Joint
  estimated : Bool

@[coder_level 1] def Frame.bill (s : Frame) := s.joint.meter.bill
@[coder_level 1] def Frame.goal (s : Frame) := s.joint.localState.goal

-- Reuse the active/outside partition of SummaryCut.post, not its
-- summary reservation protocol. An inactive goal cannot absorb new
-- units; those later retained calls still go to the lifetime ledger.
@[coder_level 3] def applyRow (s : Frame) (r : Receipt) (u : Goal.Update) : Frame :=
  let t := SummaryCut.post s.joint r
  let g := s.goal.map fun g => Goal.settle g r.amount u
  ⟨⟨{s.joint.localState with goal := g},t.meter⟩,SummaryCut.estimated s.estimated s.joint r⟩

@[coder_level 3] def prior (s : Frame) (r : Receipt) := applyRow s r .progress

@[coder_level 3] def park (s : Frame) : Frame :=
  {s with joint := {s.joint with localState :=
    {s.joint.localState with goal := s.goal.map Goal.reopen}}}

-- Accounting consumer, not a second owner. Handoff transfers one batch
-- for consumption, not an already-paid prefix plus a new admission.
@[coder_level 3] def consume (s : Frame) : Drain → Frame
  | .abort rs => park (rs.foldl prior s)
  | .handoff pre last => applyRow (pre.foldl prior s) last last.update

@[coder_level 3] def settle (s : Frame) (p : Phase) (xs : List Input) :=
  (drains p xs).foldl consume s

variable {s t v : Frame} {rs rt : List Receipt}

-- Preserve the visit, run, pending state and all other lifecycle fields.
-- The word is a projection of incurred obligations, never proof that the
-- producer was authorized to start additional attempts.
@[coder_invariant, coder_level 3] structure Posted (s t : Frame) (rs : List Receipt) : Prop where
  ordered : t.bill = (rs.map Receipt.call).foldl Accounting.record s.bill
  lifetime : ∃ cs, UnitHistory.Link s.joint t.joint cs rs
  unchanged : t.joint.localState = {s.joint.localState with goal := t.goal}
  sticky : s.estimated = true → t.estimated = true
  inactive : Lifecycle.active s.joint.localState = false → t.goal = s.goal ∧ t.estimated = s.estimated

@[coder_level 3] theorem idle (s : Frame) : Posted s s [] :=
  ⟨rfl,⟨[],rfl,rfl⟩,rfl,id,fun _ => ⟨rfl,rfl⟩⟩

@[coder_level 3] theorem join (a : Posted s t rs) (b : Posted t v rt) : Posted s v (rs ++ rt) := by
  obtain ⟨cs,x⟩ := a.lifetime
  obtain ⟨ds,y⟩ := b.lifetime
  refine ⟨by rw [List.map_append,List.foldl_append,← a.ordered,b.ordered],
    ⟨cs ++ ds,UnitHistory.join x y⟩,?_,fun on => b.sticky (a.sticky on),?_⟩
  · rw [b.unchanged,a.unchanged]
  · intro off
    obtain ⟨eg,ee⟩ := a.inactive off
    have stop : Lifecycle.active t.joint.localState = false := by
      rw [a.unchanged,eg]; exact off
    obtain ⟨fg,fe⟩ := b.inactive stop
    exact ⟨fg.trans eg,fe.trans ee⟩

@[coder_level 3] theorem progress (s : Frame) (r : Receipt) :
    (prior s r).joint = SummaryCut.post s.joint r := by
  cases on : Lifecycle.active s.joint.localState with
  | true => simp [prior,applyRow,SummaryCut.post,on,Frame.goal]
  | false =>
    have same : s.goal.map (fun g => Goal.settle g r.amount .progress) = s.goal := by
      cases eq : s.goal with
      | none => rfl
      | some g =>
        have no : g.status ≠ .active := by
          unfold Frame.goal at eq; simpa [Lifecycle.active,eq] using on
        simp [Goal.settle,no]
    simp only [prior,applyRow,same,SummaryCut.post,on,Bool.false_eq_true,↓reduceIte]; rfl

@[coder_level 3] theorem one (s : Frame) (r : Receipt) (u : Goal.Update) :
    Posted s (applyRow s r u) [r] := by
  refine ⟨(SummaryCut.ledger s.joint r).1,?_,rfl,fun h => by simp [applyRow,SummaryCut.estimated,h],?_⟩
  · have eq : UnitHistory.pair (applyRow s r u).joint = UnitHistory.pair (prior s r).joint := by
      simp only [UnitHistory.pair,applyRow,prior,Lifecycle.used,Frame.goal]
      cases s.joint.localState.goal with
      | none => rfl
      | some g => simp [Goal.settle]; split <;> rfl
    rw [progress] at eq
    cases on : Lifecycle.active s.joint.localState with
    | true => exact ⟨[.goal r],eq.trans (UnitHistory.post on r).1,rfl⟩
    | false =>
      obtain ⟨localEq,_,meter⟩ := SummaryCut.inactive on r s.estimated
      refine ⟨[.other r],eq.trans ?_,rfl⟩
      unfold UnitHistory.pair; rw [localEq,meter]; rfl
  · intro off
    refine ⟨?_,(SummaryCut.inactive off r s.estimated).2.1⟩
    change s.goal.map (fun g => Goal.settle g r.amount u) = s.goal
    cases eq : s.goal with
    | none => rfl
    | some g =>
      have no : g.status ≠ .active := by
        unfold Frame.goal at eq; simpa [Lifecycle.active,eq] using off
      simp [Goal.settle,no]

@[coder_level 3] theorem parked (s : Frame) : Posted s (park s) [] ∧
    Lifecycle.active (park s).joint.localState = false := by
  have same : Lifecycle.used (park s).joint.localState = Lifecycle.used s.joint.localState := by
    simp only [Lifecycle.used,park,Frame.goal]
    cases s.joint.localState.goal with
    | none => rfl
    | some g => simp [Goal.reopen]; split <;> rfl
  refine ⟨⟨rfl,⟨[],?_,rfl⟩,rfl,id,?_⟩,?_⟩
  · unfold UnitHistory.pair; rw [same]; rfl
  · intro off
    change s.goal.map Goal.reopen = s.goal ∧ s.estimated = s.estimated
    cases eq : s.goal with
    | none => exact ⟨rfl,rfl⟩
    | some g =>
      have no : g.status ≠ .active := by
        unfold Frame.goal at eq; simpa [Lifecycle.active,eq] using off
      simp [Goal.reopen,no]
  · simp only [Lifecycle.active,park]
    cases s.goal <;> simp [Goal.no_unattended_restart]

@[coder_level 3] theorem prefix_paid (s : Frame) (rs : List Receipt) :
    Posted s (rs.foldl prior s) rs := by
  induction rs generalizing s with
  | nil => exact idle s
  | cons r rs ih => exact join (one s r .progress) (ih (prior s r))

@[coder_level 3] theorem paid (s : Frame) (d : Drain) : Posted s (consume s d) d.rows := by
  cases d with
  | abort rs => simpa only [List.append_nil,consume,Drain.rows] using join (prefix_paid s rs) (parked _).1
  | handoff pre last => exact join (prefix_paid s pre) (one _ last last.update)

@[coder_level 3] theorem Posted.balance (a : Posted s t rs) :
    UnitHistory.total t.joint = UnitHistory.total s.joint + units rs ∧
    (Lifetime.Balanced s.joint.meter (Lifecycle.used s.joint.localState) →
      Lifetime.Balanced t.joint.meter (Lifecycle.used t.joint.localState)) := by
  obtain ⟨cs,link⟩ := a.lifetime
  refine ⟨(UnitHistory.exact_units link).2,fun ok => ?_⟩
  have preserved := (Lifetime.history (UnitHistory.pair s.joint) cs ok).1
  rw [← link.1] at preserved; exact preserved

@[coder_level 3] theorem Posted.counts (a : Posted s t rs) :
    t.bill.calls = s.bill.calls + rs.length ∧
    (t.bill.complete = true ↔ s.bill.complete = true ∧ ∀ r ∈ rs, r.amount.isSome = true) ∧
    (t.bill.priced = true ↔ s.bill.priced = true ∧ ∀ r ∈ rs, r.charge.isSome = true) := by
  rw [a.ordered,MultiWindow.count_calls,Accounting.complete_iff,Accounting.priced_iff]
  refine ⟨rfl,and_congr_right fun _ => ⟨fun h r mem => h r.call (List.mem_map_of_mem mem),?_⟩,
    and_congr_right fun _ => ⟨fun h r mem => h r.call (List.mem_map_of_mem mem),?_⟩⟩
  all_goals intro h c mem; obtain ⟨r,inList,rfl⟩ := List.mem_map.mp mem; exact h r inList

-- This is the future spending decision only; even .allow is not a grant.
@[coder_level 2] def check (s : Frame) (cap : Option Nat) :=
  Spending.policy cap (Accounting.publish s.bill.priced (s.bill.cost + s.bill.extra))

@[coder_level 3] theorem permission (s : Frame) (cap : Option Nat) :
    AccountedGoal.allowed s.joint.meter cap = true ↔ check s cap = .allow := by
  unfold AccountedGoal.allowed; rw [decide_eq_true_eq]; rfl

@[coder_level 3] theorem Posted.capped (a : Posted s t rs) (limit : Nat) :
    (check t (some limit) = .allow ↔ s.bill.priced = true ∧
      (∀ r ∈ rs, r.charge.isSome = true) ∧ t.bill.cost + t.bill.extra < limit) ∧
    (check t (some limit) = .unknown ↔ s.bill.priced = false ∨ ∃ r ∈ rs, r.charge = none) ∧
    (check t (some limit) = .reached ↔ t.bill.priced = true ∧ limit ≤ t.bill.cost + t.bill.extra) := by
  have prices := a.counts.2.2
  have unknown : t.bill.priced = false ↔ s.bill.priced = false ∨ ∃ r ∈ rs, r.charge = none := by
    constructor
    · intro off
      cases h : s.bill.priced with
      | false => exact .inl rfl
      | true =>
        right; apply Classical.byContradiction
        intro all
        have yes := prices.mpr ⟨h,fun r mem => by
          cases e : r.charge with
          | none => exact (all ⟨r,mem,e⟩).elim
          | some => rfl⟩
        rw [off] at yes; contradiction
    · intro missing
      apply Bool.eq_false_iff.mpr; intro yes
      obtain ⟨good,all⟩ := prices.mp yes
      rcases missing with no | ⟨r,mem,no⟩
      · rw [no] at good; contradiction
      · have := all r mem; simp [no] at this
  rw [← unknown,← and_assoc (a := s.bill.priced = true),← prices]
  unfold check Accounting.publish
  cases h : t.bill.priced with
  | false => simp [Spending.policy,Spending.rules,Spending.Pattern.test]
  | true => simp [Spending.priced]; split <;> simp_all

@[coder_level 3] theorem Posted.unknown (a : Posted s t rs) (missing : r ∈ rs) (gap : r.charge = none)
    (limit : Nat) :
    t.bill.priced = false ∧ check t (some limit) = .unknown ∧
    AccountedGoal.allowed t.joint.meter (some limit) = false ∧ check t none = .allow ∧
    ∀ later, let b := ledger t.bill later
      Spending.policy (some limit) (Accounting.publish b.priced (b.cost + b.extra)) = .unknown := by
  have price : t.bill.priced = false := Bool.eq_false_iff.mpr fun ok => by
    have m := (a.counts.2.2.mp ok).2 r missing
    simp [gap] at m
  have veto := (a.capped limit).2.1.mpr (.inr ⟨r,missing,gap⟩)
  refine ⟨price,veto,Bool.eq_false_iff.mpr ?_,rfl,?_⟩
  · intro yes; have := (permission t _).mp yes; rw [veto] at this; contradiction
  · intro later b
    have off : b.priced = false := Bool.eq_false_iff.mpr fun yes =>
      Bool.false_ne_true (price.symm.trans ((Accounting.priced_iff ..).mp yes).1)
    simp only [Accounting.publish,off,Bool.false_eq_true,↓reduceIte]; rfl

-- Expose each occurrence in its original position. The prefix below
-- is a mathematical fold cut, not an action or another admission site.
@[coder_level 3] theorem Posted.at_row {pre rest : List Receipt}
    (a : Posted s t (pre ++ r :: rest)) :
    let before := ledger s.bill pre
    let after := Accounting.record before r.call
    t.bill = ledger after rest ∧ before.calls = s.bill.calls + pre.length ∧
    after.calls = before.calls + 1 ∧ t.bill.calls = after.calls + rest.length ∧
    before.cost + before.extra + max (r.charge.getD 0) (r.quote.getD 0) ≤ t.bill.cost + t.bill.extra := by
  intro before after
  have eq : t.bill = ledger after rest := by rw [a.ordered,List.map_append,List.foldl_append]; rfl
  exact ⟨eq,MultiWindow.count_calls _ _,rfl,by rw [eq]; exact MultiWindow.count_calls _ _,by
    rw [eq]; exact Nat.le_trans (Accounting.quote_floor before r.call) (MultiWindow.floor after _)⟩

@[coder_level 3] theorem Posted.no_cutoff {pre rest : List Receipt}
    (a : Posted s t (pre ++ rest)) (limit : Nat)
    (halt : let b := ledger s.bill pre
      Spending.policy (some limit) (Accounting.publish b.priced (b.cost + b.extra)) ≠ .allow) :
    t.bill = ledger (ledger s.bill pre) rest ∧
    t.bill.calls = (ledger s.bill pre).calls + rest.length ∧
    check t (some limit) ≠ .allow ∧ AccountedGoal.allowed t.joint.meter (some limit) = false := by
  let b := ledger s.bill pre
  have eq : t.bill = ledger b rest := by rw [a.ordered,List.map_append,List.foldl_append]; rfl
  have veto : check t (some limit) ≠ .allow := by
    intro yes
    obtain ⟨price,all,below⟩ := (a.capped limit).1.mp yes
    have priced : b.priced = true := by
      apply (Accounting.priced_iff ..).mpr
      refine ⟨price,?_⟩
      intro c mem; obtain ⟨r,here,rfl⟩ := List.mem_map.mp mem
      exact all r (List.mem_append_left _ here)
    have le : b.cost + b.extra ≤ t.bill.cost + t.bill.extra := by rw [eq]; exact MultiWindow.floor b _
    apply halt; change Spending.policy _ (Accounting.publish b.priced (b.cost + b.extra)) = _
    simp [Accounting.publish,priced,Spending.priced,Nat.lt_of_le_of_lt le below]
  exact ⟨eq,by rw [eq]; exact MultiWindow.count_calls _ _,veto,
    Bool.eq_false_iff.mpr fun yes => veto ((permission t _).mp yes)⟩

-- Exactly one of the three cases, by the actual terminal phase.
-- With no exit there is no intermediate accounting or goal effect.
@[coder_invariant, coder_level 3] def Outcome (s : Frame) (xs : List Input) : Prop :=
  let rs := accepted start xs
  let ds := drains start xs
  let t := settle s start xs
  match run start xs with
  | .collecting h => ds = [] ∧ t = s ∧ h.rows = rs
  | .aborted => ds = [.abort rs] ∧ t = park (rs.foldl prior s) ∧ Posted s t rs ∧
      Lifecycle.active t.joint.localState = false
  | .handed => ∃ pre last, rs = pre ++ [last] ∧ ds = [.handoff pre last] ∧
      t = applyRow (pre.foldl prior s) last last.update ∧ Posted s t rs

@[coder_level 3] theorem history (s : Frame) (xs : List Input) : Outcome s xs := by
  rcases once .empty xs with ⟨k,phase,quiet,rows⟩ | ⟨d,phase,hit,rows⟩
  · unfold Outcome settle start; rw [phase,quiet]; exact ⟨rfl,rfl,rows⟩
  · change d.rows = accepted start xs at rows
    have eq : settle s start xs = consume s d := by unfold settle start; rw [hit]; rfl
    have effect : Posted s (settle s start xs) (accepted start xs) := by rw [eq,← rows]; exact paid s d
    change run start xs = d.exit at phase
    change drains start xs = [d] at hit
    unfold Outcome; rw [phase]
    cases d with
    | abort rs =>
      change rs = _ at rows; subst rs
      exact ⟨hit,eq,effect,by rw [eq]; exact (parked _).2⟩
    | handoff pre last => exact ⟨pre,last,rows.symm,hit,eq,effect⟩

@[coder_level 3] theorem splice (s : Frame) (p : Phase) (xs ys : List Input) :
    settle s p (xs ++ ys) = settle (settle s p xs) (run p xs) ys := by
  unfold settle; rw [(append p xs ys).2.1,List.foldl_append]

-- Every later proposal, in particular another abort or the competing
-- handoff, is ineffective after the drain. No second consumer runs.
@[coder_level 3] theorem sealed (s : Frame) (phase : run p xs = d.exit) (ys : List Input) :
    run p (xs ++ ys) = d.exit ∧ drains p (xs ++ ys) = drains p xs ∧
    accepted p (xs ++ ys) = accepted p xs ∧ settle s p (xs ++ ys) = settle s p xs := by
  obtain ⟨a,b,c⟩ := append p xs ys
  obtain ⟨off,quiet,no⟩ := frozen d ys
  rw [a,b,c,phase,off,quiet,no,List.append_nil,List.append_nil,splice,phase]
  unfold settle; rw [quiet]; exact ⟨rfl,rfl,rfl,rfl⟩

-- Interface to a separately validated sequence of retained terminal
-- occurrences. The payload is never compared or deduplicated here.
@[coder_level 1] def stream (rs : List Receipt) := rs.map Input.retain

@[coder_level 2] theorem load (h : Held) (rs : List Receipt) :
    let p := Phase.collecting h
    (∃ k, run p (stream rs) = .collecting k ∧ k.rows = h.rows ++ rs) ∧
    drains p (stream rs) = [] ∧ accepted p (stream rs) = rs := by
  induction rs generalizing h with
  | nil => exact ⟨⟨h,rfl,(List.append_nil _).symm⟩,rfl,rfl⟩
  | cons r rs ih =>
    obtain ⟨⟨k,phase,rows⟩,none,all⟩ := ih (.latest h.rows r)
    exact ⟨⟨k,phase,by simpa [Held.rows] using rows⟩,none,congrArg (List.cons r) all⟩

@[coder_level 3] theorem retained (s : Frame) (rs : List Receipt) :
    (∃ h, run start (stream rs) = .collecting h ∧ h.rows = rs) ∧
    drains start (stream rs) = [] ∧ settle s start (stream rs) = s := by
  obtain ⟨⟨h,phase,rows⟩,none,_⟩ := load .empty rs
  exact ⟨⟨h,phase,rows⟩,none,by unfold settle start; rw [none]; rfl⟩

@[coder_level 3] theorem abort (s : Frame) (rs : List Receipt) (later : List Input) :
    let xs := stream rs ++ .abort :: later
    let t := settle s start xs
    run start xs = .aborted ∧ drains start xs = [.abort rs] ∧
    accepted start xs = rs ∧ t = park (rs.foldl prior s) ∧ Posted s t rs ∧
    Lifecycle.active t.joint.localState = false ∧ settle s start (xs ++ [.abort]) = t := by
  intro xs t
  obtain ⟨⟨h,phase,_⟩,_,all⟩ := load .empty rs
  obtain ⟨a,_,c⟩ := append start (stream rs) (.abort :: later)
  obtain ⟨off,_,no⟩ := frozen (.abort rs) later
  have final : run start xs = .aborted := by rw [a,show run start (stream rs) = _ from phase]; exact off
  have seen : accepted start xs = rs := by
    unfold start at c ⊢; rw [c,phase,all]; change rs ++ accepted (Drain.exit (.abort rs)) later = _
    rw [no,List.append_nil]
  have hst := history s xs
  unfold Outcome at hst; rw [final,seen] at hst
  exact ⟨final,hst.1,seen,hst.2.1,hst.2.2.1,hst.2.2.2,
    (sealed (d := .abort rs) s final [.abort]).2.2.2⟩

@[coder_level 3] theorem handoff (s : Frame) (pre : List Receipt) (last : Receipt) (later : List Input) :
    let xs := stream (pre ++ [last]) ++ .handoff :: later
    let t := settle s start xs
    run start xs = .handed ∧ drains start xs = [.handoff pre last] ∧
    t = applyRow (pre.foldl prior s) last last.update ∧ Posted s t (pre ++ [last]) ∧
    settle s start (xs ++ [.abort]) = t := by
  intro xs t
  obtain ⟨⟨h,phase,rows⟩,quiet,_⟩ := load .empty pre
  change h.rows = pre at rows
  have shape : xs = stream pre ++ .retain last :: .handoff :: later := by simp [xs,stream]
  obtain ⟨a,b,_⟩ := append (.collecting .empty) (stream pre) (.retain last :: .handoff :: later)
  obtain ⟨off,silent,_⟩ := frozen (.handoff pre last) later
  have final : run start xs = .handed := by unfold start; rw [shape,a,phase]; exact off
  have word : drains start xs = [.handoff pre last] := by
    unfold start; rw [shape,b,quiet,phase]
    change [.handoff h.rows last] ++ drains (Drain.exit (.handoff pre last)) later = _
    rw [rows,silent]; rfl
  have eq : t = consume s (.handoff pre last) := by unfold t settle; rw [word]; rfl
  exact ⟨final,word,eq,by rw [eq]; exact paid s (.handoff pre last),
    (sealed (d := .handoff pre last) s final [.abort]).2.2.2⟩

-- The abort and the handoff below range over the same full retained
-- word. Comparing outcomes never applies the two drains in sequence.
@[coder_level 3] theorem alternatives (s : Frame) (pre : List Receipt) (last : Receipt)
    (later : List Input) :
    let rs := pre ++ [last]
    let openWord := stream rs
    let aborted := openWord ++ .abort :: later
    let handed := openWord ++ .handoff :: later
    let a := settle s start aborted
    let b := settle s start handed
    settle s start openWord = s ∧ run start aborted = .aborted ∧ run start handed = .handed ∧
    a.bill = ledger s.bill rs ∧ b.bill = a.bill ∧
    a.estimated = b.estimated ∧
    a.goal = (pre.foldl prior s).goal.map (fun g => Goal.reopen (Goal.settle g last.amount .progress)) ∧
    b.goal = (pre.foldl prior s).goal.map (fun g => Goal.settle g last.amount last.update) := by
  intro rs openWord aborted handed a b
  obtain ⟨off,_,_,drop,x,_⟩ := abort s rs later
  obtain ⟨out,_,handover,y,_⟩ := handoff s pre last later
  refine ⟨(retained s rs).2.2,off,out,x.ordered,y.ordered.trans x.ordered.symm,?_,?_,congrArg Frame.goal handover⟩
  · change a = _ at drop; change b = _ at handover
    rw [drop,handover]; unfold rs; rw [List.foldl_append]; rfl
  · change a = _ at drop; rw [drop]; unfold rs; rw [List.foldl_append]
    change ((pre.foldl prior s).goal.map (fun g => Goal.settle g last.amount .progress)).map
      Goal.reopen = _
    rw [Option.map_map]; rfl

-- Even an otherwise eligible update on a superseded report is inert.
@[coder_level 3] theorem masked (s : Frame) (pre rest : List Receipt) (r : Receipt)
    (update : Goal.Update) :
    let changed := {r with update}
    consume s (.abort (pre ++ changed :: rest)) = consume s (.abort (pre ++ r :: rest)) ∧
    ∀ last, consume s (.handoff (pre ++ changed :: rest) last) =
      consume s (.handoff (pre ++ r :: rest) last) := by
  intro changed
  have eq : prior (pre.foldl prior s) changed = prior (pre.foldl prior s) r := by
    simp only [prior,applyRow,SummaryCut.post,SummaryCut.estimated,changed]; split <;> rfl
  simp only [consume,List.foldl_append,List.foldl_cons,eq,and_self,implies_true]

-- Once a budget or missing reading stops the goal, the remainder
-- cannot update it. All later reports still debit the lifetime ledger.
@[coder_level 3] theorem halted (s : Frame) (pre rest : List Receipt) (last : Receipt)
    (off : Lifecycle.active (pre.foldl prior s).joint.localState = false) :
    let u := pre.foldl prior s
    let t := consume s (.handoff (pre ++ rest) last)
    t.goal = u.goal ∧ t.estimated = u.estimated ∧
    t.bill = ledger u.bill (rest ++ [last]) ∧
    t.bill.calls = u.bill.calls + rest.length + 1 := by
  intro u t
  have effect : Posted u t (rest ++ [last]) := by
    simp only [t,consume,List.foldl_append]; exact paid u (.handoff rest last)
  obtain ⟨goal,est⟩ := effect.inactive off
  exact ⟨goal,est,effect.ordered,by rw [effect.counts.1,List.length_append]; simp [Nat.add_assoc]⟩

-- A single Session ticket does not authorize a second logical post.
-- A caller cannot reinterpret the batch as a Joined successor by
-- copying ticket history and merely swapping in the new ledger.
@[coder_level 3] theorem not_visits (c : Session.Config) (before after : Session.State)
    (joined : Session.Joined c before) (owed : before.pending = true)
    (unchanged : after.tickets = before.tickets) (a : Posted s t rs)
    (base : s.bill = before.bill) (book : t.bill = after.bill) (many : 1 < rs.length) :
    ¬ Session.Joined c after := by
  intro wrong
  have old := joined.2.1
  have now := wrong.2.1
  have num := a.counts.1
  rw [owed] at old; rw [unchanged] at now; rw [base,book] at num
  simp only [Bool.toNat_true] at old; omega

-- An unpriced occurrence is not an excuse to stop recording the suffix.
-- Covers either exit and arbitrary opening prices, including unknown.
@[coder_level 3] theorem unknown (s : Frame) (d : Drain) (limit : Nat)
    (gap : r.charge = none) (mem : r ∈ d.rows) :
    let t := consume s d
    t.bill = ledger s.bill d.rows ∧ t.bill.calls = s.bill.calls + d.rows.length ∧
    t.bill.priced = false ∧ check t (some limit) = .unknown ∧
    AccountedGoal.allowed t.joint.meter (some limit) = false ∧
    AccountedGoal.allowed t.joint.meter none = true := by
  intro t
  have a := paid s d
  obtain ⟨missing,veto,no,allow,_⟩ := a.unknown mem gap limit
  exact ⟨a.ordered,a.counts.1,missing,veto,no,(permission t _).mpr allow⟩

-- Adapter for arbitrary interleavings of retain and close proposals.
-- Both exits return the same consumer contract, never the open prefix.
@[coder_level 3] theorem closed (s : Frame) (xs : List Input)
    (ended : run start xs = .aborted ∨ run start xs = .handed) :
    let rs := accepted start xs
    let t := settle s start xs
    ∃ d, drains start xs = [d] ∧ d.exit = run start xs ∧ d.rows = rs ∧
      t = consume s d ∧ Posted s t rs ∧ t.bill.calls = s.bill.calls + rs.length ∧
      (∀ limit, (∃ r ∈ rs, r.charge = none) →
        check t (some limit) = .unknown ∧ AccountedGoal.allowed t.joint.meter (some limit) = false) ∧
      ∀ later, settle s start (xs ++ later) = t ∧ drains start (xs ++ later) = [d] := by
  intro rs t
  rcases once .empty xs with ⟨k,openAt,_⟩ | ⟨d,phase,word,rows⟩
  · change run start xs = .collecting k at openAt
    rw [openAt] at ended; rcases ended with e|e <;> contradiction
  · change drains start xs = [d] at word
    change d.rows = rs at rows
    have eq : t = consume s d := by unfold t settle; rw [word]; rfl
    have post : Posted s t rs := by rw [eq,← rows]; exact paid s d
    refine ⟨d,word,phase.symm,rows,eq,post,post.counts.1,?_,?_⟩
    · rintro limit ⟨r,mem,gap⟩
      obtain ⟨_,veto,blocked,_⟩ := post.unknown mem gap limit
      exact ⟨veto,blocked⟩
    · intro later
      obtain ⟨_,same,_,keep⟩ := sealed s phase later
      exact ⟨keep,same.trans word⟩

namespace Witness
-- Supplied charges and quotes are already in ledger units. No conversion
-- from token counts to money. The shared rounding rule distinguishes debit order.
@[coder_level 1] def seed (budget : Option Nat) : Frame := ⟨SummaryCut.Demo.launch budget,false⟩
@[coder_level 1] def early : Receipt :=
  ⟨some ⟨100,80,5,1⟩,some 7,some 500,.complete,some 7000,true⟩
@[coder_level 1] def gap : Receipt :=
  ⟨some ⟨12,5,4,2⟩,some 3,none,.pause,some 3000,false⟩
@[coder_level 1] def last : Receipt :=
  ⟨some ⟨10,0,4,2⟩,some 2,some 1000,.complete,none,true⟩
@[coder_level 1] def reports := [early,gap,last]
@[coder_level 1] def noise := [Input.abort,.handoff,.retain last,.abort]

-- The quotes exhaust the cap at the first mathematical cut. The second
-- price is unknown. Neither fact can suppress the already-held last row.
@[coder_level 3] theorem bills :
    let s := seed none
    let a := consume s (.abort reports)
    let b := consume s (.handoff [early,gap] last)
    MultiWindow.Ready 17 s.joint ∧ check s (some 7000) = .allow ∧
    check (prior s early) (some 7000) = .reached ∧
    check (prior (prior s early) gap) (some 7000) = .unknown ∧
    a.bill = b.bill ∧ a.bill.calls = 3 ∧ a.bill.complete = true ∧ a.bill.priced = false ∧
    a.bill.cost = 1000 ∧ a.bill.extra = 10000 ∧ a.estimated = true ∧ b.estimated = true ∧
    (∀ limit, AccountedGoal.allowed b.joint.meter (some limit) = false) ∧
    (ledger s.bill [last,gap,early]).cost = 2000 ∧
    a.bill.cost ≠ (ledger s.bill [last,gap,early]).cost := by
  intro s a b
  have x : a.bill = ledger {} reports := (paid s (.abort reports)).ordered
  have y : b.bill = ledger {} reports := (paid s (.handoff [early,gap] last)).ordered
  have atCap : (prior s early).bill = ledger {} [early] := (one s early .progress).ordered
  have poison : (prior (prior s early) gap).bill = ledger {} [early,gap] := (prefix_paid s [early,gap]).ordered
  refine ⟨SummaryCut.Demo.valid none,rfl,?_,?_,x.trans y.symm,?_,?_,?_,?_,?_,rfl,rfl,?_,?_,?_⟩
  · unfold check; rw [atCap]; decide
  · unfold check; rw [poison]; decide
  · rw [x]; decide
  · rw [x]; decide
  · rw [x]; decide
  · rw [x]; decide
  · rw [x]; decide
  · intro limit
    exact (unknown s (.handoff [early,gap] last) limit (r := gap) rfl
      (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2.2.2.2.1
  · change (ledger {} [last,gap,early]).cost = 2000; decide
  · rw [x]; change (ledger {} reports).cost ≠ (ledger {} [last,gap,early]).cost; decide

@[coder_level 3] theorem exits :
    let s := seed none
    let xs := stream reports
    let a := xs ++ .abort :: noise
    let b := xs ++ .handoff :: noise
    settle s start xs = s ∧ drains start xs = [] ∧
    drains start a = [.abort reports] ∧ drains start b = [.handoff [early,gap] last] ∧
    run start a = .aborted ∧ run start b = .handed ∧
    (settle s start a).bill.calls = 3 ∧ (settle s start b).bill.calls = 3 ∧
    (settle s start a).goal = some ⟨9,.paused,none,54,1⟩ ∧
    (settle s start b).goal = some ⟨9,.complete,none,54,1⟩ ∧
    (settle s start a).joint.localState.issued = 0 ∧ (settle s start b).joint.localState.issued = 0 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- The first reply stops this goal. Later evidence is outside pursuit,
-- not discarded. Neither an unpriced row nor the handoff can restart it.
@[coder_level 3] theorem stopped :
    let s := seed (some 27)
    let t := settle s start (stream reports ++ .handoff :: noise)
    t.goal = some ⟨9,.budgetLimited,some 27,27,1⟩ ∧ t.bill.calls = 3 ∧
    t.joint.meter.ordinary = 27 ∧ UnitHistory.total t.joint = 54 ∧
    t.bill.priced = false ∧ t.estimated = false ∧ t.bill.cost = 1000 := by
  intro s t
  have eq : t.bill = ledger {} reports := (handoff s [early,gap] last noise).2.2.2.1.ordered
  rw [eq]; exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,by decide⟩

@[coder_level 3] theorem equal_reports :
    let s := seed none
    let rs := [last,last]
    let xs := stream rs ++ [.abort,.abort,.retain last,.handoff]
    accepted start xs = rs ∧ drains start xs = [.abort rs] ∧
    (settle s start xs).bill.calls = 2 ∧ (settle s start xs).bill.cost = 2000 ∧
    (settle s start xs).goal = some ⟨9,.paused,none,24,1⟩ := by
  intro s rs xs
  have eq : (settle s start xs).bill = ledger {} [last,last] :=
    (abort s rs [.abort,.retain last,.handoff]).2.2.2.2.1.ordered
  rw [eq]; exact ⟨rfl,rfl,rfl,by decide,rfl⟩

end Witness
end Coder.System.SocketBatch
