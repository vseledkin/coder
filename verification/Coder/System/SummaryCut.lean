import Coder.System.MultiWindow
import Coder.System.SummaryGoal

/-! One already-authorized summary at an owner boundary. Settlement is
not a main reply. No prices are reconstructed from usage, or vice versa.
The owner of the outstanding summary supplies one fresh terminal result. -/
namespace Coder.System.SummaryCut
open Lifecycle
open AccountedGoal (Joint)
open MultiWindow (Ready Effect)
open Session (Receipt)

-- A null usage record, not a successful measured zero or a zero cost.
@[coder_level 0] def absent : Receipt :=
  ⟨none,none,none,.progress,none,false⟩

-- Lifetime.other is the outside-current-goal partition, not an assertion
-- that the summary was an ordinary main request. Never execute r.update.
@[coder_level 3] def post (s : Joint) (r : Receipt) : Joint :=
  if active s.localState then
    ⟨{s.localState with goal := s.localState.goal.map fun g => Goal.settle g r.amount .progress},
      Lifetime.step s.meter (used s.localState) (.goal r)⟩
  else ⟨s.localState,Lifetime.step s.meter (used s.localState) (.other r)⟩

@[coder_level 1] def other (s : Joint) (r : Receipt) :=
  if active s.localState then 0 else r.amount.getD 0

-- This estimate bit is separate: Joint and Goal.State do not carry it.
@[coder_level 1] def estimated (prior : Bool) (s : Joint) (r : Receipt) :=
  prior || (active s.localState && (!r.cacheMeasured || r.amount.isNone))

variable {i : Nat} {s : Joint} {g : Goal.State}

@[coder_level 2] theorem identity (s : Joint) (r : Receipt) :
    let t := post s r
    key t.localState = key s.localState ∧ t.localState.pending = s.localState.pending ∧
    Advances s.localState t.localState ∧ Advances t.localState s.localState ∧
    ∀ k, Retired t.localState k ↔ Retired s.localState k := by
  intro t
  cases live : active s.localState <;> simp [t,post,live,key,Advances,Retired]

@[coder_level 3] theorem ledger (s : Joint) (r : Receipt) :
    let t := post s r
    t.meter.bill = Accounting.record s.meter.bill r.call ∧
    t.meter.retired = s.meter.retired ∧ t.meter.ordinary = s.meter.ordinary + other s r ∧
    t.meter.bill.calls = s.meter.bill.calls + 1 ∧
    t.meter.bill.complete = (s.meter.bill.complete && r.amount.isSome) ∧
    t.meter.bill.priced = (s.meter.bill.priced && r.charge.isSome) ∧
    s.meter.bill.cost + s.meter.bill.extra + max (r.charge.getD 0) (r.quote.getD 0) ≤
      t.meter.bill.cost + t.meter.bill.extra := by
  intro t
  cases live : active s.localState <;> simp only [t,post,other,live,Bool.false_eq_true,↓reduceIte] <;>
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,Accounting.quote_floor s.meter.bill r.call⟩

@[coder_level 3] theorem live_goal (goal : s.localState.goal = some g) (on : g.status = .active)
    (r : Receipt) :
    let u := Goal.settle g r.amount .progress
    (post s r).localState.goal = some u ∧ u.objective = g.objective ∧ u.budget = g.budget ∧
    u.turn = g.turn ∧ u.used = g.used + r.amount.getD 0 ∧
    u.status = (if g.budget.any (· ≤ g.used + r.amount.getD 0) then .budgetLimited
      else if g.budget.isSome && r.amount.isNone then .usageLimited else .active) := by
  simp [post,active,goal,on,Goal.settle]

@[coder_level 3] theorem inactive (off : active s.localState = false) (r : Receipt) (prior : Bool) :
    (post s r).localState = s.localState ∧ estimated prior s r = prior ∧
    (post s r).meter = Lifetime.step s.meter (used s.localState) (.other r) := by
  simp [post,off,estimated]

@[coder_level 3] theorem ready (ok : Ready i s) (r : Receipt) : Ready i (post s r) := by
  have free := (identity s r).2.1.trans ok.2
  refine ⟨⟨?_,?_⟩,free⟩
  · cases live : active s.localState with
    | false => rw [(inactive live r false).1]; exact ok.1.1
    | true =>
      obtain ⟨g,goal,on⟩ : ∃ g, s.localState.goal = some g ∧ g.status = .active := by
        cases h : s.localState.goal <;> simp [active,h] at live ⊢; exact live
      obtain ⟨rev,prior⟩ := ok.1.1.2.2 g goal
      obtain ⟨run,turn,_⟩ := prior on
      obtain ⟨eq,_,_,same,_,_⟩ := live_goal goal on r
      refine ⟨by simp [post,live,ok.1.1.1],by simp [free],?_⟩
      intro u hu
      rw [eq] at hu
      obtain rfl := Option.some.inj hu
      refine ⟨by simpa [post,live] using rev,fun h => ⟨?_,?_,settle_room g _ _ on h⟩⟩
      · simpa [post,live] using run
      · simpa [post,live] using same.trans turn
  · cases live : active s.localState with
    | false =>
      rw [(inactive live r false).1,(inactive live r false).2.2]
      exact Lifetime.preserve _ _ (.other r) ok.1.2
    | true =>
      obtain ⟨g,goal,on⟩ : ∃ g, s.localState.goal = some g ∧ g.status = .active := by
        cases h : s.localState.goal <;> simp [active,h] at live ⊢; exact live
      have bal := Lifetime.preserve _ _ (.goal r) ok.1.2
      simp only [post,live,↓reduceIte,used,goal,Option.map_some,Option.getD_some,
        Lifetime.current,Goal.settle,on,ne_eq,not_true_eq_false] at bal ⊢
      exact bal

-- Composition interface for the owner. One original physical receipt,
-- no accepted turn key. No raw goal reply, replacement, or dispatch.
@[coder_level 3] theorem effect (ok : Ready i s) (r : Receipt) :
    Effect i s (post s r) [r] [] (other s r) := by
  obtain ⟨book,ret,ord,_⟩ := ledger s r
  exact ⟨ready ok r,(identity s r).2.2.1,book,Nat.le_of_eq ret.symm,ord,by simp,by simp⟩

@[coder_level 3] theorem missing (ok : Ready i s) (goal : s.localState.goal = some g)
    (on : g.status = .active) (r : Receipt) (gap : r.amount = none) (prior : Bool) :
    let t := post s r
    t.localState.goal = some {g with status := if g.budget.isSome then .usageLimited else .active} ∧
    estimated prior s r = true ∧ t.meter.bill.complete = false := by
  intro t
  have space := ((ok.1.1.2.2 g goal).2 on).2.2
  cases b : g.budget with
  | none => simp [t,post,active,goal,on,estimated,Goal.settle,b,gap,Lifetime.step,Accounting.record,Receipt.call]
  | some n =>
    have below := space n (by simp [b])
    simp [t,post,active,goal,on,estimated,Goal.settle,b,gap,Nat.not_le_of_lt below,
      Lifetime.step,Accounting.record,Receipt.call]

@[coder_level 3] theorem no_price (s : Joint) (r : Receipt) (gap : r.charge = none) :
    let t := post s r
    t.meter.bill.cost = s.meter.bill.cost ∧ t.meter.bill.priced = false ∧
    (∀ cap, AccountedGoal.allowed t.meter (some cap) = false) ∧
    AccountedGoal.allowed t.meter none = true := by
  intro t
  have book : t.meter.bill = Accounting.record s.meter.bill r.call := (ledger s r).1
  simp [AccountedGoal.allowed,book,Accounting.record,Receipt.call,gap,Accounting.publish,
    Spending.policy,Spending.rules,Spending.Pattern.test]

-- Rich settlement evidence. Usability is about summary text, not cost,
-- token completeness, or the success of the eventual transcript write.
@[coder_level 1] inductive Result where
  | unsent | rejected | uncertain
  | response (r : Receipt) (usable : Bool)

@[coder_level 1] def debit : Result → Option Receipt
  | .unsent | .rejected => none
  | .uncertain => some absent
  | .response r _ => some r

@[coder_level 1] def part : Result → Compaction.Part
  | .unsent => Billing.failure .unsent
  | .rejected => Billing.failure .rejected
  | .uncertain => Billing.failure .uncertain
  | .response r usable => .reply r.charge usable

@[coder_level 3] def settle (s : Joint) (a : Result) :=
  match debit a with | none => s | some r => post s r

@[coder_level 3] theorem bridge (ok : Ready i s) (a : Result) :
    Effect i s (settle s a) (debit a).toList [] ((debit a).map (other s) |>.getD 0) ∧
    key (settle s a).localState = key s.localState ∧
    (∀ k, Retired (settle s a).localState k ↔ Retired s.localState k) := by
  unfold settle
  cases debit a with
  | none => exact ⟨MultiWindow.idle_effect ok,rfl,fun _ => Iff.rfl⟩
  | some r => exact ⟨effect ok r,(identity s r).1,(identity s r).2.2.2.2⟩

@[coder_level 3] theorem rejected_text (s : Joint) (r : Receipt) :
    settle s (.response r false) = settle s (.response r true) ∧
    (settle s (.response r false)).meter.bill = Accounting.record s.meter.bill r.call ∧
    settle s .unsent = s ∧ settle s .rejected = s :=
  ⟨rfl,(ledger s r).1,rfl,rfl⟩

-- Compaction.Meter here represents all model calls in matching integer
-- units, not a summary-only economics batch. No equality of raw vs
-- rounded/protected costs: the latter can exceed the former.
@[coder_invariant, coder_level 3] def Linked (m : Compaction.Meter) (s : Joint) : Prop :=
  m.calls = s.meter.bill.calls ∧ m.known = s.meter.bill.priced ∧
  m.subtotal ≤ s.meter.bill.cost + s.meter.bill.extra

variable {m : Compaction.Meter} {cap : Option Nat}

@[coder_level 3] theorem linked_post (link : Linked m s) (r : Receipt) :
    Linked (Compaction.account m r.charge .summary) (post s r) := by
  obtain ⟨calls,known,bound⟩ := link
  obtain ⟨_,_,_,next,_,price,floor⟩ := ledger s r
  refine ⟨by simp [Compaction.account,calls,next],by simp [Compaction.account,known,price],?_⟩
  change m.subtotal + r.charge.getD 0 ≤ _
  exact Nat.le_trans (Nat.add_le_add bound (Nat.le_max_left _ _)) floor

@[coder_level 3] theorem admission (link : Linked m s) (pass : AccountedGoal.allowed s.meter cap) :
    Spending.policy cap m.spent = .allow := by
  simp only [AccountedGoal.allowed,decide_eq_true_eq,Spending.allowed_iff] at pass ⊢
  intro limit mem
  obtain ⟨n,price,below⟩ := pass limit mem
  simp [Accounting.publish,Option.mem_def] at price
  exact ⟨m.subtotal,by simp [Compaction.Meter.spent,link.2.1,price.1],
    Nat.lt_of_le_of_lt link.2.2 (price.2.symm ▸ below)⟩

-- Admission belongs before submission; a debt already owed is never
-- discarded because a later gate is closed. One transport result here.
@[coder_level 3] theorem compaction (link : Linked m s) (pass : AccountedGoal.allowed s.meter cap)
    (a : Result) :
    let b := Compaction.step cap {meter := m} (part a)
    Linked b.meter (settle s a) ∧ b.meter.turns = m.turns ∧ b.meter.context = m.context ∧
    b.meter.calls = m.calls + (debit a).toList.length ∧
    b.usable = (match a with | .response _ usable => usable | _ => false) := by
  have gate := admission link pass
  cases a with
  | unsent | rejected =>
    simp [Compaction.step,part,Billing.failure,gate,debit,settle,link]
  | uncertain =>
    simp only [Compaction.step,part,Billing.failure,gate,ne_eq,not_true_eq_false,Bool.true_eq_false,
      or_self,↓reduceIte]
    exact ⟨linked_post link absent,rfl,rfl,rfl,trivial⟩
  | response r usable =>
    simp only [Compaction.step,part,gate,ne_eq,not_true_eq_false,Bool.true_eq_false,or_self,↓reduceIte]
    exact ⟨linked_post link r,rfl,rfl,rfl,trivial⟩

-- Partial correspondence, not a total coercion. Billing.reported requires
-- BOTH a supplied numeric charge and justified reads (not estimated zero).
@[coder_level 1] def Represents : Result → Billing.Outcome → Prop
  | .unsent, .unsent | .rejected, .rejected | .uncertain, .uncertain => True
  | .response r _, .reported n reads =>
      r.charge = some n ∧ r.cacheMeasured = true ∧ r.call.cached = reads
  | _, _ => False

@[coder_level 1] theorem represents_iff (r : Receipt) (usable : Bool) :
    (∃ o, Represents (.response r usable) o) ↔ r.charge.isSome ∧ r.cacheMeasured := by
  constructor
  · rintro ⟨o,h⟩
    cases o with
    | reported n reads => exact ⟨Option.isSome_iff_exists.mpr ⟨_,h.1⟩,h.2.1⟩
    | _ => cases h
  · rintro ⟨yes,reads⟩
    obtain ⟨n,eq⟩ := Option.isSome_iff_exists.mp yes
    exact ⟨.reported n r.call.cached,eq,reads,rfl⟩

-- No extra debit on retries: select the durable outcome, not the count
-- of transport visits. Joint starts BEFORE this summary's one debit.
@[coder_level 3] theorem attempts (link : Linked m s) (stamp : SummaryAttempts.Stamp)
    (fuel : Nat) (rs : List SummaryAttempts.Response) (cut : SummaryAttempts.Cut)
    (a : Result) (matchesDurable : Represents a (SummaryAttempts.durable cut
      (SummaryAttempts.run stamp 0 fuel rs).final)) :
    let f := SummaryAttempts.run stamp 0 fuel rs
    let d := SummaryAttempts.reopen (SummaryAttempts.interrupt (SummaryAttempts.reserve m stamp) f.final cut)
    SummaryAttempts.Ordered stamp 0 fuel f ∧
    SummaryAttempts.Accounted m stamp (SummaryAttempts.durable cut f.final) d ∧
    Linked d.meter (settle s a) := by
  intro f d
  refine ⟨SummaryAttempts.ordered ..,?_,?_⟩
  · unfold d; rw [SummaryAttempts.normalize]; exact SummaryAttempts.accounted ..
  · unfold d; rw [SummaryAttempts.normalize]
    change Represents a (SummaryAttempts.durable cut f.final) at matchesDurable
    generalize SummaryAttempts.durable cut f.final = o at *
    cases a <;> cases o <;> try cases matchesDurable
    all_goals try first | exact link | exact linked_post link absent
    rename_i r usable cost reads charge _
    change Linked (Compaction.account m (some cost) .summary) (post s r)
    rw [← charge]; exact linked_post link r

-- Reopening an already-debited receipt must not bill it again. Only an
-- outstanding intent supplies the missing usage call, before parking.
@[coder_level 3] def onOpen (s : Joint) (d : SummaryAttempts.Disk) :=
  MultiWindow.step (if d.pending.isSome then post s absent else s) (.boundary .reopen none)

@[coder_level 3] theorem open_effect (ok : Ready i s) (d : SummaryAttempts.Disk) :
    Effect i s (onOpen s d) (if d.pending.isSome then [absent] else []) [] 0 ∧
    key (onOpen s d).localState = key s.localState ∧ active (onOpen s d).localState = false := by
  let u := if d.pending.isSome then post s absent else s
  have first : Effect i s u (if d.pending.isSome then [absent] else []) [] 0 := by
    unfold u; split
    · have h := effect ok absent
      have zero : other s absent = 0 := by cases e : active s.localState <;> simp [other,e,absent,Receipt.amount,Receipt.sample]
      rw [zero] at h; exact h
    · exact MultiWindow.idle_effect ok
  have same : key u.localState = key s.localState := by
    unfold u; split
    · exact (identity s absent).1
    · rfl
  have parkedEq : (onOpen s d).localState = (park u.localState false).2 := rfl
  refine ⟨?_,?_,?_⟩
  · have h := MultiWindow.join first (MultiWindow.single first.1 (.boundary .reopen none))
    simpa only [onOpen,u,MultiWindow.receipts,MultiWindow.keys,MultiWindow.otherUnits,List.append_nil,
      Nat.add_zero] using h
  · rw [parkedEq,← same]; simp [park,first.1.2,key]
  · rw [parkedEq]; exact parked first.1.2 false

@[coder_level 3] theorem open_goal (ok : Ready i s) (goal : s.localState.goal = some g)
    (d : SummaryAttempts.Disk) (prior : Bool) :
    let y := SummaryGoal.recover ⟨d,g,prior⟩
    (onOpen s d).localState.goal = some y.goal ∧
    (if d.pending.isSome then estimated prior s absent else prior) = y.estimated := by
  intro y
  have free := ok.2
  have eq : (onOpen s d).localState =
      (park (if d.pending.isSome then post s absent else s).localState false).2 := rfl
  rw [eq]
  cases pending : d.pending <;> cases status : g.status <;>
    simp [y,SummaryGoal.recover,pending,post,park,active,goal,status,free,estimated,absent,
      Receipt.amount,Receipt.sample,Receipt.cacheMeasured]

@[coder_level 3] theorem outstanding (ok : Ready i s) (link : Linked m s)
    (goal : s.localState.goal = some g) (stamp : SummaryAttempts.Stamp) (prior : Bool) :
    let d := SummaryAttempts.reserve m stamp
    let t := onOpen s d
    let y := SummaryGoal.recover ⟨d,g,prior⟩
    SummaryGoal.Reconciled m stamp g prior y ∧ t.localState.goal = some y.goal ∧
    Linked y.disk.meter t ∧ Effect i s t [absent] [] 0 ∧
    t.meter.bill.complete = false ∧ t.meter.bill.priced = false := by
  intro d t y
  have meter : t.meter = (post s absent).meter := rfl
  have corr := linked_post link absent
  have flags := ledger s absent
  refine ⟨SummaryGoal.reconcile ..,(open_goal ok goal d prior).1,?_,?_,?_,?_⟩
  · exact corr
  · exact (open_effect ok d).1
  · rw [meter,flags.2.2.2.2.1]; simp [absent,Receipt.amount,Receipt.sample]
  · rw [meter,flags.2.2.2.2.2.1]; simp [absent]

@[coder_level 3] theorem reopened (ok : Ready i s) (d : SummaryAttempts.Disk) :
    onOpen (onOpen s d) (SummaryAttempts.reopen d) = onOpen s d := by
  let t := onOpen s d
  have free : t.localState.pending = false := (open_effect ok d).1.1.2
  have off : active t.localState = false := (open_effect ok d).2.2
  have parkedGoal : t.localState.goal.map Goal.reopen = t.localState.goal := by
    cases h : t.localState.goal with
    | none => rfl
    | some g => simp [active,h] at off; simp [Goal.reopen,off]
  change onOpen t (SummaryAttempts.reopen d) = t
  unfold onOpen
  rw [(SummaryAttempts.closed d).1]
  change Joint.mk (park t.localState false).2 t.meter = t
  have eq : (park t.localState false).2 = t.localState := by
    rw [park,ite_eq_right (by simp [free])]
    simp only [Bool.false_and,Bool.false_eq_true,↓reduceIte,parkedGoal]
  rw [eq]

-- An active summary is neither an ordinary outside-goal proposal nor an
-- accepted main reply. In particular, its cost is not gated a second time.
@[coder_level 3] theorem not_main (ok : Ready i s) (on : active s.localState)
    (r : Receipt) (k : Key) (cap : Option Nat) :
    AccountedGoal.result s ⟨cap,.reply ⟨k,r⟩⟩ = .stale ∧
    MultiWindow.step s (.ordinary cap r) = s ∧ (post s r).meter.bill.calls = s.meter.bill.calls + 1 := by
  exact ⟨by simp [AccountedGoal.result,AccountedGoal.authorize,Lifecycle.apply,receive,ok.2],
    (MultiWindow.no_ordinary_bypass on cap r).1,(ledger s r).2.2.2.1⟩

namespace Demo

-- Unit tests use symbolic external charges. No inference that a priced
-- response has a complete measurement or that a quote is the chosen cost.
@[coder_level 0] def sample (out price : Option Nat) : Receipt :=
  ⟨some ⟨10,3,0,0⟩,out,price,.complete,none,true⟩

@[coder_level 1] def launch (budget : Option Nat) :=
  MultiWindow.step (AccountedGoal.start 17)
    (.boundary (.command (.replace ⟨9,8⟩ budget .plain) {}) none)

@[coder_level 1] def live := launch (some 10)
@[coder_level 1] def paused := MultiWindow.step live (.boundary (.command .pause {}) none)

@[coder_level 3] theorem valid (b : Option Nat) : Ready 17 (launch b) :=
  (MultiWindow.single (MultiWindow.initial 17)
    (.boundary (.command (.replace ⟨9,8⟩ b .plain) {}) none)).1

-- Identical Billing evidence, even identical usability, does not determine
-- the goal debit, terminal status or token completeness.
@[coder_level 3] theorem indistinguishable (cost : Nat) :
    let good := sample (some 2) (some cost)
    let gap := sample none (some cost)
    let a := settle live (.response good true)
    let b := settle live (.response gap true)
    Represents (.response good true) (.reported cost 3) ∧
    Represents (.response gap true) (.reported cost 3) ∧
    a.localState.goal = some ⟨9,.active,some 10,9,1⟩ ∧
    b.localState.goal = some ⟨9,.usageLimited,some 10,0,1⟩ ∧
    a.meter.bill.complete = true ∧ b.meter.bill.complete = false ∧
    a.meter.bill.priced = true ∧ b.meter.bill.priced = true ∧
    (post live (sample (some 3) (some cost))).localState.goal = some ⟨9,.budgetLimited,some 10,10,1⟩ := by
  exact ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

@[coder_level 3] theorem no_encoding (cost : Nat) :
    let unpriced := sample (some 2) none
    let noReads := {sample (some 2) (some cost) with readsMeasured := false}
    (¬ ∃ o, Represents (.response unpriced true) o) ∧
    (¬ ∃ o, Represents (.response noReads false) o) ∧
    (post live unpriced).meter.bill.complete = true ∧
    (post live unpriced).meter.bill.priced = false ∧
    (post live unpriced).localState.goal = some ⟨9,.active,some 10,9,1⟩ ∧
    noReads.amount = some 12 ∧ estimated false live noReads = true ∧
    (post live noReads).localState.goal = some ⟨9,.budgetLimited,some 10,12,1⟩ := by
  intro unpriced noReads
  rw [represents_iff,represents_iff]
  exact ⟨fun h => Bool.false_ne_true h.1,fun h => Bool.false_ne_true h.2,rfl,rfl,rfl,rfl,rfl,rfl⟩

@[coder_level 3] theorem parked (price : Option Nat) :
    let t := post paused (sample (some 2) price)
    let d := SummaryAttempts.reserve SummaryAttempts.initial SummaryAttempts.sample
    t.localState = paused.localState ∧ t.meter.ordinary = 9 ∧ t.meter.bill.calls = 1 ∧
    estimated false paused absent = false ∧
    (onOpen live d).localState.goal = some ⟨9,.usageLimited,some 10,0,1⟩ ∧
    (onOpen paused d).localState.goal = some ⟨9,.paused,some 10,0,1⟩ ∧
    (post (launch none) absent).localState.goal = some ⟨9,.active,none,0,1⟩ ∧
    (onOpen (launch none) d).localState.goal = some ⟨9,.paused,none,0,1⟩ := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- A larger supplied quote protects the monetary gate. The raw summary
-- subtotal alone cannot certify admission, even from aligned empty books.
@[coder_level 3] theorem quote_gap (cost quote : Nat) (larger : cost < quote) :
    let r := {sample (some 2) (some cost) with quote := some quote}
    let m : Compaction.Meter := ⟨0,0,none,0,true⟩
    Linked m live ∧ Spending.policy (some quote) (Compaction.account m r.charge .summary).spent = .allow ∧
    AccountedGoal.allowed (post live r).meter (some quote) = false := by
  intro r m
  refine ⟨⟨rfl,rfl,Nat.le_refl _⟩,?_,?_⟩
  · change Spending.policy (some quote) (some (0 + cost)) = .allow
    simp [Spending.priced,larger]
  · have floor := (ledger live r).2.2.2.2.2.2
    have lower : quote ≤ (post live r).meter.bill.cost + (post live r).meter.bill.extra := by
      exact Nat.le_trans (Nat.le_trans (Nat.le_max_right _ quote) (Nat.le_add_left _ _)) floor
    apply Bool.eq_false_iff.mpr
    intro allowed
    simp only [AccountedGoal.allowed,decide_eq_true_eq,Spending.allowed_iff] at allowed
    obtain ⟨n,price,below⟩ := allowed quote rfl
    simp [Accounting.publish,Option.mem_def] at price
    exact Nat.not_lt_of_ge lower (price.2.symm ▸ below)

-- Ready is substantive. Posting a gap between a main dispatch and its
-- reply can leave a pending key on a stopped goal (invalid Lifecycle).
@[coder_level 3] theorem pending_conflict :
    let ask : AccountedGoal.Proposal := ⟨none,.dispatch true⟩
    let held := AccountedGoal.advance live ask
    AccountedGoal.result live ask = .sent ∧ AccountedGoal.Valid 17 held ∧
    ¬ AccountedGoal.Valid 17 (post held absent) := by
  intro ask held
  have ok : Ready 17 live := valid (some 10)
  refine ⟨rfl,AccountedGoal.preserve ok.1 ask,?_⟩
  intro bad
  have pending : (post held absent).localState.pending = true := rfl
  have off : active (post held absent).localState = false := rfl
  exact Bool.false_ne_true (off.symm.trans (bad.1.2.1 pending).1)

-- The live post is NOT an idempotent stamping service. It requires a
-- fresh call; only onOpen with the already-repaired disk stutters.
@[coder_level 2] theorem duplicate (s : Joint) (r : Receipt) :
    (post (post s r) r).meter.bill.calls = s.meter.bill.calls + 2 := by
  rw [(ledger (post s r) r).2.2.2.1,(ledger s r).2.2.2.1]

end Demo
end Coder.System.SummaryCut
