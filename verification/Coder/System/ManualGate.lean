import Coder.System.Levels
import Coder.System.SummaryGuard
import Coder.Sigil.Manual

/-! One safe nonempty plan, checked before its first new intent. The host, not
model text, supplies the site. A parked command and a stopped foreground call
are distinct even if both carry the same inactive goal. Receipts are normalized;
charge and quote are supplied ledger amounts, never prices inferred from tokens. -/
namespace Coder.System.ManualGate
open AccountedGoal (Joint)
open Session (Receipt)
open SigilCompaction (Context Trigger preflight eligible)
open SummarySequence (Request accepts)
open SummaryCut (Result debit post settle absent Linked)
open MultiWindow (Ready Effect)

@[coder_level 0] inductive Site where
  | idle | pursuit | ended
  deriving DecidableEq

@[coder_level 1] structure Plan where
  ctx : Context
  unresolved : Billing.Unresolved
  first : Nat
  rest : List Nat := []

@[coder_level 1] structure Frame where
  state : Joint
  meter : Compaction.Meter
  estimated : Bool

@[coder_invariant, coder_level 3] def Valid (i : Nat) (x : Frame) : Prop :=
  Ready i x.state ∧ Linked x.meter x.state

-- q.checks includes caller binding, control and per-part output headroom.
-- Use the protected session total, not the compaction subtotal.
@[coder_level 3] def gate (site : Site) (why : Trigger) (p : Plan) (x : Frame) (q : Request) : Bool :=
  preflight p.ctx why p.unresolved (p.first :: p.rest) &&
  match site with
  | .idle => !Lifecycle.active x.state.localState && q.checks && AccountedGoal.allowed x.state.meter q.cap
  | .pursuit => why != .manual && accepts x.state q
  | .ended => false

variable {i : Nat} {x : Frame} {site : Site} {why : Trigger} {p : Plan} {q : Request}

@[coder_level 3] theorem caller : gate site .manual p x q = true ↔
    site = .idle ∧ Lifecycle.active x.state.localState = false ∧ q.checks = true ∧
    AccountedGoal.allowed x.state.meter q.cap = true := by
  cases site <;> simp [gate,preflight,eligible,and_assoc]

@[coder_level 3] theorem pursuit (auto : why ≠ .manual) :
    gate .pursuit why p x q = true ↔
      preflight p.ctx why p.unresolved (p.first :: p.rest) = true ∧ accepts x.state q = true := by
  simp [gate,auto]

@[coder_level 3] theorem parked_auto (off : Lifecycle.active x.state.localState = false) :
    gate .idle .automatic p x q = true ↔
      preflight p.ctx .automatic p.unresolved (p.first :: p.rest) = true ∧
      q.checks = true ∧ AccountedGoal.allowed x.state.meter q.cap = true := by
  simp [gate,off]

@[coder_level 3] theorem pending (ctx : Context) (hash id : Nat)
    (off : Lifecycle.active x.state.localState = false) :
    let fresh := q.checks && AccountedGoal.allowed x.state.meter q.cap
    let one : Plan := ⟨ctx,[(hash,id)],hash,[]⟩
    gate .idle .manual one x q = SigilManual.allowed true fresh hash id ∧
    gate .idle .automatic one x q = SigilManual.allowed false fresh hash id ∧
    gate .idle .overflow one x q = false := by
  intro fresh one
  have h : SigilManual.allowed true fresh hash id = fresh := by
    cases fresh <;> simp [SigilManual.allowed,preflight,eligible]
  have n : SigilManual.allowed false fresh hash id = false := by
    simp [Bool.eq_false_iff,SigilManual.only_caller]
  rw [h,n]
  simp [gate,one,preflight,eligible,off,fresh,Billing.automatic]

@[coder_level 3] theorem block_suffix (ctx : Context) (u : Billing.Unresolved) (hash id head : Nat)
    (tail : List Nat) (hit : hash ∈ tail) (auto : why ≠ .manual) :
    gate site why ⟨ctx,(hash,id)::u,head,tail⟩ x q = false := by
  have stop := SigilCompaction.no_automatic_rebill ctx why u hash id (head :: tail)
    (List.mem_cons_of_mem _ hit) auto
  simp [gate,stop]

@[coder_level 3] theorem protected_gate (pass : gate site why p x q = true) :
    q.checks = true ∧ AccountedGoal.allowed x.state.meter q.cap = true := by
  cases site <;> simp [gate,accepts] at pass <;> grind

-- A veto is not a submitted rejection. The optional result tracks this distinction.
@[coder_level 3] def run (site : Site) (why : Trigger) (p : Plan) (x : Frame) (q : Request)
    (a : Result) : Option Result × Frame :=
  if gate site why p x q then
    let b := Compaction.step q.cap {meter := x.meter} (SummaryCut.part a)
    let est := match debit a with
      | none => x.estimated
      | some r => SummaryCut.estimated x.estimated x.state r
    (some a,⟨settle x.state a,b.meter,est⟩)
  else (none,x)

@[coder_level 3] theorem veto (no : gate site why p x q = false) (a : Result) :
    run site why p x q a = (none,x) := by simp [run,no]

@[coder_level 3] theorem foreground_stop (p : Plan) (x : Frame) (q : Request) (a : Result) (why : Trigger) :
    run .ended why p x q a = (none,x) := by apply veto; simp [gate]

@[coder_level 3] theorem submitted (ok : Valid i x) (pass : gate site why p x q = true) (a : Result) :
    let y := run site why p x q a
    y.1 = some a ∧ Valid i y.2 ∧
    Effect i x.state y.2.state (debit a).toList []
      (((debit a).map (SummaryCut.other x.state)).getD 0) ∧
    y.2.meter.turns = x.meter.turns ∧ y.2.meter.context = x.meter.context ∧
    y.2.meter.calls = x.meter.calls + (debit a).toList.length ∧
    (Compaction.step q.cap {meter := x.meter} (SummaryCut.part a)).usable = SummaryBatch.usable a := by
  have effect := (SummaryCut.bridge ok.1 a).1
  obtain ⟨link,turns,context,calls,text⟩ := SummaryCut.compaction ok.2 (protected_gate pass).2 a
  simp only [run,pass,↓reduceIte]
  exact ⟨trivial,⟨effect.1,link⟩,effect,turns,context,calls,by cases a <;> exact text⟩

@[coder_level 3] theorem preserve (ok : Valid i x) (site : Site) (why : Trigger) (p : Plan)
    (q : Request) (a : Result) : Valid i (run site why p x q a).2 := by
  cases h : gate site why p x q with
  | false => rw [veto h]; exact ok
  | true => exact (submitted ok h a).2.1

-- Includes no objective, paused, and already limited histories. Neither
-- a paid refusal nor provider-suggested completion can edit that local state.
@[coder_level 3] theorem outside (ok : Valid i x) (pass : gate .idle why p x q = true)
    (r : Receipt) (usable : Bool) :
    let y := (run .idle why p x q (.response r usable)).2
    y.state.localState = x.state.localState ∧ y.estimated = x.estimated ∧
    Effect i x.state y.state [r] [] (r.amount.getD 0) ∧
    y.state.meter.bill = Accounting.record x.state.meter.bill r.call ∧
    y.meter.calls = x.meter.calls + 1 ∧ y.meter.turns = x.meter.turns ∧
    y.meter.context = x.meter.context := by
  have off : Lifecycle.active x.state.localState = false := by simp [gate] at pass; grind
  obtain ⟨_,_,effect,turns,context,calls,_⟩ := submitted ok pass (.response r usable)
  obtain ⟨same,est,_⟩ := SummaryCut.inactive off r x.estimated
  simp only [SummaryCut.debit,Option.toList,Option.map,Option.getD,SummaryCut.other,off,
    Bool.false_eq_true,↓reduceIte] at effect
  intro y
  exact ⟨by simp only [y,run,pass,↓reduceIte]; exact same,
    by simp only [y,run,pass,↓reduceIte]; exact est,effect,effect.2.2.1,calls,turns,context⟩

@[coder_level 3] theorem partial_usage (ok : Valid i x) (pass : gate .idle .manual p x q = true)
    (r : Receipt) (counts : Pricing.Counts) (sample : r.sample = some counts)
    (missing : r.output = none) (known : r.charge.isSome = true) (usable : Bool) :
    let y := (run .idle .manual p x q (.response r usable)).2
    y.state.localState = x.state.localState ∧ y.estimated = x.estimated ∧
    y.state.meter.bill.complete = false ∧ y.state.meter.bill.priced = x.state.meter.bill.priced ∧
    y.state.meter.bill.cached = x.state.meter.bill.cached + counts.cached := by
  intro y
  obtain ⟨same,est,_,bill,_⟩ := outside ok pass r usable
  obtain ⟨none,cached⟩ := r.missing_output counts sample missing
  refine ⟨same,est,?_⟩
  unfold y
  rw [bill]
  simp only [Accounting.record,cached]
  simp [Receipt.call,known,none]

-- A failed text decoder stops this batch, not the already posted receipt.
@[coder_level 3] theorem live_refusal (ok : Valid i x) (pass : gate .pursuit .automatic p x q = true)
    {g : Goal.State} (owner : x.state.localState.goal = some g) {limit : Nat}
    (cap : g.budget = some limit) (r : Receipt) (full : limit ≤ g.used + r.amount.getD 0)
    (tail : List (Request × Result)) (j : MultiWindow.Job) :
    let y := (run .pursuit .automatic p x q (.response r false)).2
    (SummaryBatch.plan x.state ((q,.response r false)::tail)).flatMap SummarySequence.Block.billed = [r] ∧
    Effect i x.state y.state [r] [] 0 ∧
    y.state.localState.goal.map Goal.State.status = some .budgetLimited ∧
    SummaryGuard.check false x.state y.state j = ⟨false,false,false⟩ ∧
    SummaryGuard.check true x.state y.state j = ⟨true,true,false⟩ ∧
    MultiWindow.receipts y.state (.turn j) = [] := by
  intro y
  have accepted := ((pursuit (by decide : Trigger.automatic ≠ .manual)).mp pass).2
  have on := (SummarySequence.authorized (s := x.state) (q := q) (a := .response r false) accepted).2.1
  have active : g.status = .active := by simpa [Lifecycle.active,owner] using on
  have eq : y.state = post x.state r := by simp only [y,run,pass,↓reduceIte]; rfl
  have status : y.state.localState.goal.map Goal.State.status = some .budgetLimited := by
    rw [eq,(SummaryCut.live_goal owner active r).1]
    simp [Goal.settle,active,cap,full]
  have off : Lifecycle.active y.state.localState = false := by
    cases h : y.state.localState.goal <;> simp [h,Lifecycle.active] at status ⊢
    simp [status]
  obtain ⟨native,graph,_,none,_⟩ := SummaryGuard.revoked on off j
  have effect := (submitted ok pass (.response r false)).2.2.1
  refine ⟨(SummaryBatch.failed accepted (a := .response r false) rfl tail).2.2,?_,status,native,graph,none⟩
  simpa [SummaryCut.debit,SummaryCut.other,on] using effect

-- A clean reopen carries no summary debt. Compare with an orphan *before*
-- allowing another reservation; a saved Active status alone is not a grant.
@[coder_level 3] theorem clean_open (ok : Valid i x) (d : SummaryAttempts.Disk)
    (clear : d.pending = none) {g : Goal.State} (owner : x.state.localState.goal = some g) :
    let t := SummaryCut.onOpen x.state d
    t.localState.goal = some (Goal.reopen g) ∧ Lifecycle.active t.localState = false ∧
    Effect i x.state t [] [] 0 ∧ t.meter.bill = x.state.meter.bill := by
  obtain ⟨eff,_,off⟩ := SummaryCut.open_effect ok.1 d
  have goal := (SummaryCut.open_goal ok.1 owner d x.estimated).1
  simp only [clear,Option.isSome_none,Bool.false_eq_true,↓reduceIte] at eff
  exact ⟨by simpa [SummaryGoal.recover,clear] using goal,off,eff,eff.2.2.1⟩

@[coder_level 3] def orphan (x : Frame) (stamp : SummaryAttempts.Stamp) : Frame :=
  let d := SummaryAttempts.reserve x.meter stamp
  ⟨SummaryCut.onOpen x.state d,(SummaryAttempts.reopen d).meter,
    SummaryCut.estimated x.estimated x.state absent⟩

@[coder_level 3] theorem recover (ok : Valid i x) {g : Goal.State}
    (owner : x.state.localState.goal = some g) (stamp : SummaryAttempts.Stamp) :
    let d := SummaryAttempts.reserve x.meter stamp
    let y := SummaryGoal.recover ⟨d,g,x.estimated⟩
    let t := orphan x stamp
    Valid i t ∧ Lifecycle.active t.state.localState = false ∧
    SummaryGoal.Reconciled x.meter stamp g x.estimated y ∧
    t.state.localState.goal = some y.goal ∧ t.estimated = y.estimated ∧
    Effect i x.state t.state [absent] [] 0 ∧ t.state.meter.bill.complete = false ∧
    t.state.meter.bill.priced = false ∧
    SummaryCut.onOpen t.state (SummaryAttempts.reopen d) = t.state := by
  intro d y t
  obtain ⟨matched,goal,link,eff,missing,unpriced⟩ :=
    SummaryCut.outstanding ok.1 ok.2 owner stamp x.estimated
  exact ⟨⟨eff.1,link⟩,(SummaryCut.open_effect ok.1 d).2.2,matched,goal,
    (SummaryCut.open_goal ok.1 owner d x.estimated).2,eff,missing,unpriced,
    SummaryCut.reopened ok.1 d⟩

-- The first entry is the lost, previously reserved part. The second is
-- one distinct authorized submission; no equality of remote payment is assumed.
@[coder_level 3] theorem retry (ok : Valid i x) {g : Goal.State}
    (owner : x.state.localState.goal = some g) (stamp : SummaryAttempts.Stamp)
    (ctx : Context) (limit : Nat) (r : Receipt) (usable : Bool) :
    let t := orphan x stamp
    let one : Plan := ⟨ctx,[(stamp.prompt,stamp.id)],stamp.prompt,[]⟩
    let q : Request := ⟨none,true⟩
    let y := (run .idle .manual one t q (.response r usable)).2
    gate .idle .manual one t ⟨some limit,true⟩ = false ∧
    gate .idle .automatic one t q = false ∧ gate .idle .manual one t q = true ∧
    y.state.localState = t.state.localState ∧ y.estimated = t.estimated ∧
    Effect i x.state y.state [absent,r] [] (r.amount.getD 0) ∧
    y.state.meter.bill.complete = false ∧ y.state.meter.bill.priced = false ∧
    y.meter.calls = x.meter.calls + 2 ∧ y.meter.turns = x.meter.turns ∧
    y.meter.context = x.meter.context := by
  intro t one q y
  obtain ⟨valid,off,_,_,_,first,bad,unknown,_⟩ := recover ok owner stamp
  have no : AccountedGoal.allowed t.state.meter (some limit) = false := by
    change t.state.meter.bill.priced = false at unknown
    unfold AccountedGoal.allowed
    rw [unknown]
    rfl
  have pass : gate .idle .manual one t q = true := caller.mpr ⟨rfl,off,rfl,rfl⟩
  obtain ⟨same,est,second,bill,calls,turns,context⟩ := outside valid pass r usable
  have both : Effect i x.state y.state [absent,r] [] (r.amount.getD 0) := by
    simpa only [List.cons_append,List.nil_append,Nat.zero_add] using MultiWindow.join first second
  have cost : y.state.meter.bill.complete = false ∧ y.state.meter.bill.priced = false := by
    change y.state.meter.bill = Accounting.record t.state.meter.bill r.call at bill
    change t.state.meter.bill.complete = false at bad
    change t.state.meter.bill.priced = false at unknown
    simp [bill,Accounting.record,bad,unknown]
  refine ⟨?_,?_,pass,same,est,both,cost.1,cost.2,calls,turns,context⟩
  · simp [gate,no]
  · simp [gate,one,preflight,Billing.automatic]

@[coder_level 3] theorem no_debit (ok : Valid i x) (pass : gate site why p x q = true)
    (a : Result) (free : debit a = none) : run site why p x q a = (some a,x) := by
  have allow := SummaryCut.admission ok.2 (protected_gate pass).2
  cases a <;> simp [debit] at free <;>
    simp [run,pass,settle,debit,Compaction.step,SummaryCut.part,Billing.failure,allow]

-- Even an explicit manual retry cannot use just the smaller raw subtotal.
@[coder_level 3] theorem protected_stop (pass : gate site why p x q = true)
    (r : Receipt) (usable : Bool) (limit : Nat)
    (high : limit ≤ x.state.meter.bill.cost + x.state.meter.bill.extra + r.quote.getD 0)
    (next : Plan) :
    let y := (run site why p x q (.response r usable)).2
    gate .idle .manual next y ⟨some limit,true⟩ = false := by
  intro y
  have eq : y.state = post x.state r := by simp only [y,run,pass,↓reduceIte]; rfl
  have floor := (SummaryCut.ledger x.state r).2.2.2.2.2.2
  have h : limit ≤ (post x.state r).meter.bill.cost + (post x.state r).meter.bill.extra :=
    Nat.le_trans (Nat.le_trans high (Nat.add_le_add_left (Nat.le_max_right _ _) _)) floor
  apply Bool.eq_false_iff.mpr
  intro yes
  have permit := (protected_gate yes).2
  rw [eq] at permit
  simp only [AccountedGoal.allowed,decide_eq_true_eq,Spending.allowed_iff] at permit
  obtain ⟨n,price,below⟩ := permit limit rfl
  simp [Accounting.publish,Option.mem_def] at price
  exact (Nat.not_lt_of_le h) (price.2.symm ▸ below)

-- Local synthetic controls, unrelated to any external observations. The
-- proposed completion is deliberately hostile: a summary is progress only.
namespace Control
@[coder_level 1] def sample (status : Option Goal.Status) : Frame :=
  let goal := status.map fun v => ({objective := 7,status := v,budget := some 8} : Goal.State)
  ⟨{localState := {owner := 1,goal,revision := 1,run := 1}},⟨0,0,some 11,0,true⟩,false⟩

@[coder_level 0] def paid : Receipt := ⟨some ⟨9,3,2,1⟩,some 2,some 1000,.complete,some 3000,true⟩
@[coder_level 0] def clear : Plan := ⟨⟨.full,false,true,false⟩,[],4,[]⟩
@[coder_level 0] def allow : Request := ⟨none,true⟩

@[coder_level 3] theorem valid (status : Option Goal.Status) : Valid 1 (sample status) := by
  cases status <;> simp [Valid,Ready,AccountedGoal.Valid,Lifecycle.Valid,Lifetime.Balanced,
    Lifecycle.used,Lifecycle.room,Linked,sample]

@[coder_level 3] theorem separation :
    let on := sample (some .active)
    let paused := sample (some .paused)
    let cold := sample none
    gate .idle .manual clear on allow = false ∧ gate .pursuit .manual clear on allow = false ∧
    gate .pursuit .automatic clear on allow = true ∧ gate .pursuit .automatic clear paused allow = false ∧
    gate .idle .automatic clear paused allow = true ∧ gate .idle .manual clear paused allow = true ∧
    gate .idle .manual clear cold allow = true ∧ gate .ended .automatic clear paused allow = false ∧
    gate .idle .manual clear paused ⟨none,false⟩ = false ∧
    gate .idle .automatic {clear with ctx := ⟨.full,false,false,false⟩} cold allow = false ∧
    gate .idle .manual {clear with ctx := ⟨.full,false,false,false⟩} cold allow = true := by
  decide

@[coder_level 3] theorem same_receipt :
    let a := (run .pursuit .automatic clear (sample (some .active)) allow (.response paid false)).2
    let b := (run .idle .manual clear (sample (some .paused)) allow (.response paid false)).2
    let c := (run .idle .automatic clear (sample none) allow (.response paid true)).2
    paid.amount = some 8 ∧ a.state.localState.goal.map Goal.State.status = some .budgetLimited ∧
    Lifecycle.used a.state.localState = 8 ∧ Lifecycle.used b.state.localState = 0 ∧
    b.state.localState.goal.map Goal.State.status = some .paused ∧ c.state.localState.goal = none ∧
    a.state.meter.ordinary = 0 ∧ b.state.meter.ordinary = 8 ∧ c.state.meter.ordinary = 8 ∧
    a.meter.calls = 1 ∧ b.meter.calls = 1 ∧ c.meter.calls = 1 ∧ b.meter.turns = 0 ∧
    b.meter.context = some 11 ∧ b.meter.subtotal = 1000 ∧ b.state.meter.bill.extra = 2000 ∧
    gate .idle .manual clear b ⟨some 3000,true⟩ = false ∧
    gate .idle .manual clear b ⟨some 3001,true⟩ = true := by
  decide

@[coder_level 3] theorem lost_vs_partial :
    let paused := sample (some .paused)
    let a := orphan (sample (some .active)) ⟨5,6,4⟩
    let b := orphan paused ⟨5,6,4⟩
    let c := (run .idle .manual clear paused allow (.response {paid with output := none} true)).2
    a.state.localState.goal.map Goal.State.status = some .usageLimited ∧ a.estimated = true ∧
    b.state.localState.goal.map Goal.State.status = some .paused ∧ b.estimated = false ∧
    a.meter.calls = 1 ∧ b.meter.calls = 1 ∧ b.state.meter.bill.priced = false ∧
    c.state.meter.bill.complete = false ∧ c.state.meter.bill.priced = true ∧
    c.state.meter.bill.cached = 3 ∧ c.estimated = false ∧
    gate .idle .manual clear b ⟨some 9999,true⟩ = false ∧
    gate .idle .manual clear c ⟨some 9999,true⟩ = true := by
  decide
end Control
end Coder.System.ManualGate
