import Coder.System.LaunchPayment
import Coder.System.Recovery
import Coder.System.Lifetime

/-! A single stamped, reserved reply survives a failed Perform. The two
orders consume the same debt and differ only by premature parking. This is
an ordering specification and counterfactual, not a Rust observation. -/
namespace Coder.System.DeferredGoal
open SigilHosts (Mode)
open SigilTerminalGuard (Identity)

variable (j : Recovery.Job)

@[coder_level 3] structure Pending : Prop where
  reach : Reachable (Session.machine j.config) j.source
  owed : j.source.pending = true

@[coder_level 2] theorem active (p : Pending j) : j.source.goal.status = .active :=
  (Session.balanced _ p.reach).1 p.owed

@[coder_level 2] theorem room (p : Pending j) {cap : Nat} (budget : j.source.goal.budget = some cap) :
    j.source.goal.used < cap :=
  ((Session.safe _).reachable p.reach).1.2.2 (active j p) cap budget

@[coder_level 2] def reserve (xs : List LaunchWindow.Sample) : LaunchWindow.Reservation :=
  ⟨j.stamp,j.receipt,xs⟩

-- Session configuration, goal/tickets and transcript are supplied by
-- the surrounding generation. Read the debt and bill from the image.
@[coder_level 3] def restore (d : LaunchWindow.Disk) : Option Recovery.Job :=
  d.pending.map fun r =>
    {j with stamp := r.stamp,receipt := r.receipt,source := {j.source with bill := d.ledger}}

@[coder_level 2] def correct : Recovery.Disk :=
  Recovery.reopen j (Recovery.interrupt j .reserved)

@[coder_level 2] def early : Recovery.Disk :=
  let d := Recovery.interrupt j .reserved
  Recovery.reopen j {d with session := Recovery.park d.session}

-- The recovery branch drops the volatile update, not any usage fields.
@[coder_level 2] theorem reply : Recovery.reply j false = {j.receipt with update := .progress} := rfl

@[coder_level 2] theorem normal :
    correct j = Recovery.settled j .reserved ∧
    early j = Recovery.settled {j with source := Recovery.park j.source} .reserved :=
  ⟨Recovery.normalize j .reserved,Recovery.normalize {j with source := Recovery.park j.source} .reserved⟩

@[coder_level 3] theorem failed (m : Mode) (on : Bool) (held perform : Identity)
    (xs : List LaunchWindow.Sample) (miss : LaunchWindow.check m on held perform = false) :
    let r := reserve j xs
    let d := LaunchWindow.finish m on held perform r j.source.bill
    let t := LaunchWindow.reopen d
    d.pending = some r ∧ d.bill.entries = 0 ∧ d.ledger = j.source.bill ∧
    d.tail = [] ∧ d.audit = [.turn] ∧ restore j d = some j ∧
    (Recovery.interrupt j .reserved).billing = d.bill ∧
    t.ledger = (correct j).session.bill ∧ t.bill = (correct j).billing ∧
    t.bill.last = some j.stamp ∧ t.bill.entries = 1 ∧ t.repairs = 1 ∧
    t.tail = [] ∧ t.audit = [.turn] ∧ restore j t = none ∧ LaunchWindow.reopen t = t := by
  intro r d t
  have disk : d = {LaunchWindow.hold r j.source.bill with audit := [.turn]} := by
    simp [d,LaunchWindow.finish,LaunchWindow.run,miss,LaunchWindow.hold]
  have fixed : LaunchWindow.reopen t = t := (LaunchWindow.passive d).2.2.2
  unfold t at *
  rw [disk,(normal j).1] at *
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fixed⟩

-- Idempotence holds for the wrong answer too. Reopening an already
-- merged stamp cannot restore lost units or the missing-use signal.
@[coder_level 2] theorem stable :
    Recovery.reopen j (correct j) = correct j ∧ Recovery.reopen j (early j) = early j := by
  rw [(normal j).1,(normal j).2]
  exact ⟨Recovery.idempotent j .reserved,
    Recovery.idempotent {j with source := Recovery.park j.source} .reserved⟩

@[coder_level 2] theorem repeat_open (n : Nat) :
    let again := fun s job => Recovery.reopen job s
    (List.replicate n j).foldl again (correct j) = correct j ∧
    (List.replicate n j).foldl again (early j) = early j := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    intro again
    simp only [List.replicate_succ,List.foldl_cons,again,(stable j).1,(stable j).2]
    exact ih

-- Post the reserved receipt to the still-active source, then park. The
-- session bill is cumulative; the pending billing image is stamp-local.
@[coder_invariant, coder_level 3] structure Settled (t : Recovery.Disk) : Prop where
  durable : Recovery.Durable j t
  balanced : Session.Balanced t.session
  last : t.billing.last = some j.stamp
  entries : t.billing.entries = 1
  merged : t.billing.merged = 1
  repairs : t.repairs = 1
  closed : t.pending = false ∧ t.session.pending = false ∧ t.billing.receipt = false
  ledger : t.session.bill = Accounting.record j.source.bill j.receipt.call
  calls : t.session.bill.calls = j.source.bill.calls + 1
  goal : t.session.goal = Goal.reopen (Goal.settle j.source.goal j.receipt.amount .progress)
  used : t.session.goal.used = j.source.goal.used + j.receipt.amount.getD 0
  estimate : t.session.estimated = (j.source.estimated || !j.receipt.cacheMeasured || j.receipt.amount.isNone)
  parked : t.session.goal.status ≠ .active
  fixed : Recovery.reopen j t = t

@[coder_level 3] theorem once (p : Pending j) : Settled j (correct j) := by
  have live := active j p
  have use := Recovery.usage_once j .reserved live
  refine ⟨Recovery.durable j .reserved p.reach p.owed,Recovery.balanced j .reserved p.reach p.owed,
    ?_,?_,?_,?_,?_,use.2.1,?_,?_,use.1,?_,?_,(stable j).1⟩
  all_goals rw [(normal j).1]
  all_goals first | rfl | exact ⟨rfl,rfl,rfl⟩ | exact Goal.no_unattended_restart _ | skip
  change (j.source.estimated || (j.source.goal.status == .active &&
    (!j.receipt.cacheMeasured || j.receipt.amount.isNone))) = _
  simp [live,Bool.or_assoc]

-- The posted session is reachable prior to parking. The counterfactual
-- input already violates the pending-active implication of Balanced.
@[coder_level 3] theorem authorization (p : Pending j) :
    let r := Recovery.reply j false
    Session.Permit j.config j.source (.post (Session.fresh j.config j.source) r) ∧
    Reachable (Session.machine j.config) (Session.posted j.config j.source r) ∧
    ¬ Reachable (Session.machine j.config) (Recovery.park j.source) := by
  have ok := Recovery.post_authorized j .reserved p.reach p.owed
  exact ⟨ok.1,ok.2,fun bad => Goal.no_unattended_restart _ ((Session.balanced _ bad).1 p.owed)⟩

@[coder_level 3] structure Orders : Prop where
  correctOnce : Settled j (correct j)
  bill : (early j).session.bill = (correct j).session.bill
  billing : (early j).billing = (correct j).billing
  transcript : (early j).transcript = (correct j).transcript
  earlyGoal : (early j).session.goal = {j.source.goal with status := .paused}
  earlyEstimate : (early j).session.estimated = j.source.estimated
  exactDisk : early j = {correct j with session :=
    {(correct j).session with
      goal := {j.source.goal with status := .paused},estimated := j.source.estimated}}

@[coder_level 3] theorem orders (p : Pending j) : Orders j := by
  have live := active j p
  have goal : (early j).session.goal = {j.source.goal with status := .paused} := by
    rw [(normal j).2]
    change Goal.reopen (Goal.settle (Goal.reopen j.source.goal) j.receipt.amount .progress) = _
    simp [Goal.reopen,Goal.settle,live]
  have est : (early j).session.estimated = j.source.estimated := by
    rw [(normal j).2]
    change (j.source.estimated || ((Goal.reopen j.source.goal).status == .active &&
      (!j.receipt.cacheMeasured || j.receipt.amount.isNone))) = _
    simp [Goal.reopen,live]
  refine ⟨once j p,?_,?_,?_,goal,est,?_⟩
  · rw [(normal j).1,(normal j).2]; rfl
  · rw [(normal j).1,(normal j).2]; rfl
  · rw [(normal j).1,(normal j).2]; rfl
  · rw [← goal,← est,(normal j).1,(normal j).2]; rfl

-- A ledger with the exact number of calls and exactly one stamp is
-- insufficient. Equality of the full recoveries also needs both goal
-- settlement and the goal's uncertainty bit to survive premature parking.
@[coder_level 3] theorem agree_iff (p : Pending j) :
    early j = correct j ↔
      (correct j).session.goal = {j.source.goal with status := .paused} ∧
      (correct j).session.estimated = j.source.estimated := by
  have o := orders j p
  constructor
  · intro same; rw [← same]; exact ⟨o.earlyGoal,o.earlyEstimate⟩
  · rintro ⟨g,e⟩; rw [o.exactDisk,← g,← e]

variable {cap n : Nat}

-- A positive, fully counted increment exposes the deficit even when both
-- goals end paused. Completeness of earlier usage is not implicit.
@[coder_level 3] theorem deficit (p : Pending j) (amount : j.receipt.amount = some n) :
    (correct j).session.bill.complete = j.source.bill.complete ∧
    (correct j).session.goal.used = (early j).session.goal.used + n ∧
    (0 < n → early j ≠ correct j) ∧
    (0 < n → j.source.bill.complete = true → ¬ Session.Balanced (early j).session) := by
  have o := orders j p
  have known : (correct j).session.bill.complete = j.source.bill.complete := by
    rw [o.correctOnce.ledger]; simp [Accounting.record,Session.Receipt.call,amount]
  have gap : (correct j).session.goal.used = (early j).session.goal.used + n := by
    rw [o.correctOnce.used,o.earlyGoal,amount]; rfl
  refine ⟨known,gap,?_,?_⟩
  · intro positive eq; rw [eq] at gap; omega
  · intro positive before bad
    have a := o.correctOnce.balanced.2.2.1 (known.trans before)
    have b := bad.2.2.1 (by rw [o.bill,known,before])
    rw [o.bill] at b
    omega

@[coder_level 3] theorem below (p : Pending j) (budget : j.source.goal.budget = some cap)
    (amount : j.receipt.amount = some n) (space : j.source.goal.used + n < cap) :
    (correct j).session.goal = {j.source.goal with status := .paused,used := j.source.goal.used + n} ∧
    (early j).session.goal = {j.source.goal with status := .paused} ∧
    (early j).session.bill = (correct j).session.bill ∧ (0 < n → early j ≠ correct j) := by
  have o := orders j p
  refine ⟨?_,o.earlyGoal,o.bill,(deficit j p amount).2.2.1⟩
  rw [o.correctOnce.goal,amount]
  simp [Goal.settle,Goal.reopen,active j p,budget,Nat.not_le.mpr space]

@[coder_level 3] theorem equality (p : Pending j) (budget : j.source.goal.budget = some cap)
    (amount : j.receipt.amount = some n) (equal : j.source.goal.used + n = cap) :
    (correct j).session.goal = {j.source.goal with status := .budgetLimited,used := cap} ∧
    (early j).session.goal = {j.source.goal with status := .paused} ∧
    (Goal.resume (correct j).session.goal).status = .budgetLimited ∧
    (Goal.resume (early j).session.goal).status = .active ∧
    (early j).session.bill = (correct j).session.bill ∧ early j ≠ correct j := by
  have o := orders j p
  have left := room j p budget
  have goal : (correct j).session.goal = {j.source.goal with status := .budgetLimited,used := cap} := by
    rw [o.correctOnce.goal,amount]
    simp [Goal.settle,Goal.reopen,active j p,budget,equal]
  refine ⟨goal,o.earlyGoal,?_,?_,o.bill,(deficit j p amount).2.2.1 (by omega)⟩
  · simp [goal,Goal.resume]
  · simp [o.earlyGoal,Goal.resume,budget,Nat.not_le.mpr left]

@[coder_level 3] theorem missing (p : Pending j) (budget : j.source.goal.budget = some cap)
    (absent : j.receipt.amount = none) :
    (correct j).session.goal = {j.source.goal with status := .usageLimited} ∧
    (early j).session.goal = {j.source.goal with status := .paused} ∧
    (correct j).session.estimated = true ∧ (early j).session.estimated = j.source.estimated ∧
    (correct j).session.bill.complete = false ∧ (early j).session.bill = (correct j).session.bill ∧
    early j ≠ correct j ∧
    (j.source.estimated = false → ¬ Session.Balanced (early j).session) := by
  have o := orders j p
  have goal : (correct j).session.goal = {j.source.goal with status := .usageLimited} := by
    rw [o.correctOnce.goal,absent]
    simp [Goal.settle,Goal.reopen,active j p,budget,Nat.not_le.mpr (room j p budget)]
  have inc : (correct j).session.bill.complete = false := by
    rw [o.correctOnce.ledger]; simp [Accounting.record,Session.Receipt.call,absent]
  refine ⟨goal,o.earlyGoal,?_,o.earlyEstimate,inc,o.bill,?_,?_⟩
  · simp [o.correctOnce.estimate,absent]
  · intro h
    have same := congrArg (fun d : Recovery.Disk => d.session.goal.status) h
    simp [o.earlyGoal,goal] at same
  · intro prior bad
    have est := bad.2.2.2 (by rw [o.bill,inc])
    rw [o.earlyEstimate,prior] at est; contradiction

-- Exact bounded-goal commutation criterion includes a known zero and
-- requires that uncertainty was already recorded or reads were measured.
@[coder_level 3] theorem flags_iff (p : Pending j) (budget : j.source.goal.budget = some cap) :
    early j = correct j ↔ j.receipt.amount = some 0 ∧
      (j.source.estimated = true ∨ j.receipt.cacheMeasured = true) := by
  have o := orders j p
  cases h : j.receipt.amount with
  | none => simp [(missing j p budget h).2.2.2.2.2.2.1]
  | some n =>
    cases n with
    | succ k => simp [(deficit j p h).2.2.1 (Nat.succ_pos _)]
    | zero =>
      have g := (below j p budget h (room j p budget)).1
      rw [agree_iff j p,g,o.correctOnce.estimate,h]
      cases j.source.estimated <;> cases j.receipt.cacheMeasured <;> simp

-- If reads were unavailable, normalized input uses the conservative
-- upper bound. A zero increment then forces zero input, not a hidden hit.
@[coder_level 2] theorem zero_reads (r : Session.Receipt) (zero : r.amount = some 0) :
    r.cacheMeasured = true := by
  cases sample : r.sample with
  | none => simp [Session.Receipt.amount,sample] at zero
  | some x =>
    cases measured : r.readsMeasured with
    | true => simp [Session.Receipt.cacheMeasured,sample,measured]
    | false =>
      have cold : x.cached = 0 := by
        simp [Session.Receipt.sample,measured,Option.bind_eq_some_iff] at sample
        obtain ⟨_,_,_,rfl⟩ := sample
        rfl
      obtain ⟨valid,_⟩ := r.sample_valid x sample
      cases output : r.output with
      | none => simp [Session.Receipt.amount,output,sample] at zero
      | some y =>
        simp [Session.Receipt.amount,output,sample,Goal.cache_partition x y valid,cold] at zero
        simp [Session.Receipt.cacheMeasured,sample,zero.1]

@[coder_level 3] theorem commute_iff (p : Pending j) (budget : j.source.goal.budget = some cap) :
    early j = correct j ↔ j.receipt.amount = some 0 := by
  rw [flags_iff j p budget]
  exact ⟨And.left,fun h => ⟨h,.inr (zero_reads _ h)⟩⟩

-- Durable tracks markers, validity and restart gates, but is weaker
-- than the joint settlement specification: even the early disk passes.
@[coder_level 3] theorem weak (p : Pending j) : Recovery.Durable j (early j) := by
  have valid := (Recovery.park_valid j.config j.source ((Session.safe _).reachable p.reach)).1
  let s := Recovery.park j.source
  let r := Recovery.reply j false
  have owed : s.pending = true := p.owed
  have post : (Session.machine j.config).step s (.post (Session.fresh j.config s) r)
      (Session.posted j.config s r) := by simp [Session.machine,Session.step,owed]
  have ok := ((Session.safe _).transition _ _ _ valid post).2
  obtain ⟨after,graph,native⟩ := Recovery.park_valid _ _ ok
  have done := (once j p).durable
  rw [(normal j).2]
  rcases done with ⟨_,_,_,_,_,_,_,replyCount,generation,_⟩
  rw [(normal j).1] at replyCount generation
  exact ⟨after,rfl,rfl,rfl,rfl,rfl,rfl,replyCount,generation,rfl,
    Goal.no_unattended_restart _,graph,native⟩

@[coder_level 3] theorem detects (p : Pending j) (budget : j.source.goal.budget = some cap) :
    Settled j (early j) ↔ j.receipt.amount = some 0 := by
  rw [← commute_iff j p budget]
  constructor
  · intro ok
    have o := orders j p
    exact (agree_iff j p).mpr ⟨o.correctOnce.goal.trans (ok.goal.symm.trans o.earlyGoal),
      o.correctOnce.estimate.trans (ok.estimate.symm.trans o.earlyEstimate)⟩
  · intro eq; rw [eq]; exact once j p

-- Agreement of the payment projections is insufficient even for a real
-- failed gate, an active pending source, and a full single-stamp repair.
@[coder_level 3] theorem separation (p : Pending j) (budget : j.source.goal.budget = some cap)
    (nonzero : j.receipt.amount ≠ some 0) (m : Mode) (on : Bool) (held perform : Identity)
    (xs : List LaunchWindow.Sample) (miss : LaunchWindow.check m on held perform = false) :
    let d := LaunchWindow.finish m on held perform (reserve j xs) j.source.bill
    let t := LaunchWindow.reopen d
    restore j d = some j ∧ restore j t = none ∧ d.bill.entries = 0 ∧ d.pending = some (reserve j xs) ∧
    t.ledger = (correct j).session.bill ∧ t.ledger = (early j).session.bill ∧
    t.bill = (correct j).billing ∧ t.bill = (early j).billing ∧ t.repairs = 1 ∧
    Settled j (correct j) ∧ Recovery.Durable j (early j) ∧ ¬ Settled j (early j) ∧ early j ≠ correct j := by
  obtain ⟨due,noPost,_,_,_,before,_,ledger,bill,_,_,repair,_,_,after,_⟩ :=
    failed j m on held perform xs miss
  have o := orders j p
  exact ⟨before,after,noPost,due,ledger,ledger.trans o.bill.symm,bill,bill.trans o.billing.symm,
    repair,o.correctOnce,weak j p,fun h => nonzero ((detects j p budget).mp h),
    fun h => nonzero ((commute_iff j p budget).mp h)⟩

namespace Examples

-- One supplied, normalized charge, not a price calculation. The complete
-- sample uses both cache reads and writes. Its missing-output twin still
-- has the same input telemetry and the same supplied monetary charge.
@[coder_level 1] def receipt (out : Option Nat) : Session.Receipt :=
  {counts := some ⟨100,80,5,2⟩,output := out,charge := some 1000,update := .complete}

@[coder_level 2] def job (limit : Nat) (r : Session.Receipt) : Recovery.Job :=
  let c := Session.fixture limit
  let s := Session.initial c
  ⟨c,Session.dispatched s ⟨63,[Session.fresh c s]⟩,r,71,⟨9,{},0⟩⟩

@[coder_level 3] theorem pending (limit : Nat) (positive : 0 < limit) (r : Session.Receipt) :
    Pending (job limit r) := by
  let c := Session.fixture limit
  let s := Session.initial c
  have start : Reachable (Session.machine c) s :=
    .start ⟨rfl,by simp [Session.Admissible,c,Session.fixture,Option.mem_def,positive]⟩
  have send : (Session.machine c).step s (.send (Session.fresh c s)) (job limit r).source := by
    simp [Session.machine,Session.step]
    exact ⟨⟨63,[Session.fresh c s]⟩,rfl,rfl⟩
  exact ⟨.next start send,rfl⟩

@[coder_level 0] def held : Identity := ⟨1,2,3,0⟩
@[coder_level 0] def changed : Identity := {held with connection := 1}
@[coder_level 1] def calls : List LaunchWindow.Sample := [⟨11,held,held,false⟩]

@[coder_level 2] def image (j : Recovery.Job) :=
  LaunchWindow.finish .graph true held changed (reserve j calls) j.source.bill

-- With the same nonempty batch and unchanged Perform identity the live
-- machine would actually record a command instead of deferring payment.
@[coder_level 4] theorem control (j : Recovery.Job) :
    let twin := LaunchWindow.finish .graph true held held (reserve j calls) j.source.bill
    LaunchWindow.check .graph true held changed = false ∧
    (image j).pending = some (reserve j calls) ∧ (image j).bill.entries = 0 ∧
    (image j).tail = [] ∧ (image j).audit = [.turn] ∧
    twin.tail = [⟨11,.ran⟩] ∧ twin.pending = none ∧ twin.bill.entries = 1 ∧
    (LaunchWindow.reopen (image j)).ledger = twin.ledger :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

@[coder_level 4] theorem counterexamples (limit : Nat) (positive : 0 < limit) (out : Option Nat) :
    let j := job limit (receipt out)
    let t := LaunchWindow.reopen (image j)
    Pending j ∧ restore j (image j) = some j ∧ t.bill.last = some 71 ∧ t.bill.entries = 1 ∧
    t.bill.meter.known = true ∧ t.ledger.calls = 1 ∧ t.ledger.input = 100 ∧ t.ledger.cached = 80 ∧
    t.ledger = (early j).session.bill ∧ t.ledger = (correct j).session.bill ∧
    Recovery.Durable j (early j) ∧ ¬ Session.Balanced (early j).session ∧
    Settled j (correct j) ∧ ¬ Settled j (early j) ∧ early j ≠ correct j := by
  intro j t
  have p : Pending j := pending limit positive _
  have budget : j.source.goal.budget = some limit := rfl
  have nz : j.receipt.amount ≠ some 0 := by
    cases out with
    | none => exact nofun
    | some n =>
      change some (20 + n) ≠ some 0
      simp
  obtain ⟨before,_,_,_,good,bad,_,_,_,ok,weakDisk,no,ne⟩ :=
    separation j p budget nz .graph true held changed calls (control j).1
  refine ⟨p,before,rfl,rfl,rfl,rfl,rfl,rfl,bad,good,weakDisk,?_,ok,no,ne⟩
  cases out with
  | none => exact (missing j p budget rfl).2.2.2.2.2.2.2 rfl
  | some n => exact (deficit j p (n := 20 + n) rfl).2.2.2 (by omega) rfl

@[coder_level 1] def row (d : Recovery.Disk) : Goal.Status × Nat × Bool × Bool :=
  (d.session.goal.status,d.session.goal.used,d.session.estimated,d.session.bill.complete)

@[coder_level 4] theorem matrix :
    let a := job 28 (receipt (some 7))
    let b := job 27 (receipt (some 7))
    let c := job 28 (receipt none)
    a.receipt.amount = some 27 ∧ c.receipt.amount = none ∧
    row (correct a) = (.paused,27,false,true) ∧ row (early a) = (.paused,0,false,true) ∧
    row (correct b) = (.budgetLimited,27,false,true) ∧ row (early b) = (.paused,0,false,true) ∧
    row (correct c) = (.usageLimited,0,true,false) ∧ row (early c) = (.paused,0,false,false) ∧
    (correct c).session.bill.priced = true ∧ (correct c).session.bill.cached = 80 ∧
    early a ≠ correct a ∧ early b ≠ correct b ∧ early c ≠ correct c := by
  intro a b c
  have bad (limit : Nat) (positive : 0 < limit) (out : Option Nat) :
      early (job limit (receipt out)) ≠ correct (job limit (receipt out)) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,ne⟩ := counterexamples limit positive out
    exact ne
  refine ⟨rfl,rfl,?_,?_,?_,?_,?_,?_,?_,?_,bad 28 (by decide) _,bad 27 (by decide) _,bad 28 (by decide) _⟩
  all_goals simp only [(normal a).1,(normal a).2,(normal b).1,(normal b).2,(normal c).1,(normal c).2] <;> rfl

-- A known zero is not another missing-usage witness. A stamped call is
-- still added, and an all-cache-hit input is not an empty input.
@[coder_level 4] theorem zero :
    let j := job 28 {receipt (some 0) with counts := some ⟨80,80,0,0⟩}
    Pending j ∧ restore j (image j) = some j ∧ j.receipt.amount = some 0 ∧
    early j = correct j ∧ row (correct j) = (.paused,0,false,true) ∧
    (correct j).session.bill.calls = 1 ∧ (correct j).session.bill.cached = 80 := by
  intro j
  have p : Pending j := pending 28 (by decide) _
  refine ⟨p,rfl,rfl,(commute_iff j p (cap := 28) rfl).mpr rfl,?_,?_,?_⟩
  all_goals rw [(normal j).1]; rfl

end Examples

-- A lifetime meter need not start with the session's run-local counter:
-- arbitrary already-balanced retired and ordinary partitions are allowed.
-- Only the receipt, stamp and current goal usage are shared. A missing
-- amount makes balance's completeness implication vacuous, not evidence
-- of correct goal status or uncertainty handling.
@[coder_level 3] theorem lifetime (p : Pending j) (base : Lifetime.Meter)
    (ok : Lifetime.Balanced base j.source.goal.used)
    (m : Mode) (on : Bool) (held perform : Identity) (xs : List LaunchWindow.Sample)
    (miss : LaunchWindow.check m on held perform = false) :
    let d := LaunchWindow.finish m on held perform (reserve j xs) base.bill
    let t := LaunchWindow.reopen d
    let after := Lifetime.step base j.source.goal.used (.goal j.receipt)
    d.pending = some (reserve j xs) ∧ t.ledger = after.bill ∧
    t.ledger.calls = base.bill.calls + 1 ∧ t.bill = (correct j).billing ∧
    after.retired = base.retired ∧ after.ordinary = base.ordinary ∧
    Lifetime.Balanced after (correct j).session.goal.used ∧
    (Lifetime.Balanced after (early j).session.goal.used ↔
      t.ledger.complete = false ∨ j.receipt.amount = some 0) := by
  intro d t after
  have o := orders j p
  have bal : Lifetime.Balanced after (correct j).session.goal.used := by
    rw [o.correctOnce.used]
    exact Lifetime.preserve _ _ (.goal j.receipt) ok
  have pay := LaunchWindow.paid m on held perform (reserve j xs) base.bill
  have eq : t.ledger = after.bill := pay.2.1
  have disk : d = {LaunchWindow.hold (reserve j xs) base.bill with audit := [.turn]} := by
    simp [d,LaunchWindow.finish,LaunchWindow.run,miss,LaunchWindow.hold]
  refine ⟨by rw [disk]; rfl,eq,by rw [eq]; rfl,?_,rfl,rfl,bal,?_⟩
  · unfold t; rw [disk,(normal j).1]; rfl
  rw [eq]
  constructor
  · intro earlyBal
    cases full : after.bill.complete with
    | false => exact .inl rfl
    | true =>
      right
      have a := bal.2 full
      have b := earlyBal.2 full
      rw [o.correctOnce.used] at a
      rw [o.earlyGoal] at b
      change after.retired + after.ordinary + j.source.goal.used + after.bill.cached = _ at b
      cases h : j.receipt.amount with
      | none => simp [after,Lifetime.step,Accounting.record,Session.Receipt.call,h] at full
      | some n =>
        rw [h,Option.getD_some] at a
        have : n = 0 := by omega
        rw [this]
  · rintro (incomplete|zero)
    · exact ⟨bal.1,fun h => by rw [incomplete] at h; contradiction⟩
    · rw [o.earlyGoal]
      rw [o.correctOnce.used,zero,Option.getD_some,Nat.add_zero] at bal
      exact bal

end Coder.System.DeferredGoal
