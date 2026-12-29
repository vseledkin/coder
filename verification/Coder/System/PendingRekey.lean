import Coder.System.Image

/-! Pending recovery under a new transcript root. Only the original pair
selects a pending record. The child result is historical data, not a live
Session, a restored objective, a ticket supply or a second writer. -/
namespace Coder.System.PendingRekey
open Recovery (Job Disk Cut interrupt settled)
open Image (Pending capture)

-- Absolute history and the single-stamp journal are distinct ledgers.
@[coder_level 1] structure History where
  bill : Accounting.Ledger
  billing : Billing.Pending
  transcript : Journal.Ledger
  saved : Bool
  pending : Bool
  repairs : Nat

@[coder_level 0] def project (d : Disk) : History :=
  ⟨d.session.bill,d.billing,d.transcript,d.saved,d.pending,d.repairs⟩

@[coder_level 0] def atGeneration (h : History) (g : Nat) : History :=
  {h with transcript := {h.transcript with generation := g}}

@[coder_level 0] def rekey (p : Pending) (g : Nat) : Pending := {p with generation := g}

@[coder_level 1] def current (h : History) (p : Pending) : Bool :=
  h.pending && h.transcript.generation == p.generation

@[coder_level 1] def select (h : History) (p : Pending) (g : Nat) : Option Pending :=
  if current h p then some (rekey p g) else none

-- The payload is copied whole; no fresh stamp or re-pricing at the destination.
@[coder_level 1] theorem selected (h : History) (p q : Pending) (g : Nat) :
    select h p g = some q ↔ h.pending = true ∧ h.transcript.generation = p.generation ∧
      q = {p with generation := g} := by
  by_cases ok : h.pending = true ∧ h.transcript.generation = p.generation
  · simp [select,current,ok.1,ok.2,rekey]; exact eq_comm
  · simp [select,current,ok,← and_assoc]

-- Match the stale decision even for partially missing legacy totals.
-- Their contents are not reconstructed from the usage record.
@[coder_level 2] theorem checkpoint (h : History) (p : Pending) (g : Nat)
    (tools bash : Option Nat) (present : h.pending = true) :
    select h p g = none ↔
      Journal.select h.transcript.generation ⟨p.generation,tools,bash⟩ = .stale := by
  by_cases same : h.transcript.generation = p.generation <;>
    cases tools <;> cases bash <;>
    simp [select,current,present,same,Journal.select,Journal.rules,Journal.Rule.check]

@[coder_level 1] def repair (h : History) : History := {h with billing := Billing.clear h.billing}

-- Copy into the child namespace only after the source decision. Receipt
-- repair also occurs when the pending record is stale or absent.
@[coder_level 2] def stage (h : History) (p : Pending) (g : Nat) : History × Option Pending :=
  let copy := select h p g
  ({atGeneration (repair h) g with pending := copy.isSome}, copy)

@[coder_level 0] def receipt (p : Pending) : Session.Receipt :=
  ⟨p.counts,p.output,p.charge,.progress,p.quote,p.readsMeasured⟩

@[coder_level 0] def suffix (saved : Bool) : List Bool := if saved then [false] else []

-- Use the existing post and stamp ledgers. A matching stamp suppresses
-- the debit, never the still-owed transcript merge.
@[coder_level 3] def append (h : History) (p : Pending) : History :=
  let r := receipt p
  let charged := Billing.debitCall h.billing p.stamp r.charge (r.counts.map (·.input))
  let fixed := Billing.clear charged
  {h with
    bill := if h.billing.last = some p.stamp then h.bill else Accounting.record h.bill r.call
    billing := {fixed with merged := fixed.merged + 1}
    transcript := Journal.recover h.transcript (Journal.checkpoint h.transcript (suffix h.saved))
    pending := false, repairs := h.repairs + 1}

-- Consume a receipt-repaired image. The local check is against the local
-- transcript, not against any generation of the other root.
@[coder_level 2] def finish (h : History) (copy : Option Pending) : History :=
  match copy with
  | none => {h with pending := false}
  | some p => if current h p then append h p else {h with pending := false}

@[coder_level 2] def child (h : History) (p : Pending) (g : Nat) : History :=
  let pair := stage h p g
  finish pair.1 pair.2

-- The complete source pair is framed. Only its historical projection
-- participates in child recovery.
@[coder_level 3] def fork (d : Disk) (p : Pending) (g : Nat) : (Disk × Pending) × History :=
  ((d,p),child (project d) p g)

-- Altering even the entire source session except its historical meter
-- cannot affect the child. The source returned is always the input pair.
@[coder_level 3] theorem frame (d : Disk) (p : Pending) (g : Nat) (s : Session.State)
    (meter : s.bill = d.session.bill) :
    (fork d p g).1 = (d,p) ∧
    (fork {d with session := s} p g).2 = (fork d p g).2 := by
  exact ⟨rfl,by simp only [fork,project,meter]⟩

-- Factor Image.load through the history projection, with no assumptions
-- on the live fields of the source session or on its configuration.
@[coder_level 3] theorem image (c : Session.Config) (d : Disk) (p : Pending) :
    finish (repair (project d)) (some p) = project (Image.load c d p) := by
  by_cases same : d.transcript.generation = p.generation
  · have eq : {d.transcript with generation := p.generation} = d.transcript := by rw [← same]
    cases ready : d.pending <;> by_cases seen : (Billing.clear d.billing).last = some p.stamp <;>
      simp [finish,repair,project,current,ready,same,append,receipt,suffix,Image.load,
        Recovery.reopen,Recovery.repair,Recovery.merge,Recovery.commit,Recovery.reply,
        Recovery.park,Recovery.tail,eq,Billing.debitCall,seen,Session.posted]
  · rw [Image.stale c d p same]
    simp [finish,current,repair,project,same,Recovery.repair,Recovery.park]

@[coder_level 2] theorem staged (h : History) (p : Pending) (g : Nat) :
    let pair := stage h p g
    pair.1.transcript.generation = g ∧ pair.1.bill = h.bill ∧
    pair.1.billing = Billing.clear h.billing ∧ pair.1.pending = current h p ∧
    pair.2 = (if current h p then some (rekey p g) else none) ∧
    ∀ q, pair.2 = some q → q.stamp = p.stamp ∧ receipt q = receipt p ∧
      current pair.1 q = true := by
  intro pair
  refine ⟨rfl,rfl,rfl,?_,rfl,?_⟩
  · cases ok : current h p <;> simp [pair,stage,select,ok]
  · intro q eq
    obtain ⟨_,_,rfl⟩ := (selected h p q g).mp eq
    change select h p g = _ at eq
    exact ⟨rfl,rfl,by simp [current,pair,stage,atGeneration,eq]⟩

-- A logical interruption after staging does not require the parent or
-- an old session to be consulted again. Repair of the copy is idempotent.
@[coder_level 2] theorem resume (h : History) (p : Pending) (g : Nat) :
    let pair := stage h p g
    finish (repair pair.1) pair.2 = child h p g := by
  have clear (b : Billing.Pending) : Billing.clear (Billing.clear b) = Billing.clear b := by
    simp [Billing.clear,Billing.append]
  intro pair
  have stable : repair pair.1 = pair.1 := by
    simp [pair,stage,repair,atGeneration,clear]
  rw [stable]; rfl

-- Changing the child generation commutes with a single merge, but
-- increments that generation locally. No relation between roots is needed.
@[coder_level 2] theorem append_rekey (h : History) (p : Pending) (g : Nat) :
    append (atGeneration h g) (rekey p g) = atGeneration (append h p) (g+1) := by
  simp [append,atGeneration,rekey,receipt,Journal.recovered_prefix]
  rfl

@[coder_level 2] theorem commute (h : History) (p : Pending) (g : Nat) :
    child h p g = atGeneration (finish (repair h) (some p)) (g + (current h p).toNat) := by
  cases ok : current h p with
  | false =>
    have off : current (repair h) p = false := ok
    simp [child,stage,select,finish,ok,off,atGeneration]
  | true =>
    have on : current (repair h) p = true := ok
    have copied : current (atGeneration (repair h) g) (rekey p g) = true := by
      have present : h.pending = true := (Bool.and_eq_true_iff.mp ok).1
      simp [current,atGeneration,repair,present,rekey]
    have pres : (atGeneration (repair h) g).pending = true := (Bool.and_eq_true_iff.mp ok).1
    have eq : {atGeneration (repair h) g with pending := true} = atGeneration (repair h) g := by
      rw [← pres]
    simp [child,stage,select,finish,ok,on,eq,copied,append_rekey]

@[coder_level 3] theorem factor (c : Session.Config) (d : Disk) (p : Pending) (g : Nat) :
    fork d p g = ((d,p),atGeneration (project (Image.load c d p))
      (g + (current (project d) p).toNat)) := by
  rw [fork,commute,image c]

-- Only the merged cut has already moved past the pending generation.
-- A committed debit at any of the preceding cuts is not a merge.
@[coder_level 2] theorem decision (j : Job) (k : Cut) :
    current (project (interrupt j k)) (capture j) = (k != .merged) := by
  cases k <;> simp [current,project,capture,interrupt,Recovery.merge,Recovery.tail,
    Recovery.repair,Recovery.commit,Journal.recovered_prefix] <;> decide

@[coder_level 3] theorem normalize (j : Job) (k : Cut) (g : Nat) :
    fork (interrupt j k) (capture j) g =
      ((interrupt j k,capture j),atGeneration (project (settled j k)) (g + (k != .merged).toNat)) := by
  rw [factor j.config,Image.sufficient,decision]

@[coder_level 2] theorem copy_iff (j : Job) (k : Cut) (g : Nat) :
    let pair := stage (project (interrupt j k)) (capture j) g
    pair.1.pending = (k != .merged) ∧
      pair.2 = (if k = .merged then none else some (rekey (capture j) g)) := by
  intro pair
  obtain ⟨_,_,_,flag,eq,_⟩ := staged (project (interrupt j k)) (capture j) g
  rw [decision] at flag eq
  exact ⟨flag,by simpa [bne_iff_ne] using eq⟩

-- Expand the historical equality for consumers that keep an absolute
-- bill, a per-stamp meter and a separate transcript lineage.
@[coder_level 3] theorem accounting (j : Job) (k : Cut) (g : Nat) :
    let pair := fork (interrupt j k) (capture j) g
    let h := pair.2
    pair.1 = (interrupt j k,capture j) ∧
    h.bill = Accounting.record j.source.bill j.receipt.call ∧
    h.bill.calls = j.source.bill.calls + 1 ∧
    h.billing.last = some j.stamp ∧ h.billing.receipt = false ∧
    h.billing.entries = 1 ∧ h.billing.merged = 1 ∧
    h.billing.meter = Compaction.account ⟨0,0,none,0,true⟩ j.receipt.charge
      (.main (j.receipt.counts.map (·.input))) ∧
    h.saved = (k != .reserved) ∧ h.pending = false ∧ h.repairs = (k != .merged).toNat ∧
    h.transcript.generation = g + h.repairs ∧
    h.transcript.replies = j.base.replies + 1 ∧
    h.transcript.totals = (suffix h.saved).foldl Journal.record j.base.totals := by
  rw [normalize]
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_,?_⟩ <;>
    simp [atGeneration,project,settled,Recovery.tail,Journal.recovered_prefix,suffix,Journal.completed_prefix]

-- Journal-level view for callers that retain the actual absolute counts,
-- including partially populated legacy records. Use the *original* pair
-- to select, and only change the generation on an accepted checkpoint.
@[coder_level 2] def replay (l : Journal.Ledger) (p : Journal.Pending) (g : Nat) : Journal.Ledger :=
  let target := {l with generation := g}
  match Journal.select l.generation p with
  | .stale => target
  | _ => Journal.recover target {p with generation := g}

@[coder_level 2] theorem absolute (l : Journal.Ledger) (p : Journal.Pending) (g : Nat) :
    replay l p g = {Journal.recover l p with
      generation := g + (l.generation == p.generation).toNat} := by
  rcases p with ⟨n,t,b⟩
  by_cases same : l.generation = n <;> cases t <;> cases b <;>
    simp [replay,Journal.recover,Journal.select,Journal.rules,Journal.Rule.check,same]

-- For every modeled cut this is precisely the transcript projection
-- even if the cut already incorporated the same checkpoint.
@[coder_level 3] theorem transcript (j : Job) (k : Cut) (g : Nat) :
    (fork (interrupt j k) (capture j) g).2.transcript =
      replay (interrupt j k).transcript (Recovery.tail j (k != .reserved)) g := by
  have pending : (interrupt j k).pending = true := by cases k <;> rfl
  have flag := decision j k
  simp only [current,project,capture,pending,Bool.true_and] at flag
  have count : ((interrupt j k).transcript.generation == (Recovery.tail j (k != .reserved)).generation) =
      (k != .merged) := flag
  have same : Journal.recover (interrupt j k).transcript (Recovery.tail j (k != .reserved)) =
      Journal.recover j.base (Recovery.tail j (k != .reserved)) := by
    cases k <;> first | rfl | exact Journal.once j.base (Recovery.tail j true)
  rw [normalize,absolute,count,same]
  rfl

-- A further read of any pending bytes on the closed child cannot merge
-- or debit a second time. There is no child session in this statement.
@[coder_level 3] theorem closed (j : Job) (k : Cut) (g : Nat) (p : Option Pending) :
    let h := (fork (interrupt j k) (capture j) g).2
    finish (repair h) p = h := by
  rw [normalize]
  cases p <;> rfl

-- Negative control: compare only *after* rewriting both sides to the
-- child generation. The stamp still protects the charge, but cannot
-- protect the transcript against an extra merge.
@[coder_level 2] def premature (h : History) (p : Pending) (g : Nat) : History :=
  finish (atGeneration (repair h) g) (some (rekey p g))

@[coder_level 3] theorem duplicate (j : Job) (g : Nat) :
    let d := interrupt j .merged
    let h := project d
    let p := capture j
    let good := (fork d p g).2
    let bad := premature h p g
    select h p g = none ∧ current (atGeneration h g) (rekey p g) = true ∧
    bad.bill = good.bill ∧ bad.billing = {good.billing with merged := 2} ∧
    bad.billing.entries = 1 ∧ bad.billing.last = some j.stamp ∧
    good.billing.merged = 1 ∧ bad.billing.merged = 2 ∧
    good.transcript.generation = g ∧ bad.transcript.generation = g+1 ∧
    bad.transcript.replies = good.transcript.replies + 1 ∧ bad ≠ good := by
  intro d h p good bad
  have stale : current h p = false := decision j .merged
  have skip : select h p g = none := by simp [select,stale]
  have base : good = {atGeneration (repair h) g with pending := false} := by
    change child h p g = _
    simp [child,stage,skip,finish]
  have present : h.pending = true := rfl
  have accepts : current (atGeneration h g) (rekey p g) = true := by
    simp [current,atGeneration,rekey,present]
  have accepts' : current (atGeneration (repair h) g) (rekey p g) = true := accepts
  have more : bad = append (atGeneration (repair h) g) (rekey p g) := by
    simp [bad,premature,finish,accepts']
  have same : (repair h).billing.last = some p.stamp := rfl
  have replies : bad.transcript.replies = good.transcript.replies + 1 := by
    rw [more,base]; simp [append,Journal.recovered_prefix]
  have journal : bad.billing = {good.billing with merged := 2} := by
    rw [more,base]; simp only [append,atGeneration,rekey,Billing.debitCall,same,ite_true]; rfl
  refine ⟨skip,accepts,?_,journal,?_,?_,by rw [base]; rfl,?_,by rw [base]; rfl,?_,replies,?_⟩
  · rw [more,base]; simp [append,atGeneration,same,rekey]
  · rw [journal,base]; rfl
  · rw [journal,base]; rfl
  · rw [journal]
  · rw [more]; simp [append,Journal.recovered_prefix,atGeneration]
  · intro eq; rw [eq] at replies; omega

-- Use the persisted checkpoint itself, not a newly computed checkpoint
-- on the merged transcript. The same absolute totals can hide a second
-- reply. A generation equal to either original number is allowed.
@[coder_level 3] theorem repeatedReply (j : Job) (g : Nat) :
    let l := (interrupt j .merged).transcript
    let pending := Recovery.tail j true
    let good := replay l pending g
    let bad := Journal.recover {l with generation := g} {pending with generation := g}
    Journal.select l.generation pending = .stale ∧
    good = {l with generation := g} ∧ bad.totals = good.totals ∧
    bad.replies = good.replies + 1 ∧ bad.generation = good.generation + 1 := by
  intro l pending good bad
  have prior : l = Journal.recover j.base (Journal.checkpoint j.base [false]) := rfl
  have old : Journal.select l.generation pending = .stale := by
    rw [prior,Journal.recovered_prefix]
    simp [pending,Recovery.tail,Journal.checkpoint,
      Journal.select,Journal.rules,Journal.Rule.check]
  have keep : good = {l with generation := g} := by simp [good,replay,old]
  refine ⟨old,keep,?_⟩
  rw [keep]
  simp [bad,prior,pending,Recovery.tail,Journal.recover,
    Journal.select,Journal.rules,Journal.Rule.check,Journal.checkpoint,Journal.record]

-- Even if the caller still compares with the parent, overwriting just
-- the pending generation first can resurrect a stale record on collision.
@[coder_level 2] theorem collision (j : Job) :
    let h := project (interrupt j .merged)
    let g := h.transcript.generation
    let p := capture j
    select h p g = none ∧ select h (rekey p g) g = some (rekey p g) := by
  intro h g p
  have stale : current h p = false := decision j .merged
  refine ⟨by simp [select,stale],(selected ..).mpr ⟨rfl,rfl,rfl⟩⟩

end Coder.System.PendingRekey
