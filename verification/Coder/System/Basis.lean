import Coder.System.Image
import Coder.Pricing

/-! One outstanding tool response, not a summary. The saved tariff is an
input, not a claim about its provenance. We project the normalized selected
rate tier (microdollars per token), provider quote (microdollars), complete
input/output counters and optional read evidence. Ledger units: nanodollars.
The durable history is distinct from the volatile scope restored on return. -/
namespace Coder.System.Basis

@[coder_level 0] structure Tariff where
  model : String
  provider : String
  rates : List Int
  fallback : Bool := false
  window : Option Nat := none
  inputLimit : Option Nat := none
  auth : Option String := none
  deriving DecidableEq

@[coder_level 0] structure Stamp where
  id : Nat
  timestamp : Nat
  deriving DecidableEq

@[coder_level 0] structure Usage where
  input : Nat
  reads : Option Nat
  written : Nat
  extended : Nat
  output : Nat
  reported : Option Nat := none
  deriving DecidableEq

/-- Provider-cache evidence never infers a cold observation from absence. -/
@[coder_level 0] def request (t : Tariff) (u : Usage) : ProviderCache.Request :=
  ⟨u.input,u.reads,u.written,u.extended,u.output,t.rates⟩

/-- Main-meter normalized partition. This zero is a computational default,
not a read measurement. The evidence bit travels separately. -/
@[coder_level 0] def counts (u : Usage) : Pricing.Counts :=
  ⟨u.input,u.reads.getD 0,u.written,u.extended⟩

@[coder_level 0] def Usable (u : Usage) := Pricing.Valid (counts u)

/-- A provider quote takes priority over fallback pricing. Suppress the
estimate in just that case; `Pricing.call` owns both conversions and pricing. -/
@[coder_level 1] def price (t : Tariff) (u : Usage) :=
  Pricing.call (some (counts u)) u.output
    (if t.fallback && u.reported.isSome then [] else t.rates) u.reported

@[coder_level 1] def receipt (t : Tariff) (u : Usage) : Session.Receipt :=
  let call := price t u
  { counts := some (counts u), output := some u.output, update := .progress,
    charge := call.charge, quote := u.reported.map (fun _ => call.quote),
    readsMeasured := u.reads.isSome }

variable (t : Tariff) (u : Usage)

@[coder_level 1] theorem partition (good : Usable u) :
    (receipt t u).sample = some (counts u) ∧
    (receipt t u).cacheMeasured = (u.reads.isSome || u.input == 0) ∧
    (receipt t u).call.counted = true ∧ (receipt t u).call.input = u.input ∧
    (receipt t u).call.cached = u.reads.getD 0 ∧ (receipt t u).call.output = u.output ∧
    (receipt t u).call.quote = (price t u).quote := by
  have valid := Pricing.valid_split _ good
  have sample : (receipt t u).sample = some (counts u) := by
    have norm : (if (receipt t u).readsMeasured then counts u else {counts u with cached := 0}) =
        counts u := by cases h : u.reads <;> simp [receipt,counts,h]
    unfold Session.Receipt.sample
    change (do let _ ← Pricing.split (if (receipt t u).readsMeasured then counts u
      else {counts u with cached := 0}); pure (if (receipt t u).readsMeasured then counts u
      else {counts u with cached := 0}) : Option Pricing.Counts) = _
    rw [norm,valid]; rfl
  refine ⟨sample,?_,?_,rfl,?_,rfl,?_⟩
  · rw [Session.Receipt.cacheMeasured,sample]; rfl
  · simp only [Session.Receipt.call,Session.Receipt.amount,sample]
    change (Goal.units (counts u) u.output).isSome = true
    simp [Goal.units,valid]
  · rw [Session.Receipt.call,sample]; rfl
  · cases h : u.reported <;> simp [Session.Receipt.call,receipt,price,Pricing.call,h]

@[coder_level 1] theorem measured {n : Nat} (known : u.reads = some n) (published : t.fallback = false) :
    (receipt t u).call.charge =
      ((ProviderCache.charge (request t u)).or u.reported).map (· * 1000) := by
  simp [receipt,Session.Receipt.call,price,Pricing.call,published,ProviderCache.charge,
    request,known,ProviderCache.quote,counts]

@[coder_level 2] theorem absent (missing : u.reads = none) (positive : 0 < u.input)
    (good : Usable u) (pre post : List ProviderCache.Request) :
    ProviderCache.total (pre ++ request t u :: post) = none ∧
    (receipt t u).cacheMeasured = false ∧ (receipt t u).call.counted = true ∧
    (receipt t u).call.cached = 0 := by
  obtain ⟨_,read,complete,_,hits,_⟩ := partition t u good
  exact ⟨ProviderCache.missing_reads pre post _ missing,
    by simp [read,missing,Nat.ne_of_gt positive],complete,by simp [hits,missing]⟩

@[coder_level 1] theorem fallback {q : Nat} (hint : t.fallback = true) (quoted : u.reported = some q) :
    (receipt t u).call.charge = some (q * 1000) := by
  have noRates : Pricing.estimate (some (counts u)) u.output [] = none := by
    cases h : Pricing.split (counts u) <;> simp [Pricing.estimate,h,guard]
  simp [Session.Receipt.call,receipt,price,hint,quoted,Pricing.quote_survives _ _ _ q noRates]

@[coder_level 1] theorem unavailable (noPrice : Pricing.estimate (some (counts u)) u.output t.rates = none)
    (noQuote : u.reported = none) : (receipt t u).call.charge = none := by
  simp [Session.Receipt.call,receipt,price,Pricing.call,noQuote,noPrice]

@[coder_level 2] theorem protection (b : Accounting.Ledger) :
    let call := (receipt t u).call
    let next := Accounting.record b call
    b.cost + b.extra + max (call.charge.getD 0) (u.reported.getD 0 * 1000) ≤ next.cost + next.extra := by
  have quoted : (receipt t u).call.quote = u.reported.getD 0 * 1000 := by
    cases h : u.reported <;> simp [Session.Receipt.call,receipt,price,Pricing.call,h]
  rw [← quoted]
  exact Accounting.quote_floor _ _

@[coder_level 0] structure Pending where
  generation : Nat
  stamp : Stamp
  basis : Option Tariff
  usage : Usage

/-- A logical debit row, not a claim that raw journal entries store rates. -/
@[coder_level 0] structure Row where
  stamp : Stamp
  tariff : Tariff
  usage : Usage
  deriving DecidableEq

@[coder_level 1] def Row.call (r : Row) := (receipt r.tariff r.usage).call

@[coder_level 1] def capture (generation : Nat) (stamp : Stamp) (source : Tariff) (usage : Usage) : Pending :=
  ⟨generation,stamp,some source,usage⟩

/-- `current` projects the process's scope on return. Remaining fields are
restart-visible logical state. `paid` is newest first, including a durable
debit even when the corresponding journal append has not completed. -/
@[coder_level 1] structure State where
  current : Tariff
  generation : Nat
  pending : Option Pending := none
  paid : List Row := []
  bill : Accounting.Ledger := {}

@[coder_level 0] def ids (s : State) := s.paid.map fun row => row.stamp.id
@[coder_level 0] def last (s : State) := s.paid.head?.map fun row => row.stamp.id

@[coder_level 1] def post (s : State) (r : Row) : State :=
  {s with paid := r :: s.paid, bill := Accounting.record s.bill r.call}

@[coder_level 1] def merge (s : State) : State :=
  {s with pending := none, generation := s.generation + 1}

@[coder_level 0] inductive Fault | beforeCommit | afterCommit | success deriving DecidableEq

@[coder_level 0] structure Result where
  state : State
  attempted : Option Row := none
  failed : Bool := false

/-- Ordinary Result returns only. Restore the entire prior scope, not the
prior ledger. Neither a panic nor an arbitrary torn metadata write is modeled. -/
@[coder_level 1] def withTariff (saved : Option Tariff) (work : State → Result) (s : State) : Result :=
  let result := work {s with current := saved.getD s.current}
  {result with state := {result.state with current := s.current}}

@[coder_level 1] theorem restored (saved : Option Tariff) (work : State → Result) (s : State) :
    let inner := work {s with current := saved.getD s.current}
    let outer := withTariff saved work s
    outer.state.current = s.current ∧ outer.failed = inner.failed ∧
    outer.attempted = inner.attempted ∧ outer.state.bill = inner.state.bill ∧
    outer.state.paid = inner.state.paid ∧ outer.state.pending = inner.state.pending ∧
    outer.state.generation = inner.state.generation := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

@[coder_level 1] def account (stamp : Stamp) (usage : Usage) (fault : Fault) (s : State) : Result :=
  let row := Row.mk stamp s.current usage
  { state := if fault == .beforeCommit then s else post s row,
    attempted := some row, failed := fault != .success }

/-- The supplied stamp is not regenerated by changing the tariff. -/
@[coder_level 2] def attempt (s : State) (p : Pending) (fault : Fault) :=
  withTariff p.basis (account p.stamp p.usage fault) s

@[coder_level 1] def expected (s : State) (p : Pending) : Row :=
  ⟨p.stamp,p.basis.getD s.current,p.usage⟩

@[coder_level 2] theorem attempt_spec (s : State) (p : Pending) (f : Fault) :
    attempt s p f =
      ⟨if f == .beforeCommit then s else post s (expected s p), some (expected s p), f != .success⟩ := by
  cases f <;> rfl

@[coder_level 2] theorem selected (s : State) (p : Pending) (f : Fault) (given : p.basis = some t) :
    let out := attempt s p f
    out.state.current = s.current ∧ out.failed = (f != .success) ∧
    out.attempted = some ⟨p.stamp,t,p.usage⟩ ∧
    out.state.bill = (if f == .beforeCommit then s.bill
      else Accounting.record s.bill (receipt t p.usage).call) := by
  dsimp only; rw [attempt_spec]; cases f <;> simp [expected,given,post,Row.call]

@[coder_level 2] theorem legacy (s : State) (p : Pending) (f : Fault) (missing : p.basis = none) :
    attempt s p f = account p.stamp p.usage f s := by
  rw [attempt_spec]; simp [account,expected,missing]

/-- One non-forking open after prior receipt repair. Stale generation is
ignored; equal last billing ID skips the debit, but still merges. -/
@[coder_level 2] def reopen (s : State) (f : Fault) : Result :=
  match s.pending with
  | none => {state := s}
  | some p =>
    if s.generation != p.generation then {state := {s with pending := none}}
    else if last s == some p.stamp.id then {state := merge s}
    else
      let out := attempt s p f
      if out.failed then out else {out with state := merge out.state}

@[coder_level 2] theorem return_scope (s : State) (f : Fault) :
    (reopen s f).state.current = s.current := by
  unfold reopen
  cases h : s.pending with
  | none => rfl
  | some p =>
    dsimp only
    split
    · rfl
    split
    · rfl
    rw [attempt_spec]; cases f <;> rfl

@[coder_level 2] theorem stamp_kept {s : State} {p : Pending} {f : Fault} {r : Row}
    (held : s.pending = some p) (attempted : (reopen s f).attempted = some r) :
    s.generation = p.generation ∧ last s ≠ some p.stamp.id ∧
    r.stamp = p.stamp ∧ r.usage = p.usage ∧ r.tariff = p.basis.getD s.current := by
  by_cases gen : s.generation = p.generation
  · by_cases paid : last s = some p.stamp.id
    · simp [reopen,held,gen,paid] at attempted
    have eq : expected s p = r := by
      cases f <;> simpa [reopen,held,gen,paid,attempt_spec] using attempted
    subst r; exact ⟨gen,paid,rfl,rfl,rfl⟩
  · simp [reopen,held,gen] at attempted

@[coder_level 1] theorem stale (s : State) (p : Pending) (f : Fault) (held : s.pending = some p)
    (old : s.generation ≠ p.generation) : reopen s f = ⟨{s with pending := none},none,false⟩ := by
  simp [reopen,held,old]

@[coder_level 1] theorem already (s : State) (p : Pending) (f : Fault) (held : s.pending = some p)
    (same : s.generation = p.generation) (paid : last s = some p.stamp.id) :
    reopen s f = ⟨merge s,none,false⟩ := by simp [reopen,held,same,paid]

@[coder_level 1] theorem quiet (s : State) (f : Fault) (clear : s.pending = none) :
    reopen s f = ⟨s,none,false⟩ := by simp [reopen,clear]

/-- Start from an externally supplied current-generation, as yet unpaid
image. Freshness is an invariant premise, NOT an assertion that Rust scans
the entire ledger before each post. -/
@[coder_invariant, coder_level 2] def Ready (s : State) (p : Pending) : Prop :=
  s.pending = some p ∧ s.generation = p.generation ∧ Usable p.usage ∧
  (ids s).Nodup ∧ p.stamp.id ∉ ids s

@[coder_level 1] def debit (s : State) (p : Pending) := post s (expected s p)
@[coder_level 2] def done (s : State) (p : Pending) := merge (debit s p)

/-- These are the only restart-visible phases of this work item. -/
@[coder_invariant, coder_level 2] def Within (s : State) (p : Pending) (x : State) : Prop :=
  x = s ∨ x = debit s p ∨ x = done s p

variable {s x : State} {p : Pending}

@[coder_level 0] theorem not_last (id : Nat) (fresh : id ∉ ids s) : last s ≠ some id := by
  intro hit
  unfold ids at fresh; unfold last at hit
  cases h : s.paid with
  | nil => simp [h] at hit
  | cons r rest =>
    have eq : r.stamp.id = id := by simpa [h] using hit
    exact fresh (by simp [h,eq])

@[coder_level 2] theorem open_eq (ready : Ready s p) (f : Fault) :
    reopen s f =
      ⟨match f with
       | .beforeCommit => s
       | .afterCommit => debit s p
       | .success => done s p,
       some (expected s p), f != .success⟩ := by
  have unpaid := not_last _ ready.2.2.2.2
  cases f <;> simp [reopen,ready.1,ready.2.1,unpaid,attempt_spec,done,debit]

@[coder_level 2] theorem after_error (ready : Ready s p) (f : Fault) :
    let failed := reopen s .afterCommit
    failed.failed = true ∧ failed.state.current = s.current ∧
    failed.state.pending = some p ∧ last failed.state = some p.stamp.id ∧
    reopen failed.state f = ⟨done s p,none,false⟩ := by
  dsimp only; rw [open_eq ready]
  exact ⟨rfl,rfl,ready.1,rfl,already (debit s p) p f ready.1 ready.2.1 rfl⟩

@[coder_level 2] def run (start : State) (faults : List Fault) :=
  faults.foldl (fun a f => (reopen a f).state) start

@[coder_level 2] theorem one (ready : Ready s p) (valid : Within s p x) (f : Fault) :
    Within s p (reopen x f).state ∧
    (reopen x f).state.bill.calls ≥ x.bill.calls ∧
    ((reopen x f).failed = false → (reopen x f).state = done s p) := by
  rcases valid with rfl | rfl | rfl
  · rw [open_eq ready]; cases f <;>
      simp [Within,done,debit,post,merge,Accounting.record]
  · rw [already (debit s p) p f ready.1 ready.2.1 rfl]
    exact ⟨.inr (.inr rfl),Nat.le_refl _,fun _ => rfl⟩
  · rw [quiet (done s p) f rfl]
    exact ⟨.inr (.inr rfl),Nat.le_refl _,fun _ => rfl⟩

@[coder_level 2] theorem history (ready : Ready s p) (valid : Within s p x) (fs : List Fault) :
    Within s p (run x fs) ∧ x.bill.calls ≤ (run x fs).bill.calls := by
  induction fs generalizing x with
  | nil => exact ⟨valid,Nat.le_refl _⟩
  | cons f fs ih =>
    obtain ⟨next,inc,_⟩ := one ready valid f
    obtain ⟨final,more⟩ := ih next
    exact ⟨final,Nat.le_trans inc more⟩

@[coder_level 2] theorem idle (clear : x.pending = none) (fs : List Fault) : run x fs = x := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    change run (reopen x f).state fs = x
    rw [quiet x f clear]; exact ih

/-- No idempotence assumption about the raw pricing/recording kernel:
replaying `post` itself would charge again. The guard and merge do the work. -/
@[coder_level 2] theorem at_most_once (ready : Ready s p) (fs : List Fault) :
    let y := run s fs
    y.current = s.current ∧ (ids y).Nodup ∧
    s.bill.calls ≤ y.bill.calls ∧ y.bill.calls ≤ s.bill.calls + 1 ∧
    (y = s ∨ (y.paid = expected s p :: s.paid ∧ last y = some p.stamp.id ∧
      y.bill = Accounting.record s.bill (expected s p).call)) := by
  obtain ⟨valid,inc⟩ := history ready (.inl rfl) fs
  have nodup : (p.stamp.id :: ids s).Nodup := List.nodup_cons.mpr ⟨ready.2.2.2.2,ready.2.2.2.1⟩
  intro y
  have phases : Within s p y := valid
  change s.bill.calls ≤ y.bill.calls at inc
  refine ⟨?_,?_,inc,?_,?_⟩ <;> rcases phases with eq | eq | eq <;> rw [eq]
  all_goals first
    | rfl
    | exact nodup
    | exact ready.2.2.2.1
    | exact Nat.le_succ _
    | exact Nat.le_refl _
    | exact Or.inl rfl
    | exact Or.inr ⟨rfl,rfl,rfl⟩

@[coder_level 2] theorem finish (ready : Ready s p) (before after : List Fault) :
    run s (before ++ .success :: after) = done s p := by
  have valid := (history ready (.inl rfl) before).1
  have paid : (reopen (run s before) .success).state = done s p := by
    apply (one ready valid .success).2.2
    rcases valid with eq | eq | eq <;> rw [eq]
    · rw [open_eq ready]; rfl
    · rw [already (debit s p) p _ ready.1 ready.2.1 rfl]
    · rw [quiet _ _ rfl]
  unfold run; rw [List.foldl_append,List.foldl_cons]
  change run (reopen (run s before) .success).state after = _
  rw [paid]; exact idle rfl _

/-- A new, externally authorized payment may only follow a cleared image.
Its stamp is fresh by the host premise, not read out of the retired item. -/
@[coder_level 1] def pay (s : State) (stamp : Stamp) (usage : Usage) : Option State := do
  guard s.pending.isNone
  return post s ⟨stamp,s.current,usage⟩

@[coder_level 1] theorem pending_blocks (held : s.pending = some p) (stamp : Stamp) :
    pay s stamp u = none := by simp [pay,held,guard]

@[coder_level 2] theorem handoff (ready : Ready s p) (saved : p.basis = some t)
    (before after : List Fault) (stamp : Stamp) (fresh : stamp.id ∉ p.stamp.id :: ids s) :
    let y := run s (before ++ .success :: after)
    let old := Row.mk p.stamp t p.usage
    let next := Row.mk stamp s.current u
    y.current = s.current ∧ y.paid = old :: s.paid ∧ y.pending = none ∧
    y.generation = s.generation + 1 ∧ y.bill = Accounting.record s.bill old.call ∧
    (∀ f, reopen y f = ⟨y,none,false⟩) ∧
    ∃ z, pay y stamp u = some z ∧ z.current = s.current ∧ z.paid = next :: old :: s.paid ∧
      (ids z).Nodup ∧ z.bill = Accounting.record y.bill next.call ∧
      z.bill.calls = s.bill.calls + 2 ∧ ∀ fs, run z fs = z := by
  rw [finish ready]
  intro y old next
  have selected : expected s p = old := by simp [expected,saved,old]
  have eq : y = merge (post s old) := by unfold y done debit; rw [selected]
  rw [eq]
  exact ⟨rfl,rfl,rfl,rfl,rfl,fun f => quiet _ f rfl,post (merge (post s old)) next,
    rfl,rfl,rfl,List.nodup_cons.mpr ⟨fresh,List.nodup_cons.mpr ⟨ready.2.2.2.2,ready.2.2.2.1⟩⟩,
    rfl,rfl,idle rfl⟩

/-- A constructive logical producer. This does not authenticate a disk file
or assert that a provider sent the modeled label, rates, stamp or telemetry. -/
@[coder_level 1] def prepare (s : State) (stamp : Stamp) (usage : Usage) : Option State :=
  if s.pending.isSome then none else
    some {s with pending := some (capture s.generation stamp s.current usage)}

@[coder_level 2] theorem compatible (clear : s.pending = none) (nd : (ids s).Nodup)
    (stamp : Stamp) (fresh : stamp.id ∉ ids s) (valid : Usable u) (next : Tariff) :
    let image := capture s.generation stamp s.current u
    ∃ saved, prepare s stamp u = some saved ∧ saved.current = s.current ∧
      saved.bill = s.bill ∧ saved.paid = s.paid ∧ Ready {saved with current := next} image ∧
      expected {saved with current := next} image = ⟨stamp,s.current,u⟩ := by
  intro image
  exact ⟨{s with pending := some image},by simp [prepare,clear,image],rfl,rfl,rfl,
    ⟨rfl,rfl,valid,nd,fresh⟩,rfl⟩

/-- Unlike a rate substitution, changing the current route cannot change
the price or model of an explicitly saved pending item. -/
@[coder_level 2] theorem independent (s : State) (p : Pending) (saved : p.basis = some t)
    (other : Tariff) :
    expected {s with current := other} p = expected s p ∧
    (debit {s with current := other} p).bill = (debit s p).bill ∧
    (debit {s with current := other} p).current = other := by
  simp [expected,debit,post,saved]

/-- Changing the external scope between retries changes the restored
scope, but neither the attempted row nor the durable effect. This law
requires the basis-present branch; it is false for legacy fallback. -/
@[coder_level 2] theorem switch (ready : Ready s p) (saved : p.basis = some t)
    (valid : Within s p x) (other : Tariff) (f : Fault) :
    let result := reopen x f
    reopen {x with current := other} f =
      {result with state := {result.state with current := other}} := by
  dsimp only
  rcases valid with eq | eq | eq <;> subst x
  · have changed : Ready {s with current := other} p :=
      ⟨ready.1,ready.2.1,ready.2.2.1,ready.2.2.2.1,ready.2.2.2.2⟩
    rw [open_eq changed,open_eq ready]
    cases f <;> simp [expected,saved,done,debit,merge,post]
  · rw [already {debit s p with current := other} p f ready.1 ready.2.1 rfl,
      already (debit s p) p f ready.1 ready.2.1 rfl]
    rfl
  · rw [quiet {done s p with current := other} f rfl,quiet (done s p) f rfl]

@[coder_level 2] def refresh (s : State) (opens : List (Tariff × Fault)) :=
  opens.foldl (fun y o => (reopen {y with current := o.1} o.2).state) s

@[coder_level 2] theorem changes (ready : Ready s p) (saved : p.basis = some t)
    (valid : Within s p x) (opens : List (Tariff × Fault)) (start : Tariff) :
    refresh {x with current := start} opens =
      {run x (opens.map Prod.snd) with current := opens.foldl (fun _ o => o.1) start} := by
  induction opens generalizing x start with
  | nil => rfl
  | cons o os ih =>
    change refresh (reopen {x with current := o.1} o.2).state os =
      {run (reopen x o.2).state (os.map Prod.snd) with current := os.foldl (fun _ z => z.1) o.1}
    rw [switch t ready saved valid o.1 o.2]
    exact ih (one ready valid o.2).1 o.1

@[coder_level 2] theorem latest (ready : Ready s p) (saved : p.basis = some t)
    (attempts : List (Tariff × Fault)) (current : Tariff) (stamp : Stamp)
    (fresh : stamp.id ∉ p.stamp.id :: ids s) :
    let y := refresh s (attempts ++ [(current,.success)])
    y.current = current ∧ y.paid = ⟨p.stamp,t,p.usage⟩ :: s.paid ∧ y.pending = none ∧
    ∃ z, pay y stamp u = some z ∧ z.paid = ⟨stamp,current,u⟩ :: y.paid ∧
      (ids z).Nodup ∧ z.bill = Accounting.record
        (Accounting.record s.bill (receipt t p.usage).call) (receipt current u).call := by
  intro y
  have result : y = {done s p with current} := by
    have h := changes t ready saved (.inl rfl) (attempts ++ [(current,.success)]) s.current
    rw [List.map_append,List.map_cons,List.map_nil,List.foldl_append] at h
    change y = {run s (attempts.map Prod.snd ++ [.success]) with current} at h
    rw [finish ready (attempts.map Prod.snd) []] at h
    exact h
  have row : expected s p = ⟨p.stamp,t,p.usage⟩ := by simp [expected,saved]
  rw [result,done,debit,row]
  refine ⟨rfl,rfl,rfl,post _ ⟨stamp,current,u⟩,?_,rfl,?_,rfl⟩
  · rfl
  · exact List.nodup_cons.mpr ⟨fresh,List.nodup_cons.mpr ⟨ready.2.2.2.2,ready.2.2.2.1⟩⟩

/-- `Image` stores normalized charge, not the pricing basis. The volatile
update can differ on the live side without changing this debit projection. -/
@[coder_level 2] def job (c : Session.Config) (source : Session.State) (base : Journal.Ledger)
    (p : Pending) (tariff : Tariff) (update : Goal.Update) : Recovery.Job :=
  ⟨c,source,{receipt tariff p.usage with update},p.stamp.id,base⟩

@[coder_level 3] theorem image_bridge (ready : Ready s p) (saved : p.basis = some t)
    (c : Session.Config) (source : Session.State) (base : Journal.Ledger)
    (gen : base.generation = p.generation) (active : source.goal.status = .active)
    (same : source.bill = s.bill) (update : Goal.Update) (k : Recovery.Cut)
    (before after : List Fault) :
    let j := job c source base p t update
    let i := Image.capture j
    let d := Image.load c (Recovery.interrupt j k) i
    let y := run s (before ++ .success :: after)
    i.stamp = p.stamp.id ∧ i.generation = s.generation ∧
    i.readsMeasured = p.usage.reads.isSome ∧ i.charge = (price t p.usage).charge ∧
    d.session.bill = y.bill ∧ d.session.goal.used = source.goal.used + (receipt t p.usage).amount.getD 0 ∧
    d.billing.last = last y ∧ d.billing.entries = 1 ∧ d.billing.meter.known = i.charge.isSome ∧
    (∀ other, Image.load c d other = d) := by
  intro j i d y
  have normalized : d = Recovery.settled j k := Image.sufficient j k
  have use := Recovery.usage_once j k active
  rw [Recovery.normalize] at use
  have eq : y = merge (post s ⟨p.stamp,t,p.usage⟩) := by
    unfold y; rw [finish ready]; simp [done,debit,expected,saved]
  rw [normalized,eq]
  refine ⟨rfl,gen.trans ready.2.1.symm,rfl,rfl,?_,use.1,rfl,rfl,use.2.2,Image.closed j k⟩
  rw [use.2.1]
  change Accounting.record source.bill _ = Accounting.record s.bill _
  rw [same]; rfl

/-- Exact measured provider-cache evidence determines the local charge. A larger quote is kept for protection, not double billed. -/
@[coder_level 1] theorem exact_charge {n amount : Nat} (known : u.reads = some n)
    (published : t.fallback = false) (cost : ProviderCache.charge (request t u) = some amount) :
    (receipt t u).call.charge = some (amount * 1000) := by
  rw [measured t u known published,cost]; rfl

@[coder_level 3] theorem priced_pair (ready : Ready s p) (saved : p.basis = some t)
    (before after : List Fault) (stamp : Stamp) (fresh : stamp.id ∉ p.stamp.id :: ids s)
    {h k a b : Nat} (firstReads : p.usage.reads = some h) (secondReads : u.reads = some k)
    (published : t.fallback = false) (current : s.current.fallback = false)
    (old : ProviderCache.charge (request t p.usage) = some a)
    (new : ProviderCache.charge (request s.current u) = some b) :
    let y := run s (before ++ .success :: after)
    ProviderCache.total [request t p.usage,request s.current u] = some (a+b) ∧
    ∃ z, pay y stamp u = some z ∧
      (z.paid.take 2).map (fun r => (r.stamp,r.tariff.model,r.call.charge)) =
        [(stamp,s.current.model,some (b*1000)),(p.stamp,t.model,some (a*1000))] ∧
      z.bill.calls = s.bill.calls + 2 ∧
      s.bill.cost + s.bill.extra + max (a*1000) (p.usage.reported.getD 0 * 1000) +
        max (b*1000) (u.reported.getD 0 * 1000) ≤ z.bill.cost + z.bill.extra := by
  intro y
  obtain ⟨_,_,_,_,bill,_,z,hit,_,rows,_,later,calls,_⟩ := handoff t u ready saved before after stamp fresh
  have first := exact_charge t p.usage firstReads published old
  have second := exact_charge s.current u secondReads current new
  refine ⟨by simp [ProviderCache.total,List.mapM_cons,old,new],z,hit,?_,calls,?_⟩
  · rw [rows]; simp [Row.call,first,second]
  · have lower := protection t p.usage s.bill
    have higher := protection s.current u y.bill
    change y.bill = Accounting.record s.bill (receipt t p.usage).call at bill
    change z.bill = Accounting.record y.bill (receipt s.current u).call at later
    dsimp only at lower higher
    rw [← bill,first] at lower
    rw [← later,second] at higher
    exact Nat.le_trans (Nat.add_le_add_right lower _) higher

namespace Demo

/-- Matches the edited pending fixture's model and four per-million rates,
with the normalized double short-write rate for extended writes. The later
local price is synthetic and deliberately distinguishable on the same usage. -/
@[coder_level 0] def temporary : Tariff :=
  {model := "temporary", provider := "responses", rates := [10,2,12,24,30],
   window := some 32000, inputLimit := some 24000, auth := some "api_key"}
@[coder_level 0] def localRate : Tariff :=
  {model := "local", provider := "responses", rates := [4,1,6,12,8],
   window := some 64000, inputLimit := some 48000, auth := some "chatgpt"}
@[coder_level 0] def warm : Usage := ⟨10000,some 5000,0,0,1000,none⟩
@[coder_level 0] def missing := {warm with reads := none}
@[coder_level 0] def cold := {warm with reads := some 0}
@[coder_level 0] def quoted := {warm with reported := some 120000}
@[coder_level 0] def old : Stamp := ⟨701,41⟩
@[coder_level 0] def newer : Stamp := ⟨702,98⟩
@[coder_level 1] def initial : State := {current := temporary,generation := 12}
@[coder_level 1] def image (usage : Usage) := capture 12 old temporary usage
@[coder_level 1] def input (usage : Usage) : State :=
  {initial with pending := some (image usage), current := localRate}

@[coder_level 2] theorem producer :
    (∃ a, prepare initial old warm = some a ∧ {a with current := localRate} = input warm) ∧
    Ready (input warm) (image warm) ∧ temporary.model ≠ localRate.model ∧
    temporary.rates ≠ localRate.rates ∧ old.id ≠ newer.id := by
  refine ⟨⟨_,rfl,rfl⟩,⟨rfl,rfl,?_,by simp [ids,input,initial],by simp [ids,input,initial]⟩,
    by decide,by decide,by decide⟩
  unfold Usable Pricing.Valid; decide

/-- Exercised through the actual `reopen` and `pay` definitions, not by
constructing a target ledger. -/
@[coder_level 2] def observations (usage : Usage) (base : Option Tariff) :=
  let s := {input usage with pending := some {image usage with basis := base}}
  let first := reopen s .success
  let second := reopen first.state .success
  let next := pay second.state newer warm
  (first.attempted, first.state.current, first.state.pending.isNone,
    Accounting.row first.state.bill, second.attempted, Accounting.row second.state.bill,
    next.map (fun z => (z.paid,Accounting.row z.bill,z.current,z.generation)))

@[coder_level 3] theorem witness :
    observations warm (some temporary) =
      (some ⟨old,temporary,warm⟩,localRate,true,[1,10000,5000,1000,90000000,0,1,1],none,
        [1,10000,5000,1000,90000000,0,1,1],
        some ([⟨newer,localRate,warm⟩,⟨old,temporary,warm⟩],
          [2,20000,10000,2000,123000000,0,1,1],localRate,13)) ∧
    Pricing.split (counts warm) = some [5000,5000,0,0] ∧
    ProviderCache.total [request temporary warm,request localRate warm] = some 123000 ∧
    (receipt temporary warm).call.charge = some 90000000 ∧
    (receipt localRate warm).call.charge = some 33000000 ∧
    observations warm (some temporary) ≠ observations warm (some localRate) := by
  refine ⟨?_,by decide,by decide,by decide,by decide,?_⟩
  · repeat' first | apply Prod.ext | decide
  intro eq
  have models := congrArg (fun x => x.1.map (fun row => row.tariff.model)) eq
  exact (show some "temporary" ≠ some "local" by decide) models

/-- An explicit bridge instance for arbitrary retries, not just the sample schedule. -/
@[coder_level 2] theorem pair (before after : List Fault) :
    let y := run (input warm) (before ++ .success :: after)
    ∃ z, pay y newer warm = some z ∧
      (z.paid.take 2).map (fun r => (r.stamp,r.tariff.model,r.call.charge)) =
        [(newer,"local",some 33000000),(old,"temporary",some 90000000)] ∧
      z.bill.calls = 2 ∧ 123000000 ≤ z.bill.cost + z.bill.extra := by
  have fresh : newer.id ∉ (image warm).stamp.id :: ids (input warm) := by decide
  exact (priced_pair temporary warm producer.2.1 rfl before after newer fresh
    (h := 5000) (k := 5000) (a := 90000) (b := 33000) rfl rfl rfl rfl rfl rfl).2

@[coder_level 2] def audit (faults : List Fault) :=
  let y := run (input warm) faults
  (y.current,y.generation,y.pending.map Pending.stamp,ids y,last y,y.bill.calls,y.bill.cost)

@[coder_level 2] theorem errors :
    audit [.beforeCommit,.beforeCommit] = (localRate,12,some old,[],none,0,0) ∧
    audit [.beforeCommit,.afterCommit] = (localRate,12,some old,[701],some 701,1,90000000) ∧
    audit [.afterCommit,.success,.success] = (localRate,13,none,[701],some 701,1,90000000) ∧
    (reopen (input warm) .beforeCommit).failed = true ∧
    (reopen (input warm) .afterCommit).failed = true ∧
    (reopen (input warm) .success).failed = false ∧
    (reopen (input warm) .afterCommit).attempted = some ⟨old,temporary,warm⟩ ∧
    (reopen (reopen (input warm) .afterCommit).state .success).attempted = none := by
  repeat' first | apply And.intro | decide

/-- Exact provider-cache evidence, the main usage ledger and a protected
spending limit are three different observations. -/
@[coder_level 3] def reading (tariff : Tariff) (usage : Usage) :=
  let fromDisk := {input usage with pending := some {image usage with basis := some tariff}}
  let result := reopen fromDisk .success
  let bill := result.state.bill
  let r := receipt tariff usage
  (r.cacheMeasured,r.call.counted,ProviderCache.total [request tariff usage],r.call.charge,
    Accounting.publish bill.priced bill.cost,Accounting.publish bill.priced (bill.cost + bill.extra))

@[coder_level 3] theorem distinct :
    reading temporary cold = (true,true,some 130000,some 130000000,some 130000000,some 130000000) ∧
    reading temporary missing = (false,true,none,some 130000000,some 130000000,some 130000000) ∧
    reading temporary quoted = (true,true,some 90000,some 90000000,some 90000000,some 120000000) ∧
    reading {temporary with fallback := true} quoted =
      (true,true,some 90000,some 120000000,some 120000000,some 120000000) ∧
    reading {temporary with rates := []} missing = (false,true,none,none,none,none) ∧
    reading {temporary with rates := []} {missing with reported := some 75} =
      (false,true,none,some 75000,some 75000,some 75000) := by
  repeat' first | apply And.intro | decide

@[coder_level 2] theorem boundaries :
    observations warm none = observations warm (some localRate) ∧
    observations warm none ≠ observations warm (some temporary) ∧
    (reopen {input warm with generation := 13} .success).attempted = none ∧
    (reopen {input warm with generation := 13} .success).state.bill.calls = 0 ∧
    (reopen {input warm with generation := 13} .success).state.pending.isNone ∧
    (pay (input warm) newer warm).isNone ∧
    let charged := (reopen (input warm) .afterCommit).state
    let retimed := {image warm with stamp := {old with timestamp := 999}}
    (reopen {charged with pending := some retimed} .success).attempted = none ∧
    (reopen {charged with pending := some retimed} .success).state.paid = [⟨old,temporary,warm⟩] := by
  refine ⟨rfl,?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  intro eq
  have models := congrArg (fun x => x.1.map (fun row => row.tariff.model)) eq
  exact (show some "local" ≠ some "temporary" by decide) models

/-- Keeping the label alone is insufficient when a catalog is refreshed.
The temporary row is still priced by its original rates after an error. -/
@[coder_level 2] theorem same_label :
    let changed := {localRate with model := temporary.model}
    let start := {input warm with current := changed}
    let y := refresh start [(changed,.beforeCommit),(changed,.afterCommit),(localRate,.success)]
    changed.model = temporary.model ∧ changed.rates ≠ temporary.rates ∧
    (receipt changed warm).call.charge = some 33000000 ∧
    y.paid = [⟨old,temporary,warm⟩] ∧ y.current = localRate ∧
    y.bill.cost = 90000000 ∧ y.bill.calls = 1 := by
  dsimp only
  repeat' first | apply And.intro | decide

/-- Exercise both write classes, not just a read discount. Invalid overlap
is not a valid pending input to the well-formed handoff. -/
@[coder_level 2] theorem writes :
    let u : Usage := ⟨100,some 80,5,2,7,none⟩
    let bad := {u with extended := 6}
    Pricing.split (counts u) = some [15,80,3,2] ∧
    ProviderCache.charge (request temporary u) = some 604 ∧
    (receipt temporary u).call.charge = some 604000 ∧
    Pricing.split (counts bad) = none ∧ (receipt temporary bad).call.counted = false ∧
    (receipt temporary bad).call.charge = none := by decide

end Demo
end Coder.System.Basis
