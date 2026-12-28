import Coder.System.Composition
import Coder.Sigil.Goal
import Coder.Accounting

/-! One explicitly submitted foreground goal. This slice has no transport
retry or shell. A ticket is a logical model call, not a billable HTTP retry.
The run and session IDs are distinct. The first call needs submission, not
an invented finalized answer. Later calls consume the current view. -/
namespace Coder.System.Session
open Sigil

@[coder_level 1] structure Config where
  owner : Nat
  run : Nat
  objective : Nat
  budget : Option Nat
  limit : Nat
  cap : Option Nat := none

@[coder_level 1] structure State where
  goal : Goal.State
  tickets : Ledger
  bill : Accounting.Ledger := {}
  pending : Bool := false
  view : Option Nat := none
  queued : Bool := false
  cancelled : Bool := false
  estimated : Bool := false

@[coder_level 1] def initial (c : Config) : State :=
  { goal := {objective := c.objective, budget := c.budget, turn := 0}, tickets := ⟨c.limit, []⟩ }

@[coder_level 1] structure Receipt where
  counts : Option Pricing.Counts
  output : Option Nat
  charge : Option Nat
  update : Goal.Update
  -- Already normalized, in ledger units. A quote can exceed the local charge.
  quote : Option Nat := none
  readsMeasured : Bool := true

-- A missing read sample is an upper bound on new input, not a measured
-- cache miss. Reject invalid partitions independently of missing output.
@[coder_level 1] def Receipt.sample (r : Receipt) : Option Pricing.Counts := do
  let raw ← r.counts
  let c := if r.readsMeasured then raw else {raw with cached := 0}
  let _ ← Pricing.split c
  return c

@[coder_level 1] def Receipt.cacheMeasured (r : Receipt) :=
  r.sample.any fun c => r.readsMeasured || c.input == 0

@[coder_level 1] def Receipt.amount (r : Receipt) : Option Nat := do
  let c ← r.sample
  Goal.units c (← r.output)

@[coder_level 1] def Receipt.call (r : Receipt) : Accounting.Call :=
  { input := (r.counts.map (·.input)).getD 0, cached := (r.sample.map (·.cached)).getD 0,
    output := r.output.getD 0, counted := r.amount.isSome, charge := r.charge, quote := r.quote.getD 0 }

@[coder_level 1] def spent (s : State) := Accounting.publish s.bill.priced (s.bill.cost + s.bill.extra)

@[coder_level 1] def gate (c : Config) (s : State) : SigilGoal.Gate :=
  ⟨c.owner, s.view, s.bill.calls, c.limit, s.queued, s.cancelled, c.cap, spent s⟩

-- Site 0 denotes the unique model request site in this projection.
@[coder_level 0] def key (c : Config) (serial : Nat) : Visit := ⟨c.run, c.owner, 0, serial⟩

@[coder_level 0] def fresh (c : Config) (s : State) := key c (s.bill.calls + 1)

def ticket (c : Config) (s : State) : Option Ledger :=
  let a : Activation := ⟨fresh c s, []⟩
  if s.pending then none else
  if s.bill.calls = 0 then
    if SigilGoal.allowed s.goal (gate c s) then claim s.tickets ⟨[a.visit], fun _ => none⟩ a else none
  else SigilGoal.ask s.goal (gate c s) s.tickets (fun _ => none) a

@[coder_level 1] inductive Event where
  | send (id : Visit)
  | post (id : Visit) (r : Receipt)
  | enqueue | cancel

def dispatched (s : State) (l : Ledger) : State :=
  {s with
    tickets := l, pending := true, view := (SigilQueue.delivery (s.view, 0) .beginTurn).1,
    goal := {s.goal with turn := s.goal.turn + 1}}

def posted (c : Config) (s : State) (r : Receipt) : State :=
  {s with
    bill := Accounting.record s.bill r.call, pending := false,
    view := (SigilQueue.delivery (s.view, 0) (.finalized c.owner)).1,
    estimated := s.estimated || (s.goal.status == .active && (!r.cacheMeasured || r.amount.isNone)),
    goal := Goal.settle s.goal r.amount r.update}

-- None means rejection, not silent successful work. Cancellation and queue
-- arrival inhibit new sends, but a pending response can still be settled.
def step (c : Config) (s : State) : Event → Option State
  | .send id => if id = fresh c s then (ticket c s).map (dispatched s) else none
  | .post id r => if s.pending && id == fresh c s then some (posted c s r) else none
  | .enqueue => some {s with queued := true}
  | .cancel => some {s with cancelled := true}

-- Independent of ticket: explicit requirements at the observable boundary.
def Permit (c : Config) (s : State) : Event → Prop
  | .send id => id = fresh c s ∧ id ∉ s.tickets.used ∧ s.pending = false ∧
    (s.bill.calls = 0 ∨ s.view = some c.owner) ∧ s.goal.status = .active ∧
    s.bill.calls < c.limit ∧ s.queued = false ∧ s.cancelled = false ∧
    Spending.policy c.cap (spent s) = .allow
  | .post id _ => s.pending = true ∧ id = fresh c s ∧ s.tickets.used.head? = some id
  | .enqueue | .cancel => True

@[coder_invariant, coder_level 3] def Joined (c : Config) (s : State) : Prop :=
  s.goal.turn = s.tickets.used.length ∧
  s.tickets.used.length = s.bill.calls + s.pending.toNat ∧
  s.view = (if s.pending || s.bill.calls == 0 then none else some c.owner) ∧
  (s.pending = true → s.tickets.used.head? = some (fresh c s))

@[coder_invariant, coder_level 2] def GoalValid (c : Config) (g : Goal.State) : Prop :=
  g.objective = c.objective ∧ g.budget = c.budget ∧
    (g.status = .active → ∀ n ∈ g.budget, g.used < n)

@[coder_level 1] def Admissible (c : Config) := ∀ n ∈ c.budget, 0 < n

def machine (c : Config) : Machine State Event where
  init := fun s => s = initial c ∧ Admissible c
  step := fun s e t => step c s e = some t
  valid := fun s => GoalValid c s.goal ∧ Sigil.Valid c.limit s.tickets ∧ Joined c s
  permitted := Permit c

end Coder.System.Session
