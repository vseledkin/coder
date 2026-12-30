import Coder.ScopeCatalog
import Coder.System.Levels

/-! Focus while a desktop owns a stable private window lock. Versions are
logical modification times, not elapsed time. No assumption that every
request gets a separate scan, or that a scan succeeds. -/
namespace Coder.System.Focus
open ScopeCatalog

@[coder_level 1] structure Lease where
  inode : Nat
  bytes : Nat := 0
  version : Nat := 0
  seen : Nat := 0
  deriving DecidableEq

@[coder_level 1] structure Probe where
  homePrivate : Bool := true
  filePrivate : Bool := true
  single : Bool := true

@[coder_level 1] def lock (l : Lease) (p : Probe) : Lock :=
  if p.homePrivate && p.filePrivate && p.single && l.bytes == 0 then .held else .invalid

@[coder_level 1] def signal (l : Lease) (p : Probe) : Lease :=
  if (activate (lock l p)).2 = .refresh then { l with version := l.version + 1 } else l

@[coder_level 0] def requested (l : Lease) := decide (l.version ≠ l.seen)

@[coder_level 0] def take (l : Lease) : Lease := { l with seen := l.version }

@[coder_level 2] theorem window (l : Lease) (p : Probe) :
    (activate (lock l p)).2 ≠ .openViewer ∧
    (signal l p).inode = l.inode ∧ (signal l p).bytes = l.bytes ∧
    ((activate (lock l p)).2 = .unavailable → signal l p = l) ∧
    ((activate (lock l p)).2 = .refresh → (signal l p).version = l.version + 1) := by
  unfold signal lock
  split <;> simp [activate]

-- Only the focus-triggered scan queue is modeled. A scan result (including
-- disconnection) discharges an attempt, not a promise of fresh rows.
@[coder_level 1] structure Queue where
  pending : Bool := false
  again : Bool := false

@[coder_level 1] def refresh (q : Queue) : Queue :=
  if q.pending then {q with again := true} else {q with pending := true}

@[coder_level 1] def finish (q : Queue) : Queue :=
  if q.pending then ⟨q.again,false⟩ else q

-- Ghost generations: last request covered by a started scan, and by a
-- retired attempt. One scan may serve multiple earlier requests.
@[coder_level 2] structure State where
  lease : Lease
  queue : Queue := {}
  started : Nat
  retired : Nat

@[coder_invariant, coder_level 3] def Valid (s : State) : Prop :=
  s.retired ≤ s.started ∧ s.started ≤ s.lease.seen ∧ s.lease.seen ≤ s.lease.version ∧
  (s.queue.pending = true ↔ s.retired < s.started) ∧
  (s.queue.again = true ↔ s.started < s.lease.seen) ∧
  (s.queue.again = true → s.queue.pending = true)

@[coder_level 1] inductive Event | call (probe : Probe) | poll (statOk : Bool) | result

@[coder_level 3] def step (s : State) : Event → State
  | .call p => {s with lease := signal s.lease p}
  | .poll ok =>
    if ok && requested s.lease then
      {s with lease := take s.lease, queue := refresh s.queue,
              started := if s.queue.pending then s.started else s.lease.version}
    else s
  | .result =>
    if s.queue.pending then
      {s with queue := finish s.queue, retired := s.started,
              started := if s.queue.again then s.lease.seen else s.started}
    else s

@[coder_level 3] def acquire (l : Lease) : State := ⟨take l,{},l.version,l.version⟩

@[coder_level 3] theorem initial (l : Lease) : Valid (acquire l) := by
  simp [acquire,Valid,take]

@[coder_level 3] theorem preserve (s : State) (v : Valid s) (e : Event) :
    Valid (step s e) ∧ (step s e).lease.inode = s.lease.inode ∧
    (step s e).lease.bytes = s.lease.bytes ∧ s.retired ≤ (step s e).retired ∧
    s.lease.version ≤ (step s e).lease.version := by
  unfold Valid at *
  cases e with
  | call p =>
    simp only [step,signal]
    split
    · exact ⟨⟨v.1,v.2.1,Nat.le.step v.2.2.1,v.2.2.2⟩,rfl,rfl,Nat.le_refl _,Nat.le_succ _⟩
    · exact ⟨v,rfl,rfl,Nat.le_refl _,Nat.le_refl _⟩
  | poll ok =>
    simp only [step,requested,Bool.and_eq_true,decide_eq_true_eq]
    split
    · cases h : s.queue.pending <;> cases a : s.queue.again <;> simp [take,refresh,h,a] at * <;> omega
    · exact ⟨v,rfl,rfl,Nat.le_refl _,Nat.le_refl _⟩
  | result =>
    cases h : s.queue.pending
    · simpa [step,h] using v
    · cases a : s.queue.again <;> simp [step,finish,h,a] at * <;> omega

@[coder_level 3] theorem history (s : State) (v : Valid s) (xs : List Event) :
    let t := xs.foldl step s
    Valid t ∧ t.lease.inode = s.lease.inode ∧ t.lease.bytes = s.lease.bytes ∧
    s.retired ≤ t.retired ∧ s.lease.version ≤ t.lease.version := by
  induction xs generalizing s with
  | nil => exact ⟨v,rfl,rfl,Nat.le_refl _,Nat.le_refl _⟩
  | cons e es ih =>
    obtain ⟨next,i,b,r,g⟩ := preserve s v e
    obtain ⟨ok,i',b',r',g'⟩ := ih _ next
    exact ⟨ok,i'.trans i,b'.trans b,Nat.le_trans r r',Nat.le_trans g g'⟩

-- Pending work can reside in the timestamp, a running scan, or the
-- coalesced successor. An unreadable timestamp is not an acknowledgment.
@[coder_level 3] theorem outstanding (s : State) (v : Valid s) :
    (s.retired < s.lease.version ↔ s.queue.pending = true ∨ requested s.lease = true) ∧
    step s (.poll false) = s := by
  refine ⟨?_,rfl⟩
  obtain ⟨a,b,c,p,q,h⟩ := v
  rw [p,requested,decide_eq_true_eq]
  have more : s.started < s.lease.seen → s.retired < s.started := p.mp ∘ h ∘ q.mpr
  omega

@[coder_level 3] theorem drain (s : State) (v : Valid s) :
    let t := step (step (step s (.poll true)) .result) .result
    t.retired = s.lease.version ∧ t.queue.pending = false ∧ t.queue.again = false ∧
    requested t.lease = false := by
  have tick := (preserve s v (.poll true)).1
  have clear : ∀ u : State, Valid u → u.lease.seen = u.lease.version →
      let t := step (step u .result) .result
      t.retired = u.lease.version ∧ t.queue.pending = false ∧ t.queue.again = false ∧
      requested t.lease = false := by
    intro u ok seen
    cases h : u.queue.pending <;> cases a : u.queue.again <;>
      simp [Valid,step,h,a,finish,requested,seen] at * <;> omega
  have done := clear _ tick (by simp [step,requested,take]; split <;> simp_all)
  have same : (step s (.poll true)).lease.version = s.lease.version := by
    simp only [step]; split <;> rfl
  rw [same] at done
  exact done

@[coder_level 3] def rows (s : State) (ds : List Directory) := catalog s.queue.pending ds

@[coder_level 3] theorem output (s : State) (v : Valid s) (ds : List Directory)
    (replace : Directory → PrivateFields) :
    rows s (ds.map fun d => {d with other := replace d}) = rows s ds ∧
    (rows s ds).length ≤ 100 ∧
    (∀ r ∈ rows s ds, s.retired < s.lease.version ∧ ∃ d ∈ ds, inspect d = some r) := by
  refine ⟨privacy _ _ _, bound _ _, ?_⟩
  intro r member
  cases h : s.queue.pending with
  | false => simp [rows,h,on_demand] at member
  | true =>
    rw [rows,h] at member
    exact ⟨(outstanding s v).1.mpr (.inl h),provenance ds r member⟩

-- Requests are edges, not a queue of session identifiers. For one
-- uninterrupted owner, acknowledge the latest edge once and only once.
@[coder_level 2] def accepted (l : Lease) (ps : List Probe) : Nat :=
  (ps.filter fun p => decide ((activate (lock l p)).2 = .refresh)).length

@[coder_level 2] theorem counted (l : Lease) (ps : List Probe) :
    ps.foldl signal l = {l with version := l.version + accepted l ps} := by
  induction ps generalizing l with
  | nil => simp [accepted]
  | cons p ps ih =>
    rw [List.foldl_cons,ih]
    unfold signal
    split <;> rename_i h <;> simp [accepted,h] <;> simp [lock] <;> omega

@[coder_level 2] theorem coalesced (l : Lease) (ps : List Probe) :
    let t := ps.foldl signal (take l)
    (requested t = true ↔ 0 < accepted l ps) ∧ requested (take t) = false ∧
    t.bytes = l.bytes ∧ t.inode = l.inode := by
  rw [counted]
  simp [requested,take,accepted,lock]

@[coder_level 3] theorem queued (l : Lease) (empty : l.bytes = 0) :
    let first := step (step (acquire l) (.call {})) (.poll true)
    let both := step (step first (.call {})) (.poll true)
    both.queue.again = true ∧ (step both .result).queue.pending = true ∧
    (step both .result).retired < both.lease.version ∧
    (step (step both .result) .result).retired = both.lease.version := by
  simp [step,acquire,signal,activate,lock,empty,refresh,take,requested,finish]

-- Route by the bound directory, not by the caller's current selection.
-- This assumes distinct, stable homes; it is not a proof about path aliases.
@[coder_level 2] def send (homes : Nat → Lease) (i : Nat) (p : Probe) (j : Nat) : Lease :=
  if j = i then signal (homes j) p else homes j

@[coder_level 2] theorem separate (homes : Nat → Lease) (i j : Nat) (ne : j ≠ i)
    (ps : List Probe) :
    let t := ps.foldl (fun h p => send h i p) homes
    t i = ps.foldl signal (homes i) ∧ t j = homes j := by
  induction ps generalizing homes with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih => simpa [send,ne] using ih (send homes i p)

-- A successful CLI probe on a free lock returns false. It does not
-- acquire an exclusive lease or decide whether a viewer can be launched.
@[coder_level 1] def probe : Lock → Option Bool
  | .free => some false
  | .held => some true
  | .invalid => none

@[coder_level 2] theorem route (l : Lease) (p : Probe) :
    (probe (lock l p) = some true ↔ (signal l p).version = l.version + 1) ∧
    (probe (lock l p) = none ↔ signal l p = l) ∧ probe .free = some false := by
  cases l
  unfold signal lock
  split <;> simp [activate,probe]

-- A new owner samples the current timestamp. Events that the old owner
-- had not consumed do not survive as new requests, even on the same inode.
@[coder_level 2] theorem resample (l : Lease) (ps : List Probe) :
    let t := ps.foldl signal (take l)
    let u := (acquire t).lease
    u.inode = l.inode ∧ u.bytes = l.bytes ∧ requested u = false ∧
    (0 < accepted l ps → requested t = true) ∧
    (l.bytes = 0 → requested (signal u {}) = true) := by
  have h := coalesced l ps
  refine ⟨h.2.2.2,h.2.2.1,h.2.1,h.1.mpr,?_⟩
  intro empty
  have again (a : Lease) (ok : a.bytes = 0) :
      requested (signal (acquire a).lease {}) = true := by
    simp [acquire,signal,lock,activate,requested,take,ok]
  exact again _ (h.2.2.1.trans empty)

-- `show` starts a scan without changing the lock. Embed its obligation
-- by offsetting both logical clock coordinates once. This does not write
-- a timestamp: equality and subsequent relative changes are preserved.
@[coder_level 0] def shift (l : Lease) : Lease :=
  {l with version := l.version + 1, seen := l.seen + 1}

@[coder_level 2] theorem offset (l : Lease) (p : Probe) :
    requested (shift l) = requested l ∧ take (shift l) = shift (take l) ∧
    signal (shift l) p = shift (signal l p) := by
  simp [shift,requested,take,signal,lock]
  split <;> rfl

@[coder_level 3] def sessions (l : Lease) : State :=
  ⟨shift (take l),refresh {},l.version + 1,l.version⟩

@[coder_level 3] theorem startup (l : Lease) :
    Valid (sessions l) ∧ requested (sessions l).lease = false ∧
    (sessions l).queue.pending = true ∧
    step (sessions l) .result = acquire (shift l) := by
  simp [sessions,Valid,step,acquire,shift,take,requested,refresh,finish]

-- Even when the first scan is already busy at startup, a burst of calls
-- neither loses accepted work nor repeats a refusal. One result cannot
-- retire that burst, because the first scan predated every call in it.
@[coder_level 3] theorem burst (l : Lease) (ps : List Probe) :
    let start := sessions l
    let s := (ps.map Event.call).foldl step start
    let t := step s (.poll true)
    Valid s ∧ s.lease.version = start.lease.version + accepted l ps ∧
    (t.queue.again = true ↔ 0 < accepted l ps) ∧
    ((step t .result).retired < s.lease.version ↔ 0 < accepted l ps) ∧
    (step (step t .result) .result).retired = s.lease.version := by
  have run (s : State) : (ps.map Event.call).foldl step s =
      {s with lease := ps.foldl signal s.lease} := by
    induction ps generalizing s with
    | nil => rfl
    | cons p ps ih => simp [step,ih]
  have ok := (history (sessions l) (startup l).1 (ps.map Event.call)).1
  refine ⟨ok,?_,?_,?_,(drain _ ok).1⟩ <;>
    rw [run,counted] <;> simp [sessions,step,shift,take,refresh,accepted,lock,requested,finish]
  all_goals split <;> simp_all <;> omega

@[coder_level 0] def probes : List (List Probe) :=
  let dir : Probe := {homePrivate := false}
  [[],[{}],[{},{}],[{},dir],[dir],[{filePrivate := false}],[{single := false}]]

@[coder_level 3] def row (ps : List Probe) (n : Nat) : List Nat :=
  let base := fun i => (acquire {inode := i}).lease
  let t := ps.foldl (fun h p => send h 0 p) base
  let a := t 0
  let b := t 1
  let next := fun i => if i = 0 then (acquire a).lease else take (t i)
  let retried := send next 0 {}
  let bad := ps.filter fun p => decide ((activate (lock (base 0) p)).2 = .unavailable)
  [n, accepted (base 0) ps, bad.length, (decide ((base 0).version < a.version)).toNat,
   (requested a).toNat, (requested (take a)).toNat, (requested b).toNat,
   (decide (a.bytes = 0)).toNat, (decide (a.inode = (base 0).inode)).toNat,
   (probe .free).getD false |>.toNat, (requested (next 0)).toNat,
   ((probe (lock (next 0) {})).getD false).toNat,
   (requested (retried 0)).toNat, (requested (retried 1)).toNat]

end Coder.System.Focus

open Coder.System.Focus in
@[coder_level 3] def Coder.windowFocus : List (List Nat) :=
  probes.zipIdx.map fun (ps,n) => row ps n
