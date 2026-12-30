import Coder.Agent
import Coder.Spending
import Coder.System.Composition

/-! A single local agent instance. Host identity is object identity, not
working-directory equality. The identity argument to setup and run is a
non-null object. Async completions are responses to the unique pending call.
No assumption that a failed upload or exec reversed remote side effects. -/
namespace Coder.System.Adapter

@[coder_level 1] inductive Phase where
  | fresh | setup | broken | staged | upload | lost | executing | draining | done
  deriving DecidableEq

-- Complete usage triples and valid provider totals have independent evidence.
-- The price field is opaque; no tariff is calculated by this adapter.
@[coder_level 1] structure Sample where
  counts : Option (Nat × Nat × Nat) := none
  total : Option Nat := none
  metadata : Bool := false
  deriving DecidableEq

@[coder_level 1] def observed (complete : Bool) (i r o : Nat) (price : Option Nat) : Sample :=
  ⟨if complete && r ≤ i && i < 2^64 && o < 2^64 then some (i,r,o) else none,price,true⟩

@[coder_level 1] theorem measurements (complete : Bool) (i r o : Nat) (price : Option Nat) :
    let m := observed complete i r o price
    m.total = price ∧ (m.counts.isSome ↔ complete ∧ r ≤ i ∧ i < 2^64 ∧ o < 2^64) := by
  simp [observed, and_assoc]

@[coder_level 2] structure State where
  phase : Phase := .fresh
  owner : Nat := 0
  runs : List Nat := []
  starts : List Nat := []
  context : Sample := {}
  deriving DecidableEq

@[coder_level 1] inductive Event where
  | setup (env : Nat) | ready (ok : Bool) | run (env : Nat) | uploaded (ok : Bool)
  | poll (m : Sample) | returned | final (m : Option Sample)
  deriving DecidableEq

@[coder_level 2] def next (s : State) (e : Event) : Option State :=
  match s.phase,e with
  | .fresh,.setup env => some {s with phase := .setup, owner := env}
  | .setup,.ready ok => some {s with phase := if ok then .staged else .broken}
  | .staged,.run env => if env = s.owner then
      some {s with phase := .upload, runs := env :: s.runs, context := {}} else none
  | .upload,.uploaded true => some {s with phase := .executing, starts := s.owner :: s.starts}
  | .upload,.uploaded false => some {s with phase := .lost}
  | .executing,.poll m => some {s with context := m}
  | .executing,.returned => some {s with phase := .draining, context := {}}
  | .draining,.final m => some {s with phase := .done, context := m.getD {}}
  | _,_ => none

@[coder_level 2, coder_invariant] def Valid (s : State) : Prop :=
  match s.phase with
  | .fresh | .setup | .broken | .staged => s.runs = [] ∧ s.starts = []
  | .upload | .lost => s.runs = [s.owner] ∧ s.starts = [] ∧ s.context = {}
  | .executing | .done => s.runs = [s.owner] ∧ s.starts = [s.owner]
  | .draining => s.runs = [s.owner] ∧ s.starts = [s.owner] ∧ s.context = {}

@[coder_level 2] def Allow (s : State) : Event → Prop
  | .setup _ => s.phase = .fresh
  | .ready _ => s.phase = .setup
  | .run env => s.phase = .staged ∧ s.runs = [] ∧ s.owner = env
  | .uploaded _ => s.phase = .upload ∧ s.runs = [s.owner] ∧ s.starts = []
  | .poll _ | .returned => s.phase = .executing ∧ s.starts = [s.owner]
  | .final _ => s.phase = .draining ∧ s.context = {}

@[coder_level 2] def system : Machine State Event :=
  ⟨fun s => s = {},fun s e t => next s e = some t,Valid,Allow⟩

@[coder_level 2] theorem safe : Safe system := by
  constructor
  · rintro _ rfl; exact ⟨rfl,rfl⟩
  intro s e t h step
  change Valid s at h
  change next s e = some t at step
  change Allow s e ∧ Valid t
  cases e
  case' ready ok => cases ok
  case' uploaded ok => cases ok
  all_goals cases ph : s.phase <;> simp [next,ph] at step
  all_goals simp [Valid,ph] at h
  all_goals try obtain ⟨rfl,rfl⟩ := step
  all_goals try subst t
  all_goals simp_all [Valid,Allow]

-- Failed attempts are observable stutters. Neither a new setup nor an old
-- run can displace the single owner or refund an entry in either log.
@[coder_level 2] def attempt (s : State) (e : Event) := (next s e).getD s

@[coder_level 2] theorem cumulative (s : State) (e : Event) :
    s.runs.length ≤ (attempt s e).runs.length ∧
    s.starts.length ≤ (attempt s e).starts.length := by
  cases e
  case' uploaded ok => cases ok
  all_goals cases ph : s.phase <;> simp [attempt,next,ph]
  split <;> simp

@[coder_level 2] theorem history {s : State} (h : Reachable system s) (es : List Event) :
    let t := es.foldl attempt s
    Reachable system t ∧ s.runs.length ≤ t.runs.length ∧ s.starts.length ≤ t.starts.length ∧
    t.starts.length ≤ t.runs.length ∧ t.runs.length ≤ 1 := by
  induction es generalizing s with
  | nil =>
    have v : Valid s := safe.reachable h
    refine ⟨h,Nat.le_refl _,Nat.le_refl _,?_⟩
    cases ph : s.phase <;> simp [Valid,ph] at v <;> simp [v.1,v.2]
  | cons e es ih =>
    have step : Reachable system (attempt s e) := by
      unfold attempt
      cases he : next s e with
      | none => exact h
      | some t => exact .next (e := e) h he
    obtain ⟨a,b,c,d⟩ := ih step
    exact ⟨a,Nat.le_trans (cumulative s e).1 b,Nat.le_trans (cumulative s e).2 c,d⟩

@[coder_level 2] theorem consumed {s t : State} (h : Reachable system s) (id : Nat)
    (entry : next s (.run id) = some t) (es : List Event) (other : Nat) :
    next (es.foldl attempt t) (.run other) = none := by
  have pos : 0 < t.runs.length := by
    cases p : s.phase <;> simp [next,p] at entry
    rw [← entry.2]; simp
  obtain ⟨reach,bound,_⟩ := history (s := t) (.next (e := Event.run id) h entry) es
  cases he : next (es.foldl attempt t) (.run other) with
  | none => rfl
  | some u =>
    have perm : Allow (es.foldl attempt t) (.run other) := safe.dispatch (e := Event.run other) (t := u) reach he
    rw [perm.2.1] at bound
    exact False.elim (Nat.not_le_of_gt pos bound)

@[coder_level 2] theorem final_only (s : State) (h : s.phase = .executing)
    (ms : List Sample) (m : Option Sample) :
    let endState := (ms.map Event.poll ++ [Event.returned,Event.final m]).foldl attempt s
    endState.phase = .done ∧ endState.context = m.getD {} ∧
    endState.runs = s.runs ∧ endState.starts = s.starts := by
  induction ms generalizing s with
  | nil => simp [attempt,next,h]
  | cons a ms ih =>
    simpa [attempt,next,h] using ih {s with context := a} h

-- A single staged task is the only source of child effects. The child
-- consumes replies, not failed requests. Its caller supplies normalized
-- charges; an unreported price is not a zero.
@[coder_level 3] def child (s : State) (limit : Nat) (allow : Bool) (rs : List Agent.Reply) :=
  Agent.run limit allow (if s.starts.isEmpty then [] else rs)

@[coder_level 3] theorem custody {s : State} (h : Reachable system s)
    (limit : Nat) (allow : Bool) (rs : List Agent.Reply) :
    let t := child s limit allow rs
    Agent.Valid limit allow t ∧
    (0 < t.calls → s.runs = [s.owner] ∧ s.starts = [s.owner]) ∧
    (0 < t.runs → allow ∧ t.runs ≤ t.calls) := by
  have valid : Agent.Valid limit allow (child s limit allow rs) := Agent.valid_history _ _ _
  refine ⟨valid,?_,?_⟩
  · have v : Valid s := safe.reachable h
    cases ph : s.phase <;> simp [Valid,ph] at v
    all_goals first | exact fun _ => v | exact fun _ => ⟨v.1,v.2.1⟩ |
      simp [child,v.2,Agent.run]
  · intro pos
    refine ⟨?_,Nat.le_trans valid.2.2.1 valid.2.1⟩
    cases allow with
    | true => rfl
    | false => exact False.elim (Nat.ne_of_gt pos (valid.2.2.2.1 rfl))

@[coder_level 3] def script (cap paid : Option Nat) : List Agent.Reply :=
  [.bash] ++ if Spending.policy cap paid == .allow then [.answer] else []

@[coder_level 3] theorem stop_keeps_edit (s : State) (started : s.starts = [s.owner])
    (limit : Nat) (first : 0 < limit) (cap paid : Option Nat)
    (deny : Spending.policy cap paid ≠ .allow) :
    let t := child s limit true (script cap paid)
    t.runs = 1 ∧ t.calls = 1 ∧ t.status ≠ .done := by
  have no : (Spending.policy cap paid == .allow) = false := by
    cases hp : Spending.policy cap paid <;> simp_all <;> decide
  simp [child,script,no,started,Agent.run,Agent.step,Agent.nextStatus,Nat.not_le_of_gt first]
  split <;> decide

@[coder_level 4] theorem witnesses :
    let s := [Event.setup 1,.ready true,.run 2].foldl attempt {}
    let t := [Event.run 1,.uploaded false,.run 1].foldl attempt s
    let u := [Event.run 1,.uploaded true,.poll (observed true 5 1 2 (some 4)),
      .returned,.final none].foldl attempt s
    s.phase = .staged ∧ t.runs = [1] ∧ t.starts = [] ∧
    u.starts = [1] ∧ u.context = {} ∧ (child u 2 true (script none none)).calls = 2 := by
  decide

-- Receipt snapshots: successful deployment publishes the template, config
-- and executable together. No partially copied setup is sampled here.
@[coder_level 1] def published (s : State) : Bool :=
  match s.phase with
  | .fresh | .setup | .broken => false
  | _ => true

@[coder_level 1] def rejectCode (s : State) (e : Event) : Nat :=
  if (next s e).isSome then 1 else match e with
  | .setup _ => 3
  | .run _ => if published s then 4 else 2
  | _ => 99

@[coder_level 4] def task (k : Nat) (s : State) : Nat × Nat × Nat × Nat :=
  let limit := if k = 6 then 1 else if k < 5 then 0 else 2
  let cap := if k = 7 then some 1 else none
  let paid := some 2
  let failed := k == 1 || k == 8
  let t := child s limit true (if failed then [] else script cap paid)
  let status := if failed then 4 else if t.status = .done then 1
                else if Spending.policy cap paid != .allow then 3 else 2
  (status,t.calls,t.calls + (k == 8).toNat,t.runs)

@[coder_level 4] def row (k point outcome : Nat) (s : State) : List Nat :=
  let (status,calls,wire,edits) := task k s
  let root := (published s).toNat
  let done := (decide (s.phase = .done)).toNat
  [k,point,outcome,(decide (s.phase ≠ .fresh)).toNat,root,(decide (s.phase = .staged)).toNat,
   3 * root,root,s.runs.length,s.starts.length,done * (1 + (status == 4).toNat),done,
   done * status,done * (1 + calls),if k < 5 then 0 else 1 + done * wire,done * edits]

@[coder_level 4] def replay (k : Nat) : List (List Nat) := Id.run do
  let init : State := {}
  let setup := attempt init (.setup 1)
  let broken := k == 2 || k == 4
  let staged := attempt setup (.ready (!broken))
  let mut rows := [row k 1 0 init,row k 2 (rejectCode init (.run 1)) (attempt init (.run 1))]
  if k != 4 then
    rows := rows ++ [row k 3 0 setup,row k 4 (rejectCode setup (.setup 1)) (attempt setup (.setup 1)),
      row k 5 (rejectCode setup (.run 1)) (attempt setup (.run 1))]
  rows := rows ++ [row k 6 (if k = 4 then 5 else if broken then 6 else 1) staged]
  let mut last := staged
  if !broken then
    let foreign := attempt staged (.run 2)
    let entered := attempt foreign (.run 1)
    let retry := attempt entered (.run 1)
    let upload := attempt retry (.uploaded (k != 3))
    last := if k = 3 then upload else (attempt (attempt upload .returned) (.final (some {metadata := true})))
    let result := if k = 3 then 6 else if (task k last).1 = 4 then 7 else 1
    rows := rows ++ [row k 7 (rejectCode staged (.run 2)) foreign,row k 8 0 entered,
      row k 9 (rejectCode entered (.run 1)) retry,row k 10 result last]
  return rows ++ [row k 11 (rejectCode last (.run 1)) (attempt last (.run 1)),
    row k 12 (rejectCode last (.setup 1)) (attempt last (.setup 1))]

end Coder.System.Adapter

@[coder_level 4] def Coder.harborLocal := (List.range 5).flatMap Coder.System.Adapter.replay
@[coder_level 4] def Coder.harborLocalLoopback := (List.range' 5 4).flatMap Coder.System.Adapter.replay
