import Coder.System.Levels
import Coder.Accounting
import Coder.Spending

/-! Noninteractive `/rewind N files --yes`, latest aligned record, one
ordinary changed path, no other edits or conflicts. Records and the change
index are newest first; transcript and raw payment history are chronological.
All calls are externally settled Accounting.Call values, never tariff guesses. -/
namespace Coder.System.RewindLedger

/-- Normalized visible prompts use positive IDs. A tool exchange projects
to one item here; positions count the projected items, not journal rows. -/
@[coder_level 0] inductive Item where
  | user (text : Nat) | tools | answer (text : Nat)
  deriving DecidableEq

@[coder_level 0] structure Message where
  text : Nat
  position : Nat
  commit : Option Nat
  deriving DecidableEq

/-- A content projection for one file. Snapshot tokens identify commits,
not file contents, transcript generations, record numbers or billing IDs. -/
@[coder_level 0] structure Change where
  token : Nat
  before : Nat
  after : Nat
  deriving DecidableEq

@[coder_level 0] structure Fixed where
  session : Nat
  workspace : Nat
  unrelated : Nat
  projectIndex : Nat
  deriving DecidableEq

@[coder_level 0] structure Context where
  rollback : Bool := false
  providerEnds : List Nat := []
  estimate : Option Nat := none
  compaction : Option Nat := none
  notice : Bool := false
  paths : List Nat := []
  deriving DecidableEq

@[coder_level 1] structure State where
  fixed : Fixed
  generation : Nat
  file : Nat
  items : List Item := []
  records : List Message := []
  changes : List Change := []
  context : Context := {}
  bill : Accounting.Ledger := {}
  raw : List Accounting.Call := []
  halted : Bool := false

/-- Aligned direct-position subset: no import offset, wrappers, moved
messages, hidden notes, or fallback text search. -/
@[coder_invariant, coder_level 1] inductive Aligned : List Item → List Message → Prop where
  | empty : Aligned [] []
  | add {items records text commit} (prior : Aligned items records) (nonempty : text ≠ 0)
      (tail : List Item) : Aligned (items ++ .user text :: tail)
        (⟨text,items.length,commit⟩ :: records)

@[coder_invariant, coder_level 2] def Valid (base : Accounting.Ledger) (s : State) :=
  Aligned s.items s.records ∧ s.bill = s.raw.foldl Accounting.record base

@[coder_level 1] def initial (fixed : Fixed) (generation file : Nat) (base : Accounting.Ledger)
    (prior : List Accounting.Call) : State :=
  {fixed,generation,file,raw := prior,bill := prior.foldl Accounting.record base}

@[coder_level 2] theorem start (fixed : Fixed) (generation file : Nat) (base : Accounting.Ledger)
    (prior : List Accounting.Call) : Valid base (initial fixed generation file base prior) :=
  ⟨.empty,rfl⟩

/-- The successful agent turn has one tool reply, then a final text reply.
`captured` certifies both snapshots and index publication, not just wait().
None also covers a failed before capture; normal billing still proceeds. -/
@[coder_level 1] structure Turn where
  prompt : Nat
  answer : Nat
  changed : Nat
  captured : Option Nat
  tool : Accounting.Call
  finalCall : Accounting.Call

@[coder_level 1] def checkpoint (s : State) (a : Turn) :=
  if s.file = a.changed then none else a.captured

/-- One user save and two successful turn merges. The snapshot index
itself is not another session-generation tick. -/
@[coder_level 2] def bracket (s : State) (a : Turn) : State :=
  let token := checkpoint s a
  {s with
    items := s.items ++ [.user a.prompt,.tools,.answer a.answer]
    records := ⟨a.prompt,s.items.length,token⟩ :: s.records
    changes := match token with
      | none => s.changes
      | some id => ⟨id,s.file,a.changed⟩ :: s.changes
    file := a.changed
    generation := s.generation + 3
    raw := s.raw ++ [a.tool,a.finalCall]
    bill := Accounting.record (Accounting.record s.bill a.tool) a.finalCall}

variable {base : Accounting.Ledger} {s : State} {a : Turn}

@[coder_level 2] theorem bracket_valid (ok : Valid base s) (text : a.prompt ≠ 0) :
    Valid base (bracket s a) := by
  exact ⟨.add ok.1 text _,by simp [bracket,List.foldl_append,ok.2]⟩

/-- Rust's suffix selection reduces here to one newest commit linked to
one newest message. A repeated selected token or older index is outside
this fragment. Selected change IDs are not user numbers. -/
@[coder_level 1] structure Plan where
  msg : Message
  change : Change
  deriving DecidableEq

@[coder_level 1] def plan (s : State) (number : Nat) : Option Plan :=
  match s.records.head?, s.changes.head? with
  | some r, some ch =>
    if number = s.records.length ∧ r.text ≠ 0 ∧ s.items[r.position]? = some (.user r.text) ∧
        r.commit = some ch.token ∧ !(s.changes.tail.any fun old => old.token == ch.token) ∧
        ch.before ≠ ch.after ∧ s.file = ch.after then some ⟨r,ch⟩ else none
  | _, _ => none

/-- The plan lock and commit lock are separate observations. File and
transcript equality are projections of the corresponding live checks.
An inverse uses a new shadow commit at preview, not a new user record. -/
@[coder_level 1] structure Checks where
  number : Nat
  inverse : Nat
  disk : List Item
  observed : Nat
  confirmed : Bool := true
  lease : Bool := true
  previewLock : Bool := true
  overlap : Bool := false
  safePaths : Bool := true
  checkPatch : Bool := true
  commitLock : Bool := true
  revalidated : Bool := true

@[coder_level 0] inductive Cut where
  | success | indexFailedReversed | backupFailed
  deriving DecidableEq

@[coder_level 0] inductive Verdict where
  | invalid | unavailable | preview | staleChat | changedFile | reversed | filesOnly | restored | halted
  deriving DecidableEq

@[coder_level 1] def files (s : State) (p : Plan) (inverse : Nat) : State :=
  {s with file := p.change.before,
          changes := ⟨inverse,s.file,p.change.before⟩ :: s.changes.tail}

@[coder_level 1] def chat (s : State) (p : Plan) : State :=
  {s with
    items := s.items.take p.msg.position
    records := s.records.tail
    context := {}
    generation := s.generation + 1}

/-- A backup failure is after file commit but before chat mutation. Halt
the modeled trace there; no assertion that the real UI enforces a halt. -/
@[coder_level 2] def commit (s : State) (p : Plan) (g : Checks) : Cut → Verdict × State
  | .indexFailedReversed => (.reversed,s)
  | .backupFailed => (.filesOnly,{files s p g.inverse with halted := true})
  | .success => (.restored,chat (files s p g.inverse) p)

@[coder_level 2] def rewind (s : State) (g : Checks) (cut : Cut := .success) : Verdict × State :=
  if s.halted then (.halted,s)
  else if g.number = 0 ∨ s.records.length < g.number then (.invalid,s)
  else match plan s g.number with
  | none => (.unavailable,s)
  | some p =>
    if !(g.lease && g.previewLock && !g.overlap && g.safePaths && g.checkPatch) then (.unavailable,s)
    else if !g.confirmed then (.preview,s)
    else if g.disk != s.items then (.staleChat,s)
    else if !(g.commitLock && g.revalidated && g.observed == s.file) then (.changedFile,s)
    else commit s p g cut

variable {p : Plan} {g : Checks} {cut : Cut}

@[coder_level 1] theorem linked {number : Nat} (hit : plan s number = some p) :
    number = s.records.length ∧ s.records.head? = some p.msg ∧
    s.items[p.msg.position]? = some (.user p.msg.text) ∧ p.msg.text ≠ 0 ∧
    p.msg.commit = some p.change.token ∧ s.changes.head? = some p.change ∧
    p.change.before ≠ p.change.after ∧ s.file = p.change.after := by
  unfold plan at hit
  split at hit
  · rename_i r ch msgs index
    split at hit
    · rename_i ok
      cases hit
      exact ⟨ok.1,msgs,ok.2.2.1,ok.2.1,ok.2.2.2.1,index,ok.2.2.2.2.2⟩
    · contradiction
  · contradiction

@[coder_level 2] theorem produce {id : Nat} (text : a.prompt ≠ 0) (change : s.file ≠ a.changed)
    (saved : a.captured = some id) (fresh : ∀ c ∈ s.changes, c.token ≠ id) :
    plan (bracket s a) (s.records.length + 1) =
      some ⟨⟨a.prompt,s.items.length,some id⟩,⟨id,s.file,a.changed⟩⟩ := by
  simp [bracket,checkpoint,change,saved,plan,text]
  exact fresh

@[coder_level 2] theorem failed_capture (s : State) (unavailable : a.captured = none) (n : Nat) :
    plan (bracket s a) n = none ∧ (bracket s a).changes = s.changes ∧
    (bracket s a).bill.calls = s.bill.calls + 2 := by
  have no : checkpoint s a = none := by simp [checkpoint,unavailable]
  simp [bracket,no,plan,Accounting.record]; cases s.changes.head? <;> simp

@[coder_level 1] def Clear (s : State) (g : Checks) (p : Plan) : Prop :=
  s.halted = false ∧ g.number ≠ 0 ∧ g.number ≤ s.records.length ∧
  plan s g.number = some p ∧ g.lease = true ∧ g.previewLock = true ∧ g.overlap = false ∧
  g.safePaths = true ∧ g.checkPatch = true ∧ g.confirmed = true ∧ g.disk = s.items ∧
  g.commitLock = true ∧ g.revalidated = true ∧ g.observed = s.file

@[coder_level 2] theorem permitted (h : Clear s g p) (cut : Cut) : rewind s g cut = commit s p g cut := by
  obtain ⟨live,num,le,found,lease,lock,no,paths,patch,yes,disk,lock',safe,file⟩ := h
  simp [rewind,live,num,Nat.not_lt.mpr le,found,lease,lock,no,paths,patch,yes,disk,lock',safe,file]

@[coder_level 2] theorem cases_rewind (s : State) (g : Checks) (cut : Cut) :
    (∃ p, Clear s g p ∧ rewind s g cut = commit s p g cut) ∨
    ((rewind s g cut).2 = s ∧ (rewind s g cut).1 ≠ .restored ∧ (rewind s g cut).1 ≠ .filesOnly) := by
  unfold rewind
  split
  · exact .inr ⟨rfl,by simp,by simp⟩
  split
  · exact .inr ⟨rfl,by simp,by simp⟩
  split
  · exact .inr ⟨rfl,by simp,by simp⟩
  rename_i p hit
  split
  · exact .inr ⟨rfl,by simp,by simp⟩
  split
  · exact .inr ⟨rfl,by simp,by simp⟩
  split
  · exact .inr ⟨rfl,by simp,by simp⟩
  split
  · exact .inr ⟨rfl,by simp,by simp⟩
  refine .inl ⟨p,?_,rfl⟩
  simp_all [Clear]

@[coder_level 1] theorem trim {items records} (valid : Aligned items records) {r : Message}
    (selected : records.head? = some r) :
    Aligned (items.take r.position) records.tail ∧ r.position < items.length ∧
      items.take r.position <+: items := by
  cases valid with
  | empty => contradiction
  | @add front earlier text token prior _ tail =>
    simp only [List.head?_cons,Option.some.injEq] at selected
    subst r
    exact ⟨by simpa [List.take_append_of_le_length] using prior,by simp,List.take_prefix _ _⟩

@[coder_level 2] theorem retained (s : State) (g : Checks) (cut : Cut) :
    let t := (rewind s g cut).2
    t.fixed = s.fixed ∧ t.bill = s.bill ∧ t.raw = s.raw ∧
    t.items <+: s.items ∧ t.generation = s.generation +
      (decide ((rewind s g cut).1 = .restored)).toNat := by
  rcases cases_rewind s g cut with ⟨p,_,hit⟩ | ⟨same,no,_⟩
  · rw [hit]; cases cut <;> exact ⟨rfl,rfl,rfl,by first | exact List.take_prefix _ _ | exact ⟨[],List.append_nil _⟩,rfl⟩
  · dsimp only; rw [same]; simp [no]

@[coder_level 2] theorem rewind_valid (ok : Valid base s) (g : Checks) (cut : Cut) :
    Valid base (rewind s g cut).2 := by
  rcases cases_rewind s g cut with ⟨p,guarded,hit⟩ | ⟨same,_⟩
  · have selected := (linked guarded.2.2.2.1).2.1
    rw [hit]; cases cut with
    | success => exact ⟨(trim ok.1 selected).1,ok.2⟩
    | indexFailedReversed => exact ok
    | backupFailed => exact ⟨ok.1,ok.2⟩
  · rw [same]; exact ok

/-- Prepared external checks for the constructive, conflict-free handoff.
No claim that the system can manufacture its own filesystem observations. -/
@[coder_level 1] def clean (s : State) (inverse : Nat) : Checks :=
  ⟨s.records.length,inverse,s.items,s.file,true,true,true,false,true,true,true,true⟩

@[coder_level 2] theorem checked {id : Nat} (live : s.halted = false) (text : a.prompt ≠ 0)
    (change : s.file ≠ a.changed) (saved : a.captured = some id)
    (fresh : ∀ c ∈ s.changes, c.token ≠ id) (inverse : Nat) :
    Clear (bracket s a) (clean (bracket s a) inverse)
      ⟨⟨a.prompt,s.items.length,some id⟩,⟨id,s.file,a.changed⟩⟩ := by
  exact ⟨live,Nat.succ_ne_zero _,Nat.le_refl _,produce text change saved fresh,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- Restore the selected path and chat prefix. Keep the inverse in the
snapshot index; never rewind the session generation or paid prefix. -/
@[coder_level 3] theorem roundtrip {id : Nat} (live : s.halted = false) (text : a.prompt ≠ 0)
    (change : s.file ≠ a.changed) (saved : a.captured = some id)
    (fresh : ∀ c ∈ s.changes, c.token ≠ id) (inverse : Nat) :
    let t := bracket s a
    rewind t (clean t inverse) = (.restored,{s with
      generation := s.generation + 4
      changes := ⟨inverse,a.changed,s.file⟩ :: s.changes
      context := {}
      raw := s.raw ++ [a.tool,a.finalCall]
      bill := Accounting.record (Accounting.record s.bill a.tool) a.finalCall}) := by
  dsimp only
  rw [permitted (checked live text change saved fresh inverse)]
  simp [commit,chat,files,clean,bracket,checkpoint,change,saved]

@[coder_level 2] theorem partial_failure (clear : Clear s g p) :
    rewind s g .indexFailedReversed = (.reversed,s) ∧
    rewind s g .backupFailed = (.filesOnly,{files s p g.inverse with halted := true}) ∧
    (rewind s g .backupFailed).2.file ≠ s.file ∧
    (rewind s g .backupFailed).2.items = s.items ∧ (rewind s g .backupFailed).2.bill = s.bill := by
  obtain ⟨_,_,_,_,_,_,different,current⟩ := linked clear.2.2.2.1
  rw [permitted clear .indexFailedReversed,permitted clear .backupFailed]
  exact ⟨rfl,rfl,fun eq => different (eq.trans current),rfl,rfl⟩

@[coder_level 1] def spent (s : State) := Accounting.publish s.bill.priced (s.bill.cost + s.bill.extra)
@[coder_level 1] def gate (s : State) (cap : Option Nat) := Spending.policy cap (spent s)

@[coder_level 2] theorem gate_same (s : State) (g : Checks) (cut : Cut) (cap : Option Nat) :
    gate (rewind s g cut).2 cap = gate s cap := by
  unfold gate spent; rw [(retained s g cut).2.1]

/-- A single subsequent submitted prompt and one normalized paid final reply.
The projected request is the saved prefix plus this prompt. The console
checks protected spending *before* user input is recorded. -/
@[coder_level 1] structure Request where
  cap : Option Nat
  prompt : Nat
  answer : Nat
  call : Accounting.Call

@[coder_level 1] def allowed (s : State) (q : Request) :=
  !s.halted && q.prompt != 0 && decide (gate s q.cap = .allow)

@[coder_level 1] def payload (s : State) (q : Request) : Option (List Item) :=
  if allowed s q then some (s.items ++ [.user q.prompt]) else none

@[coder_level 2] def send (s : State) (q : Request) : State :=
  if allowed s q then
    {s with
      items := s.items ++ [.user q.prompt,.answer q.answer]
      records := ⟨q.prompt,s.items.length,none⟩ :: s.records
      generation := s.generation + 2
      bill := Accounting.record s.bill q.call
      raw := s.raw ++ [q.call]}
  else s

@[coder_level 2] theorem allowed_iff (s : State) (q : Request) : allowed s q = true ↔
    s.halted = false ∧ q.prompt ≠ 0 ∧
    ∀ n ∈ q.cap, ∃ price ∈ spent s, price < n := by
  simp [allowed,gate,Spending.allowed_iff,and_assoc]

@[coder_level 2] theorem send_valid (ok : Valid base s) (q : Request) : Valid base (send s q) := by
  unfold send; split
  · rename_i allow
    have text := ((allowed_iff s q).mp allow).2.1
    exact ⟨.add ok.1 text _,by simp [List.foldl_append,ok.2]⟩
  · exact ok

@[coder_level 2] theorem blocked (s : State) (g : Checks) (cut : Cut) (q : Request)
    (stop : gate s q.cap ≠ .allow) :
    let t := (rewind s g cut).2
    payload t q = none ∧ send t q = t := by
  simp [payload,send,allowed,gate_same,stop]

@[coder_level 3] theorem next_payment (clear : Clear s g p) (q : Request) (text : q.prompt ≠ 0)
    (room : gate s q.cap = .allow) :
    let t := (rewind s g).2
    let y := send t q
    payload t q = some (s.items.take p.msg.position ++ [.user q.prompt]) ∧
    y.file = p.change.before ∧ y.fixed = s.fixed ∧ y.generation = s.generation + 3 ∧
    y.raw = s.raw ++ [q.call] ∧ y.bill = Accounting.record s.bill q.call ∧
    y.bill.calls = s.bill.calls + 1 ∧
    s.bill.cost + s.bill.extra + max (q.call.charge.getD 0) q.call.quote ≤ y.bill.cost + y.bill.extra := by
  intro t y
  have openGate : gate t q.cap = .allow := (gate_same s g .success _).trans room
  have live : t.halted = false := by unfold t; rw [permitted clear]; exact clear.1
  have go : allowed t q = true := by simp [allowed,live,text,openGate]
  unfold y send payload; rw [go,ite_eq_left rfl,ite_eq_left rfl]
  unfold t; rw [permitted clear]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,Accounting.quote_floor _ _⟩

/-- `paid` imports a completed uncapped turn, not permission to issue tools.
Each rewind is one of the modeled durable outcomes. -/
@[coder_level 1] inductive Event where
  | paid (a : Turn)
  | restore (g : Checks) (cut : Cut)
  | ask (q : Request)

@[coder_level 2] def step (s : State) : Event → State
  | .paid a => if s.halted || a.prompt == 0 then s else bracket s a
  | .restore g cut => (rewind s g cut).2
  | .ask q => send s q

@[coder_level 2] def charges (s : State) : Event → List Accounting.Call
  | .paid a => if s.halted || a.prompt == 0 then [] else [a.tool,a.finalCall]
  | .restore .. => []
  | .ask q => if allowed s q then [q.call] else []

@[coder_level 2] def run (s : State) (xs : List Event) := xs.foldl step s

@[coder_level 2] def payments (s : State) : List Event → List Accounting.Call
  | [] => []
  | e :: xs => charges s e ++ payments (step s e) xs

@[coder_level 2] theorem one (ok : Valid base s) (e : Event) :
    let t := step s e
    Valid base t ∧ t.fixed = s.fixed ∧ s.generation ≤ t.generation ∧
      t.raw = s.raw ++ charges s e ∧ t.bill = (charges s e).foldl Accounting.record s.bill := by
  cases e with
  | restore g cut =>
    obtain ⟨fixed,bill,raw,_,gen⟩ := retained s g cut
    exact ⟨rewind_valid ok g cut,fixed,by rw [step,gen]; omega,by simpa [step,charges] using raw,bill⟩
  | ask q =>
    refine ⟨send_valid ok q,?_⟩
    cases h : allowed s q <;> simp [step,send,h,charges]
  | paid a =>
    cases h : s.halted || a.prompt == 0 with
    | true => simp [step,charges,h,ok]
    | false =>
      have text : a.prompt ≠ 0 := by simp at h; exact h.2
      simp only [step,charges,h,Bool.false_eq_true,↓reduceIte]
      exact ⟨bracket_valid ok text,rfl,Nat.le_add_right _ _,rfl,rfl⟩

@[coder_level 3] theorem history (ok : Valid base s) (xs : List Event) :
    let t := run s xs
    Valid base t ∧ t.fixed = s.fixed ∧ s.generation ≤ t.generation ∧
      t.raw = s.raw ++ payments s xs ∧ t.bill = (payments s xs).foldl Accounting.record s.bill := by
  induction xs generalizing s with
  | nil => exact ⟨ok,rfl,Nat.le_refl _,(List.append_nil _).symm,rfl⟩
  | cons e xs ih =>
    obtain ⟨good,fixed,gen,raw,bill⟩ := one ok e
    obtain ⟨valid,next,time,append,total⟩ := ih good
    refine ⟨valid,next.trans fixed,Nat.le_trans gen time,?_,?_⟩
    · rw [raw,List.append_assoc] at append; exact append
    · rw [bill] at total; rw [payments,List.foldl_append]; exact total

@[coder_level 3] theorem prefixes (ok : Valid base s) (xs ys : List Event) :
    let mid := run s xs
    let final := run s (xs ++ ys)
    Valid base mid ∧ mid.raw <+: final.raw ∧
      final.bill = (payments mid ys).foldl Accounting.record mid.bill ∧
      (mid.bill.priced = false → spent final = none) := by
  intro mid final
  have valid : Valid base mid := (history ok xs).1
  have eq : final = run mid ys := List.foldl_append
  obtain ⟨_,_,_,raw,bill⟩ := history valid ys
  rw [eq]
  refine ⟨valid,⟨_,raw.symm⟩,bill,?_⟩
  intro missing
  unfold spent; rw [bill]
  have bad : ((payments mid ys).foldl Accounting.record mid.bill).priced ≠ true :=
    fun h => Bool.noConfusion (missing.symm.trans ((Accounting.priced_iff ..).mp h).1)
  simp [Accounting.publish,bad]

@[coder_level 2] theorem refused (s : State) (g : Checks) (cut : Cut)
    (bad : g.number = 0 ∨ s.records.length < g.number) : (rewind s g cut).2 = s := by
  simp [rewind,bad]; split <;> rfl

@[coder_level 2] theorem success_iff (s : State) (g : Checks) (cut : Cut) :
    (rewind s g cut).1 = .restored ↔ cut = .success ∧ ∃ p, Clear s g p := by
  constructor
  · intro restored
    rcases cases_rewind s g cut with ⟨p,h,hit⟩ | ⟨_,no,_⟩
    · rw [hit] at restored
      cases cut <;> first | exact ⟨rfl,p,h⟩ | contradiction
    · contradiction
  · rintro ⟨rfl,p,h⟩; rw [permitted h]; rfl

@[coder_level 2] theorem untouched (s : State) (g : Checks) (cut : Cut)
    (notBoth : (rewind s g cut).1 ≠ .restored) (notFiles : (rewind s g cut).1 ≠ .filesOnly) :
    (rewind s g cut).2 = s := by
  rcases cases_rewind s g cut with ⟨p,_,hit⟩ | ⟨same,_⟩
  · rw [hit] at notBoth notFiles ⊢
    cases cut with
    | success => exact False.elim (notBoth rfl)
    | backupFailed => exact False.elim (notFiles rfl)
    | indexFailedReversed => rfl
  · exact same

/-- The cap is checked against both paid replies, not the shorter chat.
The bill starts at an arbitrary session ledger, not a fresh zero account. -/
@[coder_level 3] theorem joint {id : Nat} (live : s.halted = false) (text : a.prompt ≠ 0)
    (change : s.file ≠ a.changed) (saved : a.captured = some id)
    (fresh : ∀ c ∈ s.changes, c.token ≠ id) (inverse : Nat) (q : Request)
    (prompt : q.prompt ≠ 0) (room : gate (bracket s a) q.cap = .allow) :
    let t := bracket s a
    let u := (rewind t (clean t inverse)).2
    let y := send u q
    payload u q = some (s.items ++ [.user q.prompt]) ∧
    y.items = s.items ++ [.user q.prompt,.answer q.answer] ∧ y.file = s.file ∧
    y.fixed = s.fixed ∧ y.generation = s.generation + 6 ∧
    y.changes = ⟨inverse,a.changed,s.file⟩ :: s.changes ∧
    y.raw = s.raw ++ [a.tool,a.finalCall,q.call] ∧
    y.bill = [a.tool,a.finalCall,q.call].foldl Accounting.record s.bill := by
  intro t u y
  have openGate : gate u q.cap = .allow := (gate_same t (clean t inverse) .success _).trans room
  have eq := roundtrip live text change saved fresh inverse
  have running : u.halted = false := by unfold u t; rw [eq]; exact live
  have go : allowed u q = true := by simp [allowed,running,prompt,openGate]
  unfold y payload send
  rw [go,ite_eq_left rfl,ite_eq_left rfl]
  unfold u t
  rw [eq]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,List.append_assoc _ _ _,rfl⟩

/-- Replay row. Session generation, file content, projected item count,
record count and snapshot count precede the existing accounting row. -/
@[coder_level 1] def row (s : State) :=
  [s.generation,s.file,s.items.length,s.records.length,s.changes.length] ++ Accounting.row s.bill

namespace Demo

@[coder_level 1] def call := Accounting.pricedCall 10 2 1
@[coder_level 1] def first : Request := ⟨none,11,12,call⟩
@[coder_level 1] def edit : Turn := ⟨21,22,55,some 81,{call with quote := 150000},call⟩
@[coder_level 1] def next : Request := ⟨some 414001,31,32,call⟩
@[coder_level 1] def source := initial ⟨7,9,17,19⟩ 8 44 {} []
@[coder_level 2] def before := bracket (send source first) edit
@[coder_level 1] def checks : Checks :=
  { number := 2, inverse := 93, observed := 55,
    disk := [.user 11,.answer 12,.user 21,.tools,.answer 22] }
@[coder_level 2] def after := (rewind before checks).2

@[coder_level 3] theorem trace :
    row before = [13,55,5,2,1,3,30,6,3,396000,18000,1,1] ∧
    (rewind before checks).1 = .restored ∧
    row after = [14,44,2,1,1,3,30,6,3,396000,18000,1,1] ∧
    after.changes = [⟨93,55,44⟩] ∧ after.fixed = ⟨7,9,17,19⟩ ∧
    after.records = [⟨11,0,none⟩] ∧ after.items = [.user 11,.answer 12] := by decide

@[coder_level 3] theorem follow :
    payload after next = some [.user 11,.answer 12,.user 31] ∧
    row (run source [.ask first,.paid edit,.restore checks .success,.ask next]) =
      [16,44,4,2,1,4,40,8,4,528000,18000,1,1] ∧
    gate after (some 414000) = .reached ∧
    payload after {next with cap := some 414000} = none ∧
    row (send after {next with cap := some 414000}) = row after := by decide

@[coder_level 2] theorem denials :
    ([{checks with number := 0},{checks with number := 3},{checks with confirmed := false},
      {checks with disk := []},{checks with observed := 56},{checks with overlap := true},
      {checks with safePaths := false},{checks with commitLock := false},
      {checks with revalidated := false},{checks with checkPatch := false},
      {checks with lease := false},{checks with previewLock := false}].map
      fun g => (rewind before g).1) =
    [.invalid,.invalid,.preview,.staleChat,.changedFile,.unavailable,.unavailable,
      .changedFile,.changedFile,.unavailable,.unavailable,.unavailable] := by decide

@[coder_level 2] theorem no_link :
    (rewind {before with changes := []} checks).1 = .unavailable ∧
    (rewind {before with changes := [⟨82,44,55⟩]} checks).1 = .unavailable ∧
    (rewind {before with changes := before.changes ++ before.changes} checks).1 = .unavailable ∧
    (rewind {before with items := []} checks).1 = .unavailable ∧
    (rewind (bracket (send source first) {edit with captured := none}) checks).1 = .unavailable := by decide

@[coder_level 2] theorem failures :
    (rewind before checks .indexFailedReversed).1 = .reversed ∧
    row (rewind before checks .indexFailedReversed).2 = row before ∧
    (rewind before checks .backupFailed).1 = .filesOnly ∧
    row (rewind before checks .backupFailed).2 = [13,44,5,2,1,3,30,6,3,396000,18000,1,1] ∧
    payload (rewind before checks .backupFailed).2 next = none := by decide

@[coder_level 3] theorem unknown :
    let t := (rewind (bracket (send source {first with call := {call with charge := none}}) edit) checks).2
    gate t next.cap = .unknown ∧ payload t next = none ∧ gate t none = .allow ∧
    row t = [14,44,2,1,1,3,30,6,3,264000,18000,1,0] := by decide

end Demo
end Coder.System.RewindLedger
