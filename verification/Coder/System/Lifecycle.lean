import Coder.Goal
import Coder.System.Composition

/-! Serialized local commands and one normalized reply per modeled goal turn.
The owner, revision, run nonce and issued turn are proof identities, not a
Rust packet format. The payload type remains opaque to command handling. -/
namespace Coder.System.Lifecycle

@[coder_level 0] structure Key where
  owner : Nat
  revision : Nat
  run : Nat
  turn : Nat
  deriving DecidableEq

@[coder_level 1] structure State where
  owner : Nat
  goal : Option Goal.State := none
  revision : Nat := 0
  run : Nat := 0
  issued : Nat := 0
  pending : Bool := false
  deriving DecidableEq

@[coder_level 0] def key (s : State) : Key := ⟨s.owner,s.revision,s.run,s.issued⟩
@[coder_level 0] def active (s : State) := s.goal.any (fun g => g.status == .active)

-- A normalized objective label and its trimmed Unicode scalar count.
@[coder_level 0] structure Text where
  label : Nat
  length : Nat

@[coder_level 1] def Text.ok (t : Text) := decide (0 < t.length ∧ t.length ≤ 4000)
@[coder_level 0] inductive Choice | plain | keep | confirm deriving DecidableEq
@[coder_level 1] inductive Command where
  | inspect | pause | resume | clear
  | edit (text : Option Text)
  | replace (text : Text) (budget : Option Nat) (answer : Choice)

@[coder_level 1] structure Checks where
  session : Bool := true
  transport : Bool := true
  admission : Bool := true
  persist : Bool := true

@[coder_level 1] def Checks.pass (x : Checks) := x.session && x.transport && x.admission

variable {P : Type}
@[coder_level 1] structure Decode (P : Type) where
  amount : P → Option Nat
  update : P → Goal.Update

@[coder_level 0] structure Reply (P : Type) where
  key : Key
  payload : P
  deriving DecidableEq

@[coder_level 1] inductive Event (P : Type) where
  | command (cmd : Command) (x : Checks)
  | dispatch (allowed : Bool)
  | reply (r : Reply P)
  | stop (limited : Bool)
  | reopen

@[coder_level 1] inductive Verdict where
  | shown (goal : Option Goal.State)
  | busy | missing | invalid | kept | confirmationRequired | ended | preflight | saveFailed
  | saved | started | denied | sent | stale | settled | parked
  deriving DecidableEq

@[coder_level 1] def room (g : Goal.State) : Prop := ∀ cap ∈ g.budget, g.used < cap

@[coder_level 1] def store (s : State) (x : Checks) (g : Option Goal.State) (bump : Bool) : Verdict × State :=
  if x.persist then (.saved,{s with goal := g, revision := s.revision + bump.toNat})
  else (.saveFailed,s)

@[coder_level 1] def launch (s : State) (x : Checks) (g : Goal.State) (bump : Bool) : Verdict × State :=
  if !x.pass then (.preflight,s)
  else if g.status = .complete ∨ g.status = .budgetLimited ∨ g.budget.any (· ≤ g.used) = true then (.ended,s)
  else if !x.persist then (.saveFailed,s)
  else (.started,{s with goal := some {g with status := .active,turn := 1}, revision := s.revision + bump.toNat,run := s.run + 1,issued := 0})

@[coder_level 1] def inFlight (s : State) : Command → Verdict × State
  | .inspect => (.shown s.goal,s)
  | _ => (.busy,s)

@[coder_level 1] def command (s : State) (cmd : Command) (x : Checks) : Verdict × State :=
  if s.pending then inFlight s cmd
  else match cmd with
  | .inspect => (.shown s.goal,s)
  | .clear => store s x none true
  | .replace text budget answer =>
    if !text.ok || budget.any (fun n => n == 0 || decide (2^64 ≤ n)) then (.invalid,s)
    else if s.goal.any (·.status != .complete) && answer != .confirm then
      if answer = .plain then (.confirmationRequired,s) else (.kept,s)
    else launch s x {objective := text.label,budget := budget,status := .paused,turn := 0} true
  | .pause => match s.goal with
    | none => (.missing,s)
    | some g => if g.status = .complete ∨ g.status = .budgetLimited then (.ended,s)
                else store s x (some {g with status := .paused}) false
  | .edit text => match s.goal with
    | none => (.missing,s)
    | some g => match text with
      | none => (.kept,s)
      | some t =>
        if !t.ok then (.invalid,s)
        else if g.status = .complete then launch s x {g with objective := t.label,status := .paused} true
        else store s x (some {g with objective := t.label}) true
  | .resume => match s.goal with
    | none => (.missing,s)
    | some g => launch s x g false

-- No pending authority merely from saving an active goal. The first
-- dispatch uses turn 1; later dispatches advance the same run's turn.
@[coder_level 1] def send (s : State) (ok : Bool) : Verdict × State :=
  if s.pending then (.busy,s) else
  match s.goal with
  | some g => if ok && g.status == .active then
      (.sent,{s with goal := some {g with turn := s.issued + 1},issued := s.issued + 1,pending := true})
    else (.denied,s)
  | none => (.denied,s)

@[coder_level 1] def park (s : State) (limited : Bool) : Verdict × State :=
  if s.pending then (.busy,s) else
    (.parked,{s with goal := s.goal.map fun g =>
      if limited && g.status == .active then {g with status := .usageLimited} else Goal.reopen g})

variable (d : Decode P)

@[coder_level 1] def receive (s : State) (r : Reply P) : Verdict × State :=
  if s.pending ∧ r.key = key s then
    (.settled,{s with pending := false,goal := s.goal.map fun g => Goal.settle g (d.amount r.payload) (d.update r.payload)})
  else (.stale,s)

@[coder_level 1] def apply (s : State) : Event P → Verdict × State
  | .command cmd x => command s cmd x
  | .dispatch ok => send s ok
  | .reply r => receive d s r
  | .stop limited => park s limited
  | .reopen => park s false

@[coder_level 1] def next (s : State) (a : Event P) := (apply d s a).2

-- Pre-state projection. No event other than a matching reply contributes.
@[coder_level 1] def accepted (s : State) : Event P → List (Reply P)
  | .reply r => if s.pending ∧ r.key = key s then [r] else []
  | _ => []

@[coder_level 2] def replies (s : State) : List (Event P) → List (Reply P)
  | [] => []
  | a :: xs => accepted s a ++ replies (next d s a) xs

@[coder_level 2] def run (s : State) (xs : List (Event P)) := xs.foldl (next d) s

@[coder_invariant, coder_level 2] def Valid (owner : Nat) (s : State) : Prop :=
  s.owner = owner ∧ (s.pending → active s ∧ 0 < s.issued) ∧
  ∀ g, s.goal = some g → 0 < s.revision ∧
    (g.status = .active → 0 < s.run ∧ g.turn = max 1 s.issued ∧ room g)

@[coder_invariant, coder_level 2] def Advances (s t : State) : Prop :=
  s.owner = t.owner ∧ s.revision ≤ t.revision ∧ s.run ≤ t.run ∧
  (s.run = t.run → s.issued ≤ t.issued ∧ (s.issued = t.issued → t.pending → s.pending))

@[coder_level 1] def Explicit : Event P → Prop
  | .command (.replace ..) _ | .command (.edit (some _)) _ | .command .resume _ => True
  | _ => False

@[coder_level 2] def Good (owner : Nat) (s : State) (a : Event P) (v : Verdict) (t : State) : Prop :=
  Valid owner t ∧ Advances s t ∧
  (t.run ≠ s.run → Explicit a ∧ v = .started) ∧
  (active t → active s ∨ t.run = s.run + 1)

variable {owner : Nat} {s : State}

@[coder_level 2] abbrev GoodAt (owner : Nat) (s : State) (a : Event P) (r : Verdict × State) :=
  Good owner s a r.1 r.2

@[coder_level 2] theorem unchanged (ok : Valid owner s) (a : Event P) (v : Verdict) :
    GoodAt owner s a (v,s) := by
  simp [GoodAt,Good,Advances,ok]

@[coder_level 2] theorem launch_safe (ok : Valid owner s) (free : s.pending = false)
    (g : Goal.State) (x : Checks) (b : Bool) (positive : 0 < s.revision + b.toNat)
    (a : Event P) (explicit : Explicit a) : GoodAt owner s a (launch s x g b) := by
  unfold launch
  split; exact unchanged ok _ _
  split; exact unchanged ok _ _
  rename_i can
  split; exact unchanged ok _ _
  have room' : room g := by
    intro n hn
    simp [Option.mem_def] at hn
    simp [hn] at can; omega
  simp [GoodAt,Good,Valid,Advances,free,ok.1,positive,explicit]; exact room'

@[coder_level 2] theorem commands (ok : Valid owner s) (cmd : Command) (x : Checks) :
    GoodAt owner s (Event.command (P := P) cmd x) (command s cmd x) := by
  cases busy : s.pending with
  | true => cases cmd <;> simp only [command,inFlight,busy,↓reduceIte] <;> exact unchanged ok _ _
  | false =>
    cases cmd with
    | inspect => simp only [command,busy,Bool.false_eq_true,↓reduceIte]; exact unchanged ok _ _
    | clear =>
      simp only [command,busy,Bool.false_eq_true,↓reduceIte,store]; split
      · simp [GoodAt,Good,Valid,Advances,ok.1,busy,active]
      · exact unchanged ok _ _
    | replace t budget answer =>
      simp only [command,busy,Bool.false_eq_true,↓reduceIte]
      split; exact unchanged ok _ _
      split
      · split <;> exact unchanged ok _ _
      · exact launch_safe ok busy _ _ _ (by simp) _ trivial
    | pause =>
      cases h : s.goal with
      | none => simp only [command,busy,Bool.false_eq_true,↓reduceIte,h]; exact unchanged ok _ _
      | some g =>
        simp only [command,busy,Bool.false_eq_true,↓reduceIte,h]; split; exact unchanged ok _ _
        unfold store; split
        · simp [GoodAt,Good,Valid,Advances,ok.1,busy,active,(ok.2.2 g h).1]
        · exact unchanged ok _ _
    | resume =>
      cases h : s.goal with
      | none => simp only [command,busy,Bool.false_eq_true,↓reduceIte,h]; exact unchanged ok _ _
      | some g =>
        simp only [command,busy,Bool.false_eq_true,↓reduceIte,h]
        exact launch_safe ok busy _ _ false (by simpa using (ok.2.2 g h).1) _ trivial
    | edit text =>
      cases h : s.goal with
      | none => simp only [command,busy,Bool.false_eq_true,↓reduceIte,h]; exact unchanged ok _ _
      | some g =>
        cases text with
        | none => simp only [command,busy,Bool.false_eq_true,↓reduceIte,h]; exact unchanged ok _ _
        | some t =>
          simp only [command,busy,Bool.false_eq_true,↓reduceIte,h]; split; exact unchanged ok _ _
          split; exact launch_safe ok busy _ _ _ (by simp) _ trivial
          unfold store; split
          · simp [GoodAt,Good,Valid,Advances,ok.1,busy,active,h]; exact (ok.2.2 g h).2
          · exact unchanged ok _ _

@[coder_level 2] theorem dispatch_safe (ok : Valid owner s) (allow : Bool) :
    GoodAt owner s (Event.dispatch (P := P) allow) (send s allow) := by
  unfold send; split; exact unchanged ok _ _
  split
  · rename_i g h
    split
    · rename_i on
      simp at on
      obtain ⟨pos,prior⟩ := ok.2.2 g h
      obtain ⟨run,_,bound⟩ := prior on.2
      simp [GoodAt,Good,Valid,Advances,ok.1,active,h,pos,on.2,run]; exact bound
    · exact unchanged ok _ _
  · exact unchanged ok _ _

@[coder_level 2] theorem park_safe (ok : Valid owner s) (limited : Bool) (a : Event P) :
    GoodAt owner s a (park s limited) := by
  cases busy : s.pending with
  | true => simp only [park,busy,↓reduceIte]; exact unchanged ok _ _
  | false =>
    cases h : s.goal with
    | none => simp [park,GoodAt,Good,Valid,Advances,ok.1,busy,active,h]
    | some g =>
      have inactive := Goal.no_unattended_restart g
      simp only [park,busy,Bool.false_eq_true,↓reduceIte,h,Option.map_some]; split <;>
        simp [GoodAt,Good,Valid,Advances,ok.1,busy,active,(ok.2.2 g h).1,inactive]

@[coder_level 1] theorem settle_room (g : Goal.State) (n : Option Nat) (u : Goal.Update)
    (on : g.status = .active) (live : (Goal.settle g n u).status = .active) :
    room (Goal.settle g n u) := by
  intro cap mem
  have eq := (Goal.model_cannot_rewrite g n u).2.1
  rw [eq] at mem
  simp [Option.mem_def] at mem
  simp [Goal.settle,on,mem] at live ⊢
  split at live <;> simp_all <;> omega

@[coder_level 2] theorem receive_safe (ok : Valid owner s) (r : Reply P) :
    GoodAt owner s (.reply r) (receive d s r) := by
  unfold receive; split
  · rename_i hit
    have on := (ok.2.1 hit.1).1
    obtain ⟨g,h,ag⟩ : ∃ g, s.goal = some g ∧ g.status = .active := by
      cases h : s.goal <;> simp [active,h] at on ⊢; exact on
    obtain ⟨positive,prior⟩ := ok.2.2 g h
    obtain ⟨run,turn,_⟩ := prior ag
    have eq : (Goal.settle g (d.amount r.payload) (d.update r.payload)).turn = g.turn := by
      simp [Goal.settle,ag]
    simp [GoodAt,Good,Valid,Advances,ok.1,on,h,positive,run,eq,turn]
    exact settle_room _ _ _ ag
  · exact unchanged ok _ _

@[coder_level 2] theorem preserve (ok : Valid owner s) (a : Event P) :
    GoodAt owner s a (apply d s a) := by
  cases a with
  | command cmd x => exact commands ok cmd x
  | dispatch allow => exact dispatch_safe ok allow
  | reply r => exact receive_safe d ok r
  | stop limited => exact park_safe ok limited _
  | reopen => exact park_safe ok false _

@[coder_level 2] theorem initial (i : Nat) : Valid i {owner := i} := by simp [Valid]

@[coder_level 2] theorem Advances.trans {a b c : State} (ab : Advances a b) (bc : Advances b c) :
    Advances a c := by
  obtain ⟨o,r,n,h⟩ := ab
  obtain ⟨o',r',n',h'⟩ := bc
  refine ⟨o.trans o',Nat.le_trans r r',Nat.le_trans n n',?_⟩
  intro eq
  obtain ⟨t,p⟩ := h (by omega)
  obtain ⟨u,q⟩ := h' (by omega)
  exact ⟨by omega,fun e pending => p (by omega) (q (by omega) pending)⟩

@[coder_level 2] theorem history (ok : Valid owner s) (xs : List (Event P)) :
    Valid owner (run d s xs) ∧ Advances s (run d s xs) := by
  induction xs generalizing s with
  | nil => exact ⟨ok,by simp [Advances,run]⟩
  | cons a xs ih =>
    have step := preserve d ok a
    obtain ⟨final,more⟩ := ih step.1
    exact ⟨final,step.2.1.trans more⟩

@[coder_level 2] theorem unattended (ok : Valid owner s) (xs : List (Event P))
    (noUser : ∀ a ∈ xs, ¬ Explicit a) :
    (run d s xs).run = s.run ∧ (active (run d s xs) → active s) := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,id⟩
  | cons a xs ih =>
    simp only [List.forall_mem_cons] at noUser
    have step := preserve d ok a
    have same : (next d s a).run = s.run := by
      apply Classical.byContradiction; intro ne; exact noUser.1 (step.2.2.1 ne).1
    obtain ⟨eq,on⟩ := ih step.1 noUser.2
    refine ⟨eq.trans same,?_⟩
    intro live
    rcases step.2.2.2 (on live) with prior | bump
    · exact prior
    · unfold next at same; omega

-- Permanently dead authority, not merely an as-yet-unissued future key.
@[coder_invariant, coder_level 2] def Retired (s : State) (k : Key) : Prop :=
  k.owner ≠ s.owner ∨ k.revision < s.revision ∨ k.run < s.run ∨
  (k.run = s.run ∧ (k.turn < s.issued ∨ (k.turn = s.issued ∧ s.pending = false)))

@[coder_level 2] theorem Retired.later {k : Key} {t : State} (dead : Retired s k)
    (more : Advances s t) : Retired t k := by
  obtain ⟨owner,rev,runs,turns⟩ := more
  unfold Retired at *
  by_cases eq : s.run = t.run
  · obtain ⟨n,h⟩ := turns eq
    grind
  · omega

@[coder_level 1] theorem decision (s : State) (r : Reply P) :
    ((receive d s r).1 = .settled ↔ s.pending ∧ r.key = key s) ∧
    (accepted s (.reply r) = [r] ↔ (receive d s r).1 = .settled) := by
  simp only [receive,accepted]; split <;> simp_all

@[coder_level 1] theorem stale (s : State) (r : Reply P) (bad : ¬(s.pending ∧ r.key = key s)) :
    receive d s r = (.stale,s) ∧ accepted s (.reply r) = [] := by
  simp [receive,accepted,bad]

@[coder_level 2] theorem no_late (ok : Valid owner s) (xs : List (Event P)) (r : Reply P)
    (dead : Retired s r.key) :
    let t := run d s xs
    receive d t r = (.stale,t) ∧ accepted t (.reply r) = [] := by
  intro t
  have gone : Retired t r.key := dead.later (history d ok xs).2
  apply stale
  rintro ⟨pending,eq⟩
  simp [Retired,eq,key,pending] at gone

@[coder_level 2] theorem retired_absent (ok : Valid owner s) (xs : List (Event P)) (k : Key)
    (dead : Retired s k) : k ∉ (replies d s xs).map Reply.key := by
  induction xs generalizing s with
  | nil => simp [replies]
  | cons a xs ih =>
    have step := preserve d ok a
    have rest := ih step.1 (dead.later step.2.1)
    rw [replies,List.map_append,List.mem_append,not_or]
    refine ⟨?_,rest⟩
    cases a with
    | reply r =>
      simp only [accepted]; split
      · rename_i h
        intro mem
        have eq : k = r.key := by simpa using mem
        simp [Retired,eq,h.2,key,h.1] at dead
      · simp
    | _ => simp [accepted]

@[coder_level 2] theorem unique (ok : Valid owner s) (xs : List (Event P)) :
    ((replies d s xs).map Reply.key).Nodup := by
  induction xs generalizing s with
  | nil => simp [replies]
  | cons a xs ih =>
    have step := (preserve d ok a).1
    have rest := ih step
    rw [replies,List.map_append]
    cases a with
    | reply r =>
      simp only [accepted]; split
      · rename_i hit
        have gone : Retired (next d s (.reply r)) r.key := by
          simp [Retired,next,apply,receive,hit.1,hit.2,key]
        exact List.nodup_cons.mpr ⟨retired_absent d step xs _ gone,rest⟩
      · exact rest
    | _ => exact rest

@[coder_level 2] theorem owned (ok : Valid owner s) (xs : List (Event P)) :
    ∀ r ∈ replies d s xs, r.key.owner = owner := by
  intro r mem
  apply Classical.byContradiction; intro bad
  exact retired_absent d ok xs r.key (.inl (by rw [ok.1]; exact bad)) (List.mem_map.mpr ⟨r,mem,rfl⟩)

@[coder_level 2] theorem append (s : State) (xs ys : List (Event P)) :
    run d s (xs ++ ys) = run d (run d s xs) ys ∧
    replies d s (xs ++ ys) = replies d s xs ++ replies d (run d s xs) ys := by
  refine ⟨List.foldl_append,?_⟩
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => simp only [List.cons_append,replies,ih,List.append_assoc]; rfl

-- The caller owns the accumulator; even a clear/replacement cannot call
-- its reset function. No price or receipt reconstruction is needed here.
@[coder_level 2] def accumulate {L : Type} (record : L → P → L) (l : L) (s : State)
    (xs : List (Event P)) : L := (replies d s xs).foldl (fun z r => record z r.payload) l

@[coder_level 2] theorem extend {L : Type} (record : L → P → L) (l : L) (s : State)
    (xs ys : List (Event P)) :
    accumulate d record l s (xs ++ ys) =
      accumulate d record (accumulate d record l s xs) (run d s xs) ys := by
  simp only [accumulate,(append d s xs ys).2,List.foldl_append]

@[coder_level 2] theorem local_only (s : State) (xs : List (Event P)) (cmd : Command) (x : Checks) :
    replies d s (xs ++ [.command cmd x]) = replies d s xs := by
  simp [(append d s xs _).2,replies,accepted]

@[coder_level 1] theorem frozen (busy : s.pending = true) (cmd : Command) (x : Checks) :
    (command s cmd x).2 = s ∧ (cmd ≠ .inspect → command s cmd x = (.busy,s)) ∧
    command s .inspect x = (.shown s.goal,s) ∧ send s true = (.busy,s) := by
  cases cmd <;> simp [command,inFlight,send,busy]

-- Exact start gate after validation, confirmation and any completed edit.
@[coder_level 1] theorem launch_iff (s : State) (x : Checks) (g : Goal.State) (b : Bool) :
    (launch s x g b).1 = .started ↔ x.pass ∧ g.status ≠ .complete ∧
      g.status ≠ .budgetLimited ∧ room g ∧ x.persist := by
  cases h : g.budget <;> simp [launch,room,h] <;> grind

@[coder_level 1] theorem failures (s : State) (cmd : Command) (x : Checks)
    (failed : (command s cmd x).1 ≠ .started ∧ (command s cmd x).1 ≠ .saved) :
    (command s cmd x).2 = s := by
  cases cmd <;> simp only [command,inFlight,launch,store] at failed ⊢ <;> grind

@[coder_level 1] theorem persisted (s : State) (cmd : Command) (x : Checks)
    (failed : x.persist = false) : (command s cmd x).2 = s := by
  cases cmd <;> simp [command,inFlight,launch,store,failed] <;> grind

@[coder_level 1] theorem confirm {g : Goal.State} (free : s.pending = false) (old : s.goal = some g)
    (unfinished : g.status ≠ .complete) (text : Text) (budget : Option Nat) (x : Checks)
    (answer : Choice) (no : answer ≠ .confirm) :
    (command s (.replace text budget answer) x).2 = s := by
  simp [command,free,old,unfinished,no]; grind

@[coder_level 1] theorem edits {g : Goal.State} (free : s.pending = false) (old : s.goal = some g)
    (text : Text) (x : Checks) :
    let result := command s (.edit (some text)) x
    (∃ g', result.2.goal = some g' ∧ g'.used = g.used ∧ g'.budget = g.budget) ∧
    (result.1 = .started ↔ text.ok ∧ g.status = .complete ∧ x.pass ∧ room g ∧ x.persist) ∧
    (result.1 = .saved → g.status ≠ .complete ∧ result.2.goal = some {g with objective := text.label}) ∧
    (result.1 = .started ∨ result.1 = .saved → result.2.revision = s.revision + 1) := by
  intro result
  have gate : (launch s x {g with objective := text.label,status := .paused} true).1 = .started ↔
      x.pass ∧ room g ∧ x.persist := by rw [launch_iff]; simp [room]
  refine ⟨?_,?_,?_,?_⟩
  · simp only [result,command,free,Bool.false_eq_true,↓reduceIte,old,store,launch]
    repeat first | split | exact ⟨g,old,rfl,rfl⟩ | exact ⟨_,rfl,rfl,rfl⟩
  · simp only [result,command,free,Bool.false_eq_true,↓reduceIte,old]
    split; simp_all
    split
    · rw [gate]; grind
    · simp [store]; grind
  · simp only [result,command,free,Bool.false_eq_true,↓reduceIte,old,store,launch]; grind
  · simp only [result,command,free,Bool.false_eq_true,↓reduceIte,old,store,launch]; grind

@[coder_level 1] theorem restart {g : Goal.State} (free : s.pending = false) (old : s.goal = some g)
    (x : Checks) :
    ((command s .resume x).1 = .started ↔ x.pass ∧ g.status ≠ .complete ∧
      g.status ≠ .budgetLimited ∧ room g ∧ x.persist) ∧
    ((command s .resume x).1 = .started →
      (command s .resume x).2 = {s with run := s.run + 1,issued := 0, goal := some {g with turn := 1,status := .active}}) := by
  simp only [command,free,Bool.false_eq_true,↓reduceIte,old]
  exact ⟨launch_iff ..,by simp [launch]; grind⟩

@[coder_level 2] theorem match_key (ok : Valid owner s) (r : Reply P)
    (hit : (receive d s r).1 = .settled) :
    ∃ g, s.goal = some g ∧ g.status = .active ∧ s.pending ∧
      r.key = ⟨owner,s.revision,s.run,g.turn⟩ ∧
      (receive d s r).2 = {s with pending := false, goal := some (Goal.settle g (d.amount r.payload) (d.update r.payload))} ∧
      Retired (receive d s r).2 r.key := by
  obtain ⟨pending,eq⟩ := (decision d s r).1.mp hit
  obtain ⟨on,pos⟩ := ok.2.1 pending
  cases h : s.goal with
  | none => simp [active,h] at on
  | some g =>
    simp [active,h] at on
    have turn : g.turn = s.issued := by rw [((ok.2.2 g h).2 on).2.1]; omega
    refine ⟨g,rfl,on,pending,?_,?_,?_⟩ <;>
      simp [receive,pending,eq,h,Retired,key,ok.1,turn]

@[coder_level 1] theorem exact_budget (g : Goal.State) (cap n : Nat) (u : Goal.Update)
    (on : g.status = .active) (budget : g.budget = some cap) (hit : g.used + n = cap) :
    (Goal.settle g (some n) u).status = .budgetLimited :=
  Goal.budget_first g n cap u on budget (by omega)

@[coder_level 1] theorem block_iff (g : Goal.State) (n : Option Nat) (u : Goal.Update)
    (on : g.status = .active) :
    (Goal.settle g n u).status = .blocked ↔ u = .blocked ∧ 3 ≤ g.turn ∧
      ∀ cap ∈ g.budget, n.isSome ∧ g.used + n.getD 0 < cap := by
  cases h : g.budget <;> cases n <;> cases u <;> simp [Goal.settle,h,on] <;> grind

@[coder_level 1] theorem parked (free : s.pending = false) (limited : Bool) :
    active (park s limited).2 = false := by
  cases g : s.goal <;> simp [park,active,free,g,Goal.reopen] <;> grind

@[coder_level 1] theorem start_authority (s : State) (cmd : Command) (x : Checks)
    (hit : (command s cmd x).1 = .started) :
    s.pending = false ∧ x.pass ∧ x.persist ∧
    (match cmd with
     | .resume => ∃ g, s.goal = some g ∧ g.status ≠ .complete ∧ g.status ≠ .budgetLimited ∧ room g
     | .edit (some text) => text.ok ∧ ∃ g, s.goal = some g ∧ g.status = .complete ∧ room g
     | .replace text _ choice => text.ok ∧ (s.goal.any (·.status != .complete) → choice = .confirm)
     | _ => False) := by
  have free : s.pending = false := by
    cases h : s.pending with
    | false => rfl
    | true => cases cmd <;> simp [command,h,inFlight] at hit
  refine ⟨free,?_⟩
  cases cmd with
  | resume =>
    cases h : s.goal with
    | none => simp [command,free,h] at hit
    | some g =>
      obtain ⟨pass,a,b,room',save⟩ := (restart free h x).1.mp hit
      exact ⟨pass,save,g,rfl,a,b,room'⟩
  | edit text =>
    cases h : s.goal with
    | none => simp [command,free,h] at hit
    | some g =>
      cases text with
      | none => simp [command,free,h] at hit
      | some t =>
        obtain ⟨valid,done,pass,r,save⟩ := (edits free h t x).2.1.mp hit
        exact ⟨pass,save,valid,g,rfl,done,r⟩
  | replace t budget ans =>
    simp [command,free,launch] at hit; grind
  | _ => simp [command,free,store] at hit <;> grind

@[coder_level 1] theorem issued_key (s : State) (allowed : Bool) (hit : (send s allowed).1 = .sent) :
    allowed ∧ s.pending = false ∧ active s ∧ (send s allowed).2.pending ∧
    key (send s allowed).2 = ⟨s.owner,s.revision,s.run,s.issued + 1⟩ := by
  unfold send at hit ⊢; split at hit
  · cases hit
  · rename_i free
    cases h : s.goal <;> simp [free,h] at hit ⊢ <;> simp_all [active,key] <;> grind

@[coder_level 1] theorem accepted_iff (s : State) (a : Event P) (r : Reply P) :
    r ∈ accepted s a ↔ a = .reply r ∧ (apply d s a).1 = .settled := by
  cases a with
  | reply result => simp only [accepted,apply]; rw [(decision d s result).1]; split <;> simp_all <;> grind
  | _ => simp [accepted]

@[coder_level 2] theorem at_position (s : State) (xs ys : List (Event P)) (r : Reply P)
    (hit : (receive d (run d s xs) r).1 = .settled) :
    replies d s (xs ++ .reply r :: ys) = replies d s xs ++ r ::
      replies d (next d (run d s xs) (.reply r)) ys := by
  have singleton := (decision d _ _).2.mpr hit
  rw [(append d s xs _).2,replies,singleton]; rfl

@[coder_level 2] def Allowed (s : State) (a : Event P) (v : Verdict) : Prop :=
  match a with
  | .command _ x => (v = .started → s.pending = false ∧ x.pass ∧ x.persist ∧ Explicit a) ∧
      (v = .saved → s.pending = false ∧ x.persist)
  | .dispatch pass => v = .sent → pass ∧ s.pending = false ∧ active s
  | .reply r => v = .settled → s.pending ∧ active s ∧ r.key = key s
  | .stop _ | .reopen => v = .parked → s.pending = false

@[coder_level 2] def machine (i : Nat) : Machine State (Event P × Verdict) where
  init s := s = {owner := i}
  valid := Valid i
  step s a t := apply d s a.1 = (a.2,t)
  permitted s a := Allowed s a.1 a.2

@[coder_level 2] theorem authorization (ok : Valid owner s) (a : Event P) :
    Allowed s a (apply d s a).1 := by
  cases a with
  | command cmd x =>
    constructor
    · intro start
      obtain ⟨free,pass,save,what⟩ := start_authority s cmd x start
      refine ⟨free,pass,save,?_⟩
      cases cmd with
      | edit t => cases t <;> simp_all [Explicit]
      | _ => simp_all [Explicit]
    · change (command s cmd x).1 = .saved → _
      cases cmd <;> simp [command,inFlight,store,launch] <;> grind
  | dispatch pass =>
    intro hit
    obtain ⟨allowed,free,on,_⟩ := issued_key s pass hit
    exact ⟨allowed,free,on⟩
  | reply r =>
    intro hit
    obtain ⟨pending,matched⟩ := (decision d s r).1.mp hit
    exact ⟨pending,(ok.2.1 pending).1,matched⟩
  | stop | reopen => cases h : s.pending <;> simp [Allowed,apply,park,h]

@[coder_level 2] theorem safe (i : Nat) : Safe (machine d i) := by
  constructor
  · rintro _ rfl; exact initial i
  · rintro s ⟨a,v⟩ t ok hit
    change apply d s a = (v,t) at hit
    have allow := authorization d (owner := i) ok a
    have good := (preserve d (owner := i) ok a).1
    rw [hit] at allow good
    exact ⟨allow,good⟩

@[coder_level 2] theorem reachable (i : Nat) (xs : List (Event P)) :
    Reachable (machine d i) (run d {owner := i} xs) := by
  have go {s : State} (reach : Reachable (machine d i) s) (ys : List (Event P)) :
      Reachable (machine d i) (run d s ys) := by
    induction ys generalizing s with
    | nil => exact reach
    | cons a ys ih => exact ih (.next (e := (a,(apply d s a).1)) reach rfl)
  exact go (.start rfl) xs

@[coder_level 0] def used (s : State) := (s.goal.map Goal.State.used).getD 0
@[coder_level 1] def resets : Event P → Prop
  | .command (.replace ..) _ | .command .clear _ => True
  | _ => False

@[coder_level 2] theorem nondecreasing (s : State) (a : Event P) (no : ¬ resets a) :
    used s ≤ used (next d s a) := by
  cases a with
  | command cmd x =>
    cases cmd with
    | replace | clear => exact False.elim (no trivial)
    | edit text =>
      cases busy : s.pending with
      | true => simp [used,next,apply,command,busy,inFlight]
      | false =>
        cases h : s.goal with
        | none => simp [used,h]
        | some g =>
          cases text with
          | none => simp [used,next,apply,command,h,busy]
          | some t =>
            obtain ⟨g',goal,eq,_⟩ := (edits busy h t x).1
            simp [used,next,apply,h,goal,eq]
    | _ => simp [used,next,apply,command,store,launch,inFlight] <;> grind
  | reply r =>
    cases h : s.goal with
    | none => simp [used,h]
    | some g =>
      simp [used,next,apply,receive,h]; split
      · exact (Goal.model_cannot_rewrite g _ _).2.2
      · simp [h]
  | _ => cases h : s.goal <;> simp [used,next,apply,send,park,Goal.reopen,h] <;> grind

@[coder_level 2] theorem usage_history (s : State) (xs : List (Event P)) (no : ∀ a ∈ xs, ¬ resets a) :
    used s ≤ used (run d s xs) := by
  induction xs generalizing s with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    simp only [List.forall_mem_cons] at no
    exact Nat.le_trans (nondecreasing d s a no.1) (ih _ no.2)

-- Revision identifies an objective incarnation, not a hash of its text.
-- Even a successful clear of an empty slot is a new tombstone.
@[coder_level 1] def revises : Command → Bool
  | .clear | .replace .. | .edit (some _) => true
  | _ => false

@[coder_level 1] theorem versions (s : State) (cmd : Command) (x : Checks) :
    let (v,t) := command s cmd x
    t.run = s.run + (decide (v = .started)).toNat ∧
    t.revision = s.revision + (if (v = .started ∨ v = .saved) then (revises cmd).toNat else 0) ∧
    (v = .started → active t ∧ t.pending = false ∧ t.issued = 0) := by
  cases busy : s.pending with
  | true => cases cmd <;> simp [command,busy,inFlight]
  | false =>
    cases cmd <;> simp [command,busy,launch,store,revises,active] <;>
      repeat' first | simp_all | split

@[coder_level 2] theorem no_duplicate (ok : Valid owner s) (r : Reply P)
    (hit : (receive d s r).1 = .settled) (xs : List (Event P)) (payload : P) :
    let t := run d (receive d s r).2 xs
    receive d t ⟨r.key,payload⟩ = (.stale,t) ∧ accepted t (.reply ⟨r.key,payload⟩) = [] := by
  obtain ⟨_,_,_,_,_,_,dead⟩ := match_key d ok r hit
  exact no_late d (receive_safe d ok r).1 xs ⟨r.key,payload⟩ dead

namespace Example
@[coder_level 0] abbrev Data := Option Nat × Goal.Update
@[coder_level 0] def decode : Decode Data := ⟨Prod.fst,Prod.snd⟩
@[coder_level 1] def seed : State := {owner := 17}
@[coder_level 0] def first : Reply Data := ⟨⟨17,1,1,1⟩,some 2,.complete⟩
@[coder_level 0] def attempt (turn n : Nat) : Reply Data := ⟨⟨17,2,2,turn⟩,some n,.blocked⟩
@[coder_level 0] def finish : Reply Data := ⟨⟨17,3,3,1⟩,some 4,.complete⟩
@[coder_level 0] def create : Command := .replace ⟨10,4⟩ (some 10) .plain
@[coder_level 0] def replace (choice : Choice) : Command := .replace ⟨40,6⟩ (some 9) choice
@[coder_level 1] def completed : List (Event Data) :=
  [.command create {},.dispatch true,.command .clear {},.reply first,.reply first]
@[coder_level 1] def edited := completed ++ [.command (.edit (some ⟨20,5⟩)) {},.dispatch true]
@[coder_level 1] def early := edited ++ [.reply first,.reply (attempt 1 1)]
@[coder_level 1] def blocked := early ++ [.dispatch true,.reply (attempt 2 2),.dispatch true,.reply (attempt 3 1)]
@[coder_level 1] def paused := blocked ++ [.command .pause {},.command (.edit (some ⟨30,2⟩)) {}]
@[coder_level 1] def limited := paused ++ [.command .resume {},.dispatch true,.reply finish]
@[coder_level 1] def replaced := limited ++ [.command (replace .confirm) {},.dispatch true,.reply finish]
@[coder_level 1] def cleared := replaced ++ [.reply ⟨⟨17,4,4,1⟩,none,.complete⟩,.command .clear {}]
@[coder_level 2] def after (xs : List (Event Data)) := run decode seed xs

@[coder_level 2] theorem witnesses :
    Reachable (machine decode 17) (after cleared) ∧
    (after completed).goal = some ⟨10,.complete,some 10,2,1⟩ ∧
    (after edited).goal = some ⟨20,.active,some 10,2,1⟩ ∧
    (after early).goal = some ⟨20,.active,some 10,3,1⟩ ∧
    (after blocked).goal = some ⟨20,.blocked,some 10,6,3⟩ ∧
    (after paused).goal = some ⟨30,.paused,some 10,6,3⟩ ∧
    (after limited).goal = some ⟨30,.budgetLimited,some 10,10,1⟩ ∧
    (after replaced).goal = some ⟨40,.active,some 9,0,1⟩ ∧
    (after replaced).pending = true ∧ after cleared = ⟨17,none,5,4,1,false⟩ ∧
    replies decode seed cleared = [first,attempt 1 1,attempt 2 2,attempt 3 1,finish,
      ⟨⟨17,4,4,1⟩,none,.complete⟩] := by
  exact ⟨reachable decode 17 cleared,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

@[coder_level 2] theorem refusals :
    let done := after completed
    let stop := after limited
    command done .inspect {} = (.shown done.goal,done) ∧
    command done .resume {} = (.ended,done) ∧
    command done (.edit (some ⟨11,4⟩)) {transport := false} = (.preflight,done) ∧
    command done (.edit (some ⟨11,4⟩)) {persist := false} = (.saveFailed,done) ∧
    command stop .resume {} = (.ended,stop) ∧
    command stop (replace .keep) {} = (.kept,stop) ∧
    command stop (replace .plain) {} = (.confirmationRequired,stop) ∧
    command stop (replace .confirm) {persist := false} = (.saveFailed,stop) ∧
    command (after edited) .clear {} = (.busy,after edited) ∧
    (receive decode (after edited) first).1 = .stale ∧
    (run decode seed (cleared ++ [.command create {}])).revision = 6 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Example
end Coder.System.Lifecycle
