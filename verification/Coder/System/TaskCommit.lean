import Coder.System.CheckpointGate

/-! One local checkpoint, no migration, competing writer, pending turn or
external edit. C, T, M, B are checkpoint, transcript, metadata and backup.
An atomic write failure is a cut *before* the named replacement. Ledgers
are already computed snapshots, not another call or a pricing operation. -/
namespace Coder.System.TaskCommit

@[coder_level 1] structure Version where
  image : CheckpointGate.Image
  bill : Accounting.Ledger
  economics : SessionEconomics.Session
  rollback : Option (List Nat) := none

@[coder_level 0] def Version.good (y : Version) := y.rollback.getD y.image.items

@[coder_level 1] structure Disk where
  raw : Option (List Nat)
  good : Option (List Nat)
  metadata : Option Version
  staged : Option (Option (List Nat) × Version) := none

-- None represents a pristine task directory, not an unreadable M.
@[coder_level 1] def clean (x : Option Version) : Disk :=
  ⟨x.map (·.image.items),x.map Version.good,x,none⟩

@[coder_level 0] inductive Store | task | chat

-- On replay the first two cuts are read/validation failure. The stat
-- after T on replay has the same durable cut as failure at the first file.
@[coder_level 0] inductive Cut | encode | stage | install | first | second | unlink | done
  deriving DecidableEq

-- Complete the suffix with C still present. Only the regular completion
-- removes C. In particular no cleanup runs on an error exit.
@[coder_level 2] def suffix (mode : Store) (d : Disk) (y : Version) (cut : Cut) : Disk :=
  let installed := {d with raw := some y.image.items}
  let first := match mode with
    | .task => {installed with metadata := some y}
    | .chat => {installed with good := some y.good}
  let both := match mode with
    | .task => {first with good := some y.good}
    | .chat => {first with metadata := some y}
  match cut with
  | .encode | .stage | .install => d
  | .first => installed
  | .second => first
  | .unlink => both
  | .done => {both with staged := none}

variable (mode : Store) (x : Option Version) (y : Version) (cut : Cut)

@[coder_level 2] def publish : Disk :=
  let d := clean x
  match cut with
  | .encode | .stage => d
  | _ => suffix mode {d with staged := some (d.raw,y)} y cut

@[coder_level 1] def winner : Option Version :=
  match cut with
  | .encode | .stage => x
  | _ => some y

-- Independent file-by-file contract, not merely eventual convergence.
@[coder_level 2] theorem ordering :
    let d := publish mode x y cut
    d.raw = (match cut with
      | .encode | .stage | .install => (clean x).raw
      | _ => some y.image.items) ∧
    d.metadata = (match cut,mode with
      | .second,.task | .unlink,_ | .done,_ => some y
      | _,_ => x) ∧
    d.good = (match cut,mode with
      | .second,.chat | .unlink,_ | .done,_ => some y.good
      | _,_ => (clean x).good) ∧
    d.staged = (match cut with
      | .encode | .stage | .done => none
      | _ => some ((clean x).raw,y)) := by
  cases mode <;> cases cut <;> exact ⟨rfl,rfl,rfl,rfl⟩

-- Same failing operation, different contract. A task has published BOTH
-- input ledgers already. Chat still exposes the old M. Both retain C.
@[coder_level 3] theorem good_failure :
    let task := publish .task x y .second
    let chat := publish .chat x y .first
    task.raw = some y.image.items ∧ chat.raw = task.raw ∧ task.good = (clean x).good ∧
    chat.good = task.good ∧ task.staged = some ((clean x).raw,y) ∧ chat.staged = task.staged ∧
    task.metadata.map (·.bill) = some y.bill ∧ task.metadata.map (·.economics) = some y.economics ∧
    chat.metadata = x ∧ (x ≠ some y → task.metadata ≠ chat.metadata) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,Ne.symm⟩

@[coder_level 1] def Compatible (d : Disk) (old : Option (List Nat)) (v : Version) : Prop :=
  d.raw = none ∨ d.raw = old ∨ d.raw = some v.image.items

-- Only claims the supported domain. An incompatible staged file requires
-- an external-edit policy outside this local transaction.
@[coder_invariant, coder_level 2] def Recoverable (target : Option Version) (d : Disk) : Prop :=
  d = clean target ∨ ∃ old v, target = some v ∧ d.staged = some (old,v) ∧ Compatible d old v

@[coder_level 2] theorem recoverable : Recoverable (winner x y cut) (publish mode x y cut) := by
  cases cut
  · exact .inl rfl
  · exact .inl rfl
  · exact .inr ⟨(clean x).raw,y,rfl,rfl,.inr (.inl rfl)⟩
  · exact .inr ⟨(clean x).raw,y,rfl,rfl,.inr (.inr rfl)⟩
  · cases mode <;> exact .inr ⟨(clean x).raw,y,rfl,rfl,.inr (.inr rfl)⟩
  · cases mode <;> exact .inr ⟨(clean x).raw,y,rfl,rfl,.inr (.inr rfl)⟩
  · cases mode <;> exact .inl rfl

-- Fresh-reader order is T, B, M, unlink in BOTH modes. A failed reader
-- returns no session; this operation retains only its persistent projection.
@[coder_level 2] def reload (d : Disk) (stop : Cut) : Disk :=
  match d.staged with
  | none => d
  | some (old,v) =>
    if d.raw = none ∨ d.raw = old ∨ d.raw = some v.image.items then suffix .chat d v stop else d

variable {target : Option Version} {d : Disk}

@[coder_level 2] theorem preserve (safe : Recoverable target d) :
    Recoverable target (reload d cut) := by
  rcases safe with rfl | ⟨old,v,rfl,h,ok⟩
  · exact .inl rfl
  unfold Compatible at ok
  simp only [reload,h,ite_eq_left ok]
  cases cut
  · exact .inr ⟨old,v,rfl,h,ok⟩
  · exact .inr ⟨old,v,rfl,h,ok⟩
  · exact .inr ⟨old,v,rfl,h,ok⟩
  · exact .inr ⟨old,v,rfl,h,.inr (.inr rfl)⟩
  · exact .inr ⟨old,v,rfl,h,.inr (.inr rfl)⟩
  · exact .inr ⟨old,v,rfl,h,.inr (.inr rfl)⟩
  · exact .inl rfl

@[coder_level 2] theorem complete (safe : Recoverable target d) : reload d .done = clean target := by
  rcases safe with rfl | ⟨old,v,rfl,h,ok⟩
  · rfl
  unfold Compatible at ok
  simp only [reload,h,ite_eq_left ok]
  rfl

@[coder_level 2] theorem repeated (before after : List Cut) :
    let base := publish mode x y cut
    let expected := clean (winner x y cut)
    let repaired := reload (before.foldl reload base) .done
    repaired = expected ∧ after.foldl reload repaired = expected := by
  let target := winner x y cut
  have keep (cs : List Cut) {t : Disk} (safe : Recoverable target t) :
      Recoverable target (cs.foldl reload t) := by
    induction cs generalizing t with
    | nil => exact safe
    | cons _ _ ih => exact ih (preserve _ safe)
  have fixed (cs : List Cut) : cs.foldl reload (clean target) = clean target := by
    induction cs with
    | nil => rfl
    | cons _ _ ih => exact ih
  intro base expected repaired
  have eq : repaired = expected := complete (keep before (recoverable mode x y cut))
  exact ⟨eq,by rw [eq]; exact fixed after⟩

-- In particular a second failure at M during repair leaves B installed;
-- replay must not accidentally depend on the opening store's mode.
@[coder_level 2] theorem replay_order (old : Option (List Nat)) (h : d.staged = some (old,y))
    (ok : Compatible d old y) :
    reload d cut = (match cut with
      | .encode | .stage | .install => d
      | .first => {d with raw := some y.image.items}
      | .second => {d with raw := some y.image.items, good := some y.good}
      | .unlink => {clean (some y) with staged := d.staged}
      | .done => clean (some y)) := by
  unfold Compatible at ok
  simp only [reload,h,ite_eq_left ok]
  cases cut <;> first | rfl | simp [suffix,clean,h]

-- Task visibility is stable even before a successful retry. The old B
-- need not match the current transcript (it can be a rollback target).
@[coder_level 2] theorem visible (attempts : List Cut) :
    let t := attempts.foldl reload (publish .task x y .second)
    t.metadata = some y ∧ t.raw = some y.image.items ∧ Recoverable (some y) t := by
  have keep (cs : List Cut) (s : Disk) (safe : Recoverable (some y) s)
      (m : s.metadata = some y) (r : s.raw = some y.image.items) :
      (cs.foldl reload s).metadata = some y ∧ (cs.foldl reload s).raw = some y.image.items ∧
        Recoverable (some y) (cs.foldl reload s) := by
    induction cs generalizing s with
    | nil => exact ⟨m,r,safe⟩
    | cons k _ ih =>
      apply ih _ (preserve k safe)
      all_goals
        rcases safe with rfl | ⟨old,v,eq,h,ok⟩
        · rfl
        cases eq
        rw [replay_order y k old h ok]
        cases k <;> first | rfl | assumption
  exact keep attempts _ (recoverable .task x y .second) rfl rfl

-- CheckpointGate.save assumes a simple one-item append, a real prior
-- transcript and no distinct backup. Use it only in that slice.
@[coder_level 1] def project (prior live : CheckpointGate.Image) (s : Disk) : CheckpointGate.State :=
  ⟨s.raw.getD [],s.good.getD [],(s.metadata.map (·.image)).getD prior,live,
    s.staged.map (fun p => p.2.image),0⟩

@[coder_level 3] theorem gate (a : Version) (item : Nat) (backup : a.rollback = none)
    (next : y.image = {a.image with items := a.image.items ++ [item], generation := a.image.generation+1}) (plain : y.rollback = none) :
    let chat := project a.image y.image (publish .chat (some a) y .first)
    let task := project a.image y.image (publish .task (some a) y .second)
    let fixed := project a.image y.image (clean (some y))
    chat = CheckpointGate.save a.image item true ∧ chat ≠ task ∧
    CheckpointGate.load chat = fixed ∧ CheckpointGate.load task = fixed ∧
    CheckpointGate.load fixed = fixed ∧ CheckpointGate.prepare fixed = fixed := by
  intro chat task fixed
  have old : chat = CheckpointGate.save a.image item true := by
    simp [chat,project,publish,clean,suffix,Version.good,backup,next,CheckpointGate.save,CheckpointGate.clean]
  have final : fixed = CheckpointGate.save a.image item false := by
    simp [fixed,project,clean,Version.good,plain,next,CheckpointGate.save,CheckpointGate.clean]
  have repaired : CheckpointGate.load chat = fixed := by rw [old,CheckpointGate.finish,final]
  obtain ⟨_,_,_,prepared,again⟩ := CheckpointGate.stable chat
  rw [repaired] at prepared again
  refine ⟨old,?_,repaired,?_,again,prepared⟩
  · intro eq
    have gen : a.image.generation = y.image.generation := congrArg (·.disk.generation) eq
    simp [next] at gen
  · change CheckpointGate.load {chat with disk := y.image} = fixed
    rw [old,final]
    simp [CheckpointGate.save,CheckpointGate.load,CheckpointGate.clean]

-- A reused chat object has an extra failure bit that even an exact
-- unchanged-file comparison (and no C) cannot discharge. Preserve probe
-- failures rather than treating a dirty revision as a successful reload.
@[coder_level 2] def refresh (cache : Recovery.Disk) (force : Bool) (checks : Refresh.Checks) :=
  let published := publish .chat x y cut
  DirtyRefresh.check cache (published.staged.isSome || cut != .done) force checks

@[coder_level 3] theorem reuse (cache : Recovery.Disk) (force : Bool) (checks : Refresh.Checks) :
    refresh x y cut cache force checks = .current ↔
    cut = .done ∧ cache.pending = false ∧ Refresh.check force checks = .current := by
  cases cut <;> simp [refresh,DirtyRefresh.current,publish,suffix]

@[coder_level 3] theorem no_checkpoint (cache : Recovery.Disk) (clear : cache.pending = false) :
    let h := publish .chat x y .stage
    h.staged = none ∧ DirtyRefresh.check cache h.staged.isSome false {} = .current ∧
    refresh x y .stage cache false {} = .reloaded := by
  refine ⟨rfl,(DirtyRefresh.current ..).mpr ⟨clear,rfl,rfl⟩,?_⟩
  simp only [refresh,DirtyRefresh.check,Refresh.check,clear]
  rfl

-- Returned failure, not process loss. The same writer keeps its failure
-- fence even when both files won and only checkpoint removal failed.
@[coder_level 0] inductive Status | error | interrupted | other
  deriving DecidableEq

@[coder_level 1] inductive Request where
  | result (status : Status) (interactive : Bool)
  | stopped (status : Status) -- stopped suffix that would otherwise save
  | saveMeta | checkpoint | journal | lastError

@[coder_level 0] inductive Write | resultFile | metadata | checkpoint | journal | lastError

-- none = refused, some [] = acknowledge without publishing. Journal
-- and outer task diagnostic are independent attempts, NOT result files.
@[coder_level 2] def plan (r : Request) : Option (List Write) :=
  let task := match mode with | .task => true | .chat => false
  let failed := cut != .done
  let diagnostic := fun status => status == Status.error || (task && status == .interrupted)
  match r with
  | .result status interactive =>
    if failed then (if diagnostic status then some [] else none)
    else some (if interactive then [.metadata] else [.resultFile,.metadata])
  | .stopped status =>
    if failed && task && diagnostic status then some []
    else if failed then none else some [.checkpoint]
  | .saveMeta => if failed then none else some [.metadata]
  | .checkpoint => if failed then none else some [.checkpoint]
  | .journal => some [.journal]
  | .lastError => if task then some [.lastError] else none

@[coder_level 2] theorem diagnostics (failed : cut ≠ .done) (interactive : Bool) :
    plan mode cut (.result .error interactive) = some [] ∧
    plan .task cut (.result .interrupted interactive) = some [] ∧
    plan .chat cut (.result .interrupted interactive) = none ∧
    plan mode cut (.result .other interactive) = none ∧
    plan .task cut (.stopped .error) = some [] ∧ plan .task cut (.stopped .interrupted) = some [] ∧
    plan mode cut .saveMeta = none ∧ plan mode cut .checkpoint = none ∧
    plan mode cut .journal = some [.journal] ∧ plan .task cut .lastError = some [.lastError] := by
  cases mode <;> simp [plan,failed]

-- An ordinary error does not by itself justify skipping result publication.
@[coder_level 2] theorem healthy (status : Status) :
    plan mode .done (.result status false) = some [.resultFile,.metadata] ∧
    plan mode .done (.result status true) = some [.metadata] ∧
    plan mode .done .saveMeta = some [.metadata] ∧ plan mode .done .checkpoint = some [.checkpoint] := by
  exact ⟨rfl,rfl,rfl,rfl⟩

-- Take any committed prefix of each attempted suffix, including an I/O
-- failure at the diagnostic itself. A refused request emits nothing.
@[coder_level 2] def trace (xs : List (Request × Nat)) : List Write :=
  xs.flatMap fun (r,n) => ((plan mode cut r).getD []).take n

@[coder_level 2] theorem only_diagnostics (failed : cut ≠ .done) (xs : List (Request × Nat)) :
    ∀ e ∈ trace mode cut xs, e = .journal ∨ e = .lastError := by
  intro e h
  obtain ⟨⟨r,n⟩,_,hit⟩ := List.mem_flatMap.mp h
  have mem := List.mem_of_mem_take hit
  change e ∈ (plan mode cut r).getD [] at mem
  cases mode <;> cases r <;> simp [plan,failed] at mem <;>
    repeat first | contradiction | split at mem | simp_all

-- Interpret successful writes however desired, subject only to diagnostic
-- isolation. Neither a failed result attempt nor its fallback changes C/T/M/B.
@[coder_level 3] theorem framed (failed : cut ≠ .done) (xs : List (Request × Nat))
    (apply : Disk → Write → Disk) (log : ∀ s, apply s .journal = s)
    (outer : ∀ s, apply s .lastError = s) (before after : List Cut) :
    let original := publish mode x y cut
    let reported := (trace mode cut xs).foldl apply original
    reported = original ∧
    after.foldl reload (reload (before.foldl reload reported) .done) = clean (winner x y cut) := by
  have unchanged (ws : List Write) (ok : ∀ e ∈ ws, e = .journal ∨ e = .lastError)
      (s : Disk) : ws.foldl apply s = s := by
    induction ws with
    | nil => rfl
    | cons a tail ih =>
      have rest := ih (fun e h => ok e (List.mem_cons_of_mem _ h))
      rcases ok a (by simp) with rfl | rfl <;> simp only [List.foldl_cons,log,outer,rest]
  intro original reported
  have eq : reported = original := unchanged _ (only_diagnostics mode cut failed xs) _
  exact ⟨eq,by rw [eq]; exact (repeated mode x y cut before after).2⟩

-- Reopen is not another submission. Project only a parked local reader;
-- loading a supplied bill cannot grant either kind of foreground ticket.
@[coder_level 3] theorem no_authority (c : Session.Config) (s : Session.State)
    (before : List Cut) :
    let t := reload (before.foldl reload (publish mode x y cut)) .done
    let reader := Recovery.park {s with bill := (t.metadata.map (·.bill)).getD s.bill}
    reader.bill = ((winner x y cut).map (·.bill)).getD s.bill ∧
    reader.tickets = s.tickets ∧ Session.ticket c reader = none ∧
    Session.nativeTicket c reader = none ∧ (∀ id, Session.step c reader (.send id) = none) := by
  intro t reader
  have stopped : reader.goal.status ≠ .active := Goal.no_unattended_restart s.goal
  have off := Session.blocked c reader (.inr (.inr (.inr (.inl stopped))))
  refine ⟨?_,rfl,off,?_,?_⟩
  · have eq : t = clean (winner x y cut) := (repeated mode x y cut before []).1
    unfold reader
    rw [eq]
    rfl
  · simp [Session.nativeTicket,SigilGoal.allowed,stopped]
  · intro id; simp [Session.step,off]

-- Earlier debit and updated economics can coexist. Identical billing
-- totals alone need not reveal whether the second file order is right.
@[coder_level 3] theorem economics (a : Version)
    (sameBill : y.bill = a.bill)
    (attempt : y.economics = SessionEconomics.beginAttempt a.economics) :
    let task := publish .task (some a) y .second
    let chat := publish .chat (some a) y .first
    task.metadata.map (·.bill) = chat.metadata.map (·.bill) ∧
    task.metadata.map (·.economics.attempts) = some (a.economics.attempts+1) ∧
    chat.metadata.map (·.economics.attempts) = some a.economics.attempts ∧
    task.metadata ≠ chat.metadata ∧ reload task .done = reload chat .done := by
  intro task chat
  have later : y ≠ a := by
    intro eq
    have h := congrArg SessionEconomics.Session.attempts attempt
    simp [eq,SessionEconomics.beginAttempt] at h
  refine ⟨congrArg some sameBill,?_,rfl,fun eq => later (Option.some.inj eq),?_⟩
  · exact congrArg (fun b : SessionEconomics.Session => some b.attempts) attempt
  · exact (complete (recoverable .task (some a) y .second)).trans
      (complete (recoverable .chat (some a) y .first)).symm

-- Counterfactual: unguarded error handling writes speculative M despite
-- loss at C. There is not even a staged version to justify that generation.
@[coder_level 2] theorem speculative (a : Version)
    (advanced : y.image.generation = a.image.generation + 1) :
    let old := publish mode (some a) y .stage
    let bad := {old with metadata := some y}
    old = clean (some a) ∧ bad.raw = some a.image.items ∧ bad.staged = none ∧
    bad.metadata.map (·.image.generation) = some (a.image.generation + 1) ∧
    ¬ Recoverable (some a) bad := by
  intro old bad
  refine ⟨rfl,rfl,rfl,congrArg some advanced,?_⟩
  rintro (eq | ⟨_,_,_,impossible,_⟩)
  · have gen : some y.image.generation = some a.image.generation :=
      congrArg (fun s : Disk => s.metadata.map (fun v : Version => v.image.generation)) eq
    simp [advanced] at gen
  · contradiction

-- Counterfactual: accepting M as the end of the task transaction hides
-- a failed backup. T and M both agree, yet there is no record to retry B.
@[coder_level 2] theorem premature (changed : (clean x).good ≠ some y.good) :
    let t := publish .task x y .second
    let bad := {t with staged := none}
    reload t .done = clean (some y) ∧ bad.raw = some y.image.items ∧ bad.metadata = some y ∧
    reload bad .done = bad ∧ bad ≠ clean (some y) ∧ ¬ Recoverable (some y) bad := by
  intro t bad
  have notClean : bad ≠ clean (some y) := fun eq => changed (congrArg Disk.good eq)
  exact ⟨complete (recoverable .task x y .second),rfl,rfl,rfl,notClean,
    fun h => notClean (complete h)⟩

end Coder.System.TaskCommit
