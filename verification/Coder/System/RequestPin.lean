import Coder.Retry

/-! Chat scope: keep one selection across the two requests of an
options fallback. Recovery allowances restart separately. Inputs are
synthetic selection and token resolution observations. Dispatch denotes
passing this credential gate, not a recorded or successful wire send. -/
namespace Coder.System.RequestPin

@[coder_level 0] inductive Source where
  | key (value : Nat)
  | plan (subject : Nat)
  | codex (link : Nat)
  | google
  | anonymous
  deriving DecidableEq

@[coder_level 0] abbrev Pin := Option Source

@[coder_level 1] structure Sample where
  selected : Option Source
  minted : Option Nat := none

@[coder_level 0] inductive Reason where
  | missing | changed | unavailable
  deriving DecidableEq

@[coder_level 1] inductive Effect where
  | dispatch (source : Source) (token : Option Nat)
  | refuse (why : Reason)
  deriving DecidableEq

-- A static key is the value selected, not the name of a key or its
-- storage location. A dynamic token need not equal an earlier bearer.
@[coder_level 1] def resolve (c : Source) (token : Option Nat) : Effect :=
  match c with
  | .anonymous => .dispatch c none
  | .key k => .dispatch c (some k)
  | _ => match token with
    | none => .refuse .unavailable
    | some k => .dispatch c (some k)

@[coder_level 1] def check (first : Pin) (sample : Sample) : Pin × Effect :=
  match sample.selected with
  | none => (first,.refuse .missing)
  | some c =>
    if first = none ∨ first = some c then (some c,resolve c sample.minted)
    else (first,.refuse .changed)

@[coder_level 1] structure State where
  pin : Pin := none
  closed : Bool := false
  deriving DecidableEq

@[coder_level 1] def step (s : State) (sample : Sample) : Option (State × Effect) :=
  if s.closed then none else
    let (pin,e) := check s.pin sample
    some (⟨pin,match e with | .dispatch .. => false | .refuse _ => true⟩,e)

-- Each additional sample stands for another externally authorized
-- invocation of the same retry closure. No instrumentation or log.
@[coder_level 2] def run (s : State) : List Sample → Option State
  | [] => some s
  | x :: xs => (step s x).bind fun p => run p.1 xs

@[coder_level 1] def Token (sample : Sample) (c : Source) (t : Option Nat) : Prop :=
  match c with
  | .key k => t = some k
  | .anonymous => t = none
  | .plan _ | .codex _ | .google => t = sample.minted ∧ t.isSome = true

variable {s u v : State} {x : Sample} {xs ys : List Sample} {c : Source} {t : Option Nat}
  {e : Effect} {why : Reason}

-- Bridge a raw per-attempt status to the threaded request. A consumed
-- refusal has an explicit successor; a closed request has no step.
@[coder_level 1] theorem checked :
    step s x = some (u,e) ↔ s.closed = false ∧ check s.pin x = (u.pin,e) ∧
      u.closed = (match e with | .refuse _ => true | .dispatch .. => false) := by
  cases h : check s.pin x with
  | mk pin effect =>
    cases u; cases g : s.closed <;> simp [step,g,h] <;> grind

@[coder_level 1] theorem resolved : resolve c x.minted = .dispatch c t ↔ Token x c t := by
  cases c <;> cases h : x.minted <;> cases t <;> simp [resolve,Token,h,eq_comm]

@[coder_level 1] theorem dispatch :
    step s x = some (u,.dispatch c t) ↔ s.closed = false ∧ x.selected = some c ∧
      (s.pin = none ∨ s.pin = some c) ∧ Token x c t ∧ u = ⟨some c,false⟩ := by
  unfold step check
  cases h : s.closed <;> cases g : x.selected <;> simp
  rename_i a
  by_cases ok : s.pin = none ∨ s.pin = some a
  · simp only [ite_eq_left ok]
    constructor
    · rintro ⟨eq,hit⟩
      have same : a = c := by cases a <;> cases h : x.minted <;> simp [resolve,h] at hit <;> exact hit.1
      subst a; rw [hit] at eq
      exact ⟨rfl,ok,resolved.mp hit,eq.symm⟩
    · rintro ⟨rfl,_,token,rfl⟩; rw [resolved.mpr token]; exact ⟨rfl,rfl⟩
  · simp [ok]; grind

@[coder_level 1] theorem refusal (h : step s x = some (u,.refuse why)) :
    u.closed = true ∧ (∀ y, step u y = none) ∧
    ∀ v c t, step s x ≠ some (v,.dispatch c t) := by
  have closed : u.closed = true := (checked.mp h).2.2
  exact ⟨closed,fun y => by simp [step,closed],fun _ _ _ other => by cases h.symm.trans other⟩

@[coder_level 1] theorem pinned (h : step s x = some (u,e)) (pin : s.pin = some c) :
    u.pin = some c := by
  have eq := congrArg Prod.fst (checked.mp h).2.1
  change (check s.pin x).1 = u.pin at eq
  rw [← eq,pin]
  cases g : x.selected with
  | none => simp [check,g]
  | some a => by_cases same : c = a <;> simp [check,g,same]

@[coder_level 2] theorem append (s : State) (xs ys : List Sample) :
    run s (xs ++ ys) = (run s xs).bind (fun u => run u ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => cases h : step s x <;> simp [run,h,ih]

@[coder_level 2] theorem retained (path : run s xs = some u) (pin : s.pin = some c) : u.pin = some c := by
  induction xs generalizing s with
  | nil => cases path; exact pin
  | cons x xs ih =>
    cases h : step s x with
    | none => simp [run,h] at path
    | some p => exact ih (by simpa [run,h] using path) (pinned h pin)

-- Any two dispatches separated by arbitrarily many checks inside one
-- invocation have identical selected sources, not necessarily tokens.
@[coder_level 2] theorem same {y : Sample} {w : State} {d : Source} {r : Option Nat}
    (first : step s x = some (u,.dispatch c t)) (middle : run u xs = some v)
    (later : step v y = some (w,.dispatch d r)) :
    c = d ∧ x.selected = y.selected ∧ Token x c t ∧ Token y c r ∧
      (∀ k, c = .key k → t = some k ∧ r = some k) := by
  obtain ⟨_,sx,_,tx,rfl⟩ := dispatch.mp first
  obtain ⟨_,sy,allowed,ty,_⟩ := dispatch.mp later
  rw [retained middle (c := c) rfl] at allowed
  have eq : c = d := Option.some.inj (allowed.resolve_left (by simp))
  subst d
  exact ⟨rfl,sx.trans sy.symm,tx,ty,fun k h => by subst c; exact ⟨tx,ty⟩⟩

@[coder_level 1] theorem missing (openGate : s.closed = false) (absent : x.selected = none) :
    step s x = some (⟨s.pin,true⟩,.refuse .missing) := by
  simp [step,openGate,check,absent]

@[coder_level 1] theorem changed {d : Source} (openGate : s.closed = false)
    (pin : s.pin = some c) (fresh : x.selected = some d) (diff : c ≠ d) :
    step s x = some (⟨some c,true⟩,.refuse .changed) := by
  simp [step,openGate,check,pin,fresh,diff]

@[coder_level 1] theorem unavailable (openGate : s.closed = false)
    (ok : s.pin = none ∨ s.pin = some c) (sel : x.selected = some c) (fail : x.minted = none)
    (needs : c = .google ∨ (∃ a, c = .plan a) ∨ (∃ a, c = .codex a)) :
    step s x = some (⟨some c,true⟩,.refuse .unavailable) := by
  rcases needs with rfl | ⟨a,rfl⟩ | ⟨a,rfl⟩ <;> simp [step,openGate,check,sel,ok,resolve,fail]

@[coder_level 2] theorem terminal (fail : step s x = some (u,.refuse why)) (y : Sample) :
    run s (x :: y :: ys) = none := by
  simp [run,fail,(refusal fail).2.1]

-- This property independently checks the selected source and the token
-- requirement for each sample; it does not call step or run.
@[coder_level 1] def Eligible (c : Source) (x : Sample) :=
  x.selected = some c ∧ ∃ t, Token x c t

@[coder_level 1] theorem open_step (hit : step s x = some (u,e)) (ok : u.closed = false) :
    ∃ c t, e = .dispatch c t ∧ x.selected = some c ∧ (s.pin = none ∨ s.pin = some c) ∧
      Token x c t ∧ u = ⟨some c,false⟩ := by
  cases e with
  | dispatch c t => exact ⟨c,t,rfl,(dispatch.mp hit).2⟩
  | refuse why => rw [(refusal hit).1] at ok; contradiction

@[coder_level 2] theorem batch (c : Source) (xs : List Sample) :
    run ⟨some c,false⟩ xs = some ⟨some c,false⟩ ↔ ∀ x ∈ xs, Eligible c x := by
  induction xs with
  | nil => simp [run]
  | cons x xs ih =>
    rw [List.forall_mem_cons,← ih,run]
    constructor
    · intro path
      cases h : step ⟨some c,false⟩ x with
      | none => simp [h] at path
      | some p =>
        rw [h] at path
        change run p.1 xs = some ⟨some c,false⟩ at path
        have openGate : p.1.closed = false := by
          cases xs with
          | nil => exact congrArg State.closed (Option.some.inj path)
          | cons y ys =>
            cases g : p.1.closed with
            | false => rfl
            | true => simp [run,step,g] at path
        obtain ⟨d,t,_,sel,pin,token,eq⟩ := open_step h openGate
        have sameSource : c = d := Option.some.inj (pin.resolve_left (by simp))
        subst d; rw [eq] at path
        exact ⟨⟨sel,t,token⟩,path⟩
    · rintro ⟨⟨sel,t,token⟩,tail⟩
      have h : step ⟨some c,false⟩ x = some (⟨some c,false⟩,.dispatch c t) :=
        dispatch.mpr ⟨rfl,sel,.inr rfl,token,rfl⟩
      rw [h]; exact tail

-- A nonempty fresh request can finish its credential checks open and
-- pinned to c exactly when every observed source/token permits c.
@[coder_level 2] theorem request (c : Source) (x : Sample) (xs : List Sample) :
    run {} (x :: xs) = some ⟨some c,false⟩ ↔ ∀ y ∈ x :: xs, Eligible c y := by
  rw [List.forall_mem_cons,← batch,run]
  constructor
  · intro path
    cases h : step {} x with
    | none => simp [h] at path
    | some p =>
      rw [h] at path
      change run p.1 xs = some ⟨some c,false⟩ at path
      cases g : p.2 with
      | refuse why =>
        have closed := (refusal (u := p.1) (why := why) (by rw [← g]; exact h)).1
        cases xs <;> simp [run,step,closed] at path
        rw [path] at closed; contradiction
      | dispatch d t =>
        have hit : step {} x = some (p.1,.dispatch d t) := by rw [← g]; exact h
        obtain ⟨_,sel,_,tok,eq⟩ := dispatch.mp hit
        rw [eq] at path
        have sameSource : c = d := Option.some.inj (retained path (c := d) rfl)
        subst d; exact ⟨⟨sel,t,tok⟩,path⟩
  · rintro ⟨⟨sel,t,token⟩,tail⟩
    have h : step {} x = some (⟨some c,false⟩,.dispatch c t) :=
      dispatch.mpr ⟨rfl,sel,.inl rfl,token,rfl⟩
    rw [h]; exact tail

-- Recovery step selection is external. Even the WebSocket fallback
-- chosen by Retry.next is another call of the same request closure.
-- stop returns no next check, unlike a selection refusal.
@[coder_level 2] def retry (layer : Retry.Step) (s : State) (x : Sample) :=
  if layer = .stop then none else step s x

@[coder_level 2] theorem replay (layer : Retry.Step) (pin : s.pin = some c)
    (ok : s.closed = false) :
    retry layer s x = some (u,.dispatch c t) ↔
    layer ≠ .stop ∧ x.selected = some c ∧ Token x c t ∧ u = ⟨some c,false⟩ := by
  unfold retry
  split <;> simp_all [dispatch]

@[coder_level 1] def fallback (omitted streaming hasOptions unsupported summary retryable : Bool) : Bool :=
  !omitted && streaming && hasOptions && unsupported && (!summary || retryable)

-- streaming: input stream field not explicitly false; hasOptions:
-- non-null on input. unsupported: typed outcome of the first request.
-- retryable concerns the summary submission, not Retry.next.
@[coder_level 1] structure Chat where
  omitted : Bool := false
  streaming : Bool := true
  hasOptions : Bool := true
  unsupported : Bool
  summary : Bool := false
  retryable : Bool := false

@[coder_level 1] def Chat.permits (a : Chat) :=
  fallback a.omitted a.streaming a.hasOptions a.unsupported a.summary a.retryable

@[coder_level 1] theorem guard (a : Chat) :
    a.permits = true ↔ a.omitted = false ∧ a.streaming = true ∧ a.hasOptions = true ∧
      a.unsupported = true ∧ (a.summary = false ∨ a.retryable = true) := by
  simp [Chat.permits,fallback,and_assoc]

-- First component is the next sticky omit flag. None in the second
-- means no second request; some refusal still consumes the fallback.
-- Re-evaluate the new sample against the actual installed pin. Do not
-- reuse a bearer or let an empty pin authorize a second request.
@[coder_level 2] def chat (a : Chat) (prior : State) (fresh : Sample) :
    Bool × Option (State × Effect) :=
  if a.permits && !prior.closed && prior.pin.isSome then (true,step prior fresh)
  else (a.omitted,none)

-- Only request-local recovery restarts. The credential gate does not.
@[coder_level 2] theorem reset (a : Chat) :
    chat a s x = (true,some (u,e)) ↔ a.permits = true ∧ s.closed = false ∧
      s.pin.isSome = true ∧ step s x = some (u,e) := by
  unfold chat
  split <;> simp_all <;> grind

@[coder_level 2] theorem sticky (a : Chat) (s : State) (x y : Sample) (v : State) (b : Chat)
    (omitted : (chat a s x).1 = true) :
    chat {b with omitted := (chat a s x).1} v y = (true,none) := by
  rw [omitted]; rfl

-- An arbitrary pair of nonempty request segments. The first must reach
-- its open cut and the second must actually be enabled by chat. No
-- retry permission or response is inferred from credential eligibility.
@[coder_level 2] def Pair (a : Chat) (x : Sample) (xs : List Sample) (y : Sample)
    (ys : List Sample) (c d : Source) : Prop :=
  run {} (x :: xs) = some ⟨some c,false⟩ ∧
  ∃ u t, chat a ⟨some c,false⟩ y = (true,some (u,.dispatch d t)) ∧
    run u ys = some ⟨some d,false⟩

-- The endpoint labels are independent parameters. Derive equality from
-- the actual effect, rather than making the relation assume it.
@[coder_level 2] theorem pair (a : Chat) (x y : Sample) (xs ys : List Sample) (c d : Source) :
    Pair a x xs y ys c d ↔ a.permits = true ∧ c = d ∧
      (∀ z ∈ x :: xs, Eligible c z) ∧ (∀ z ∈ y :: ys, Eligible c z) := by
  unfold Pair
  rw [request,List.forall_mem_cons (a := y)]
  constructor
  · rintro ⟨first,u,t,hit,tail⟩
    obtain ⟨allow,_,_,start⟩ := (reset a).mp hit
    obtain ⟨_,sel,pin,token,rfl⟩ := dispatch.mp start
    have eq : c = d := Option.some.inj (pin.resolve_left (by simp))
    subst d
    exact ⟨allow,rfl,first,⟨sel,t,token⟩,(batch c ys).mp tail⟩
  · rintro ⟨allow,rfl,first,⟨sel,t,token⟩,tail⟩
    exact ⟨first,⟨some c,false⟩,t,(reset a).mpr ⟨allow,rfl,rfl,
      dispatch.mpr ⟨rfl,sel,.inr rfl,token,rfl⟩⟩,(batch c ys).mpr tail⟩

-- Erase the endpoint labels. Every cross-boundary pair must be eligible
-- under one source. Nonempty heads prevent vacuous pairwise agreement.
@[coder_level 2] theorem common (a : Chat) (x y : Sample) (xs ys : List Sample) :
    (∃ c d, Pair a x xs y ys c d) ↔ a.permits = true ∧
      ∃ c, ∀ p ∈ x :: xs, ∀ q ∈ y :: ys, Eligible c p ∧ Eligible c q := by
  constructor
  · rintro ⟨c,d,both⟩
    obtain ⟨guarded,_,left,right⟩ := (pair ..).mp both
    exact ⟨guarded,c,fun p hp q hq => ⟨left p hp,right q hq⟩⟩
  · rintro ⟨guarded,c,all⟩
    exact ⟨c,c,(pair ..).mpr ⟨guarded,rfl,fun p hp => (all p hp y (by simp)).1,
      fun q hq => (all x (by simp) q hq).2⟩⟩

-- Eligibility flattens; the retry allowance and body do not.
@[coder_level 2] theorem joined {a : Chat} {y : Sample} {d : Source}
    (both : Pair a x xs y ys c d) :
    c = d ∧ run {} ((x :: xs) ++ (y :: ys)) = some ⟨some c,false⟩ := by
  obtain ⟨_,eq,_,right⟩ := (pair ..).mp both
  refine ⟨eq,?_⟩
  rw [append,both.1]
  exact (batch c _).mpr right

-- Retain the earlier interface for consumers of the flattening test.
-- This scope proves both sides separately for any accepted pair.
@[coder_level 2] theorem flatten {a : Chat} {y : Sample} {d : Source}
    (both : Pair a x xs y ys c d) :
    (∃ k, run {} ((x :: xs) ++ (y :: ys)) = some ⟨some k,false⟩) ↔ c = d := by
  obtain ⟨eq,path⟩ := joined both
  exact ⟨fun _ => eq,fun _ => ⟨c,path⟩⟩

-- Refusal on a later retry is a real, terminal check, not an empty
-- suffix. The prefix before it was authorized under the original pin.
@[coder_level 2] theorem cut (c : Source) (x y : Sample) (xs : List Sample)
    (prefixOK : ∀ z ∈ x :: xs, Eligible c z) (bad : ¬ Eligible c y) :
    (∃ why, step ⟨some c,false⟩ y = some (⟨some c,true⟩,.refuse why)) ∧
    run {} ((x :: xs) ++ [y]) = some ⟨some c,true⟩ ∧
    ∀ z zs, run {} ((x :: xs) ++ y :: z :: zs) = none := by
  have fail : ∃ why, step ⟨some c,false⟩ y = some (⟨some c,true⟩,.refuse why) := by
    cases h : y.selected with
    | none => exact ⟨_,missing rfl h⟩
    | some d =>
      by_cases eq : c = d
      · subst d
        cases c with
        | key k => exact (bad ⟨h,some k,rfl⟩).elim
        | anonymous => exact (bad ⟨h,none,rfl⟩).elim
        | plan n | codex n | google =>
          cases g : y.minted with
          | some k => exact (bad ⟨h,some k,g.symm,rfl⟩).elim
          | none => exact ⟨_,unavailable rfl (.inr rfl) h g (by simp)⟩
      · exact ⟨_,changed rfl rfl h eq⟩
  have good := (request c x xs).mpr prefixOK
  obtain ⟨why,h⟩ := fail
  refine ⟨⟨why,h⟩,?_,?_⟩
  · rw [append,good]; simp [run,h]
  · intro z zs
    rw [append,good]; exact terminal h z

-- Once the first segment has installed a pin, incompatibility at the
-- fallback boundary consumes the attempt and the sticky flag, never a
-- dispatch, even if a later sample would restore the original source.
@[coder_level 2] theorem denied {a : Chat} {y : Sample}
    (first : run {} (x :: xs) = some ⟨some c,false⟩) (allow : a.permits = true)
    (bad : ¬ Eligible c y) :
    (∃ why, chat a ⟨some c,false⟩ y = (true,some (⟨some c,true⟩,.refuse why))) ∧
    (∀ v d t, chat a ⟨some c,false⟩ y ≠ (true,some (v,.dispatch d t))) ∧
    (∀ ys d, ¬ Pair a x xs y ys c d) ∧ (∀ z, step ⟨some c,true⟩ z = none) := by
  obtain ⟨⟨why,h⟩,_⟩ := cut c x y xs ((request ..).mp first) bad
  refine ⟨⟨why,(reset a).mpr ⟨allow,rfl,rfl,h⟩⟩,?_,?_,fun _ => rfl⟩
  · intro v d t hit
    exact (refusal h).2.2 v d t ((reset a).mp hit).2.2.2
  · intro ys d both
    exact bad (((pair ..).mp both).2.2.2 y (by simp))

-- Optional request-layer allowance. The head of each segment is not
-- charged; each additional sample in this specialization is one
-- externally approved Retry.Step.request. Other recovery layers and
-- elapsed time are not debited here or inferred to be available.
@[coder_level 2] def rechecks (s : State) (left : Nat) : List Sample → Option (State × Nat)
  | [] => some (s,left)
  | z :: zs => match left with
    | 0 => none
    | n + 1 => (retry .request s z).bind fun p => rechecks p.1 n zs

@[coder_level 2] theorem allowance (s u : State) (left spare : Nat) (xs : List Sample) :
    rechecks s left xs = some (u,spare) ↔ run s xs = some u ∧ xs.length + spare = left := by
  induction xs generalizing s left with
  | nil => simp [rechecks,run,eq_comm]
  | cons z zs ih =>
    cases left with
    | zero => simp [rechecks]
    | succ n =>
      cases h : step s z with
      | none => simp [rechecks,retry,h,run]
      | some p => simp [rechecks,retry,h,run,ih,Nat.add_right_comm]

-- Preserve the exact gate state and sticky bit through chat. Assign a
-- fresh retry allowance only when the new request actually starts. A
-- closed gate still prevents spending the new allowance on any retry.
@[coder_level 2] def restart (cap : Nat) (a : Chat) (prior : State × Nat) (y : Sample) :
    Bool × Option ((State × Nat) × Effect) :=
  let result := chat a prior.1 y
  (result.1,result.2.map fun p => ((p.1,cap),p.2))

@[coder_level 2] theorem restarted (cap left next : Nat) (a : Chat) :
    restart cap a (s,left) x = (true,some ((u,next),e)) ↔
      next = cap ∧ chat a s x = (true,some (u,e)) := by
  unfold restart
  cases h : chat a s x with
  | mk flag result =>
    cases result <;> simp <;> grind

-- The remaining balances are outputs of the two independent segments.
-- In particular the second initial allowance is recovered from restart,
-- not set by an equality hypothesis in this relation.
@[coder_level 2] def Counted (cap : Nat) (a : Chat) (x : Sample) (xs : List Sample)
    (y : Sample) (ys : List Sample) (c d : Source) (left spare : Nat) : Prop :=
  ∃ u t v r next, step {} x = some (u,.dispatch c t) ∧
    rechecks u cap xs = some (⟨some c,false⟩,left) ∧
    restart cap a (⟨some c,false⟩,left) y = (true,some ((v,next),.dispatch d r)) ∧
    rechecks v next ys = some (⟨some d,false⟩,spare)

@[coder_level 2] theorem counted (cap : Nat) (a : Chat) (x y : Sample)
    (xs ys : List Sample) (c d : Source) (left spare : Nat) :
    Counted cap a x xs y ys c d left spare ↔ Pair a x xs y ys c d ∧
      xs.length + left = cap ∧ ys.length + spare = cap := by
  constructor
  · rintro ⟨u,t,v,r,next,start,first,change,last⟩
    obtain ⟨pre,funds⟩ := (allowance ..).mp first
    obtain ⟨rfl,hit⟩ := (restarted ..).mp change
    obtain ⟨post,more⟩ := (allowance ..).mp last
    exact ⟨⟨by rw [run,start]; exact pre,v,r,hit,post⟩,funds,more⟩
  · rintro ⟨both,funds,more⟩
    obtain ⟨_,_,ok,_⟩ := (pair ..).mp both
    obtain ⟨⟨sel,t,token⟩,tail⟩ := List.forall_mem_cons.mp ok
    obtain ⟨_,v,r,hit,post⟩ := both
    exact ⟨⟨some c,false⟩,t,v,r,cap,dispatch.mpr ⟨rfl,sel,.inl rfl,token,rfl⟩,
      (allowance ..).mpr ⟨(batch ..).mpr tail,funds⟩,(restarted ..).mpr ⟨rfl,hit⟩,
      (allowance ..).mpr ⟨post,more⟩⟩

namespace Controls

-- Negative control only. Mutate the incoming gate state, leaving the
-- guard, new observation, sticky flag and credential rules untouched.
@[coder_level 2] def unguarded (a : Chat) (prior : State) (fresh : Sample) :
    Bool × Option (State × Effect) :=
  if a.permits && !prior.closed && prior.pin.isSome then (true,step {} fresh)
  else (a.omitted,none)

-- A real first segment, a consumed fallback refusal and a successful
-- second segment under the mutant. Carrying an old balance of zero
-- cannot explain the refusal: even a fresh allowance cannot reopen it.
@[coder_level 4] theorem switch :
    let x : Sample := ⟨some (.key 7),none⟩
    let y : Sample := ⟨some (.key 8),none⟩
    let lost : Sample := ⟨none,none⟩
    let s : State := ⟨some (.key 7),false⟩
    let other : State := ⟨some (.key 8),false⟩
    let dead : State := ⟨some (.key 7),true⟩
    let a : Chat := {unsupported := true}
    run {} [x,x] = some s ∧
    chat a s y = (true,some (dead,.refuse .changed)) ∧
    chat a s lost = (true,some (dead,.refuse .missing)) ∧
    restart 1 a (s,0) y = (true,some ((dead,1),.refuse .changed)) ∧
    rechecks dead 1 [x] = none ∧
    (∀ u c t, chat a s y ≠ (true,some (u,.dispatch c t))) ∧
    (∀ u c t, chat a s lost ≠ (true,some (u,.dispatch c t))) ∧
    unguarded a s y = (true,some (other,.dispatch (.key 8) (some 8))) ∧
    rechecks other 1 [y] = some (other,0) ∧
    (∀ d, ¬ Pair a x [x] y [y] (.key 7) d) ∧
    retry (Retry.next .server true false false false false) s y = some (dead,.refuse .changed) ∧
    retry (Retry.next .stream false false false false true) s y = some (dead,.refuse .changed) ∧
    ¬ ∃ k, run {} [x,x,y,y] = some ⟨some k,false⟩ := by
  intro x y lost s other dead a
  have first : run {} (x :: [x]) = some ⟨some (.key 7),false⟩ := rfl
  have bad : ¬Eligible (.key 7) y := fun h => by cases h.1
  have absent : ¬Eligible (.key 7) lost := fun h => by cases h.1
  obtain ⟨_,blocked,impossible,_⟩ := denied (a := a) first rfl bad
  have no := (denied (a := a) first rfl absent).2.1
  exact ⟨rfl,rfl,rfl,rfl,rfl,blocked,no,rfl,rfl,impossible [y],rfl,rfl,
    by rintro ⟨k,h⟩; cases h⟩

-- Spending the full request allowance twice is consistent with a
-- single selection. The first check of either request is not a retry.
@[coder_level 4] theorem renewed :
    let x : Sample := ⟨some (.key 7),none⟩
    let a : Chat := {unsupported := true}
    let s : State := ⟨some (.key 7),false⟩
    Counted 1 a x [x] x [x] (.key 7) (.key 7) 0 0 ∧
    rechecks s 0 [x] = none ∧
    restart 1 a (s,0) x = (true,some ((s,1),.dispatch (.key 7) (some 7))) ∧
    rechecks s 1 [x] = some (s,0) ∧
    ¬ ∃ l r, Counted 1 a x [x] x [x,x] (.key 7) (.key 7) l r := by
  intro x a s
  refine ⟨⟨s,some 7,s,some 7,1,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,?_⟩
  rintro ⟨l,r,h⟩
  have impossible : 2 + r = 1 := ((counted ..).mp h).2.2
  omega

@[coder_level 2] theorem rotation :
    let s : State := ⟨some (.plan 3),false⟩
    let a : Sample := ⟨some (.plan 3),some 20⟩
    let b : Sample := ⟨some (.plan 3),some 21⟩
    step {} a = some (s,.dispatch (.plan 3) (some 20)) ∧
    step s b = some (s,.dispatch (.plan 3) (some 21)) ∧
    run {} [a,b] = some s ∧
    step s ⟨some (.plan 4),some 20⟩ = some (⟨s.pin,true⟩,.refuse .changed) ∧
    step s ⟨some (.codex 3),some 20⟩ = some (⟨s.pin,true⟩,.refuse .changed) ∧
    step s ⟨some (.plan 3),none⟩ = some (⟨s.pin,true⟩,.refuse .unavailable) ∧
    run {} [a,⟨none,none⟩,b] = none ∧
    chat {unsupported := true} s b = (true,some (s,.dispatch (.plan 3) (some 21))) ∧
    Pair {unsupported := true} a [a] b [b] (.plan 3) (.plan 3) ∧
    chat {unsupported := true} s ⟨some (.plan 4),some 20⟩ =
      (true,some (⟨s.pin,true⟩,.refuse .changed)) ∧
    chat {unsupported := true} s ⟨some (.plan 3),none⟩ =
      (true,some (⟨s.pin,true⟩,.refuse .unavailable)) := by
  intro s a b
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,⟨rfl,s,some 21,rfl,rfl⟩,rfl,rfl⟩

@[coder_level 2] theorem exceptions :
    let a : Chat := {unsupported := true}
    let s : State := ⟨some (.anonymous),false⟩
    let x : Sample := ⟨none,none⟩
    step {} ⟨some .anonymous,none⟩ = some (s,.dispatch .anonymous none) ∧
    step {} x = some (⟨none,true⟩,.refuse .missing) ∧
    chat a s x = (true,some (⟨s.pin,true⟩,.refuse .missing)) ∧
    chat {a with summary := true} s x = (false,none) ∧
    chat {a with summary := true,retryable := true} s x = chat a s x ∧
    chat {a with streaming := false} s x = (false,none) ∧
    chat {a with hasOptions := false} s x = (false,none) ∧
    chat {a with unsupported := false} s x = (false,none) ∧
    chat {a with omitted := true} s x = (true,none) ∧
    chat a ⟨some .anonymous,true⟩ x = (false,none) ∧ chat a {} x = (false,none) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Controls
end Coder.System.RequestPin
