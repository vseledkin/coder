import Coder.System.Levels

/-! One receipt directory. Raw libtest thread spelling, opaque serialization
and I/O outcomes are supplied by the environment. Creation is exclusive;
`write_all` is not atomic. Results are observations for an outer recorder. -/
namespace Coder.System.ReceiptWriter

@[coder_level 0] abbrev Plan := List String
@[coder_level 0] abbrev Bytes := List UInt8

/-- LF and CRLF end a line. A bare CR remains part of the raw name;
a final line terminator contributes no extra empty line. -/
@[coder_level 0] def scan (acc : List Char) : List Char → Plan
  | [] => if acc.isEmpty then [] else [String.ofList acc.reverse]
  | '\r' :: '\n' :: rest | '\n' :: rest => String.ofList acc.reverse :: scan [] rest
  | c :: rest => scan (c :: acc) rest

@[coder_level 0] def lines (raw : String) : Plan := scan [] raw.toList

@[coder_level 0] def line (owner id : String) := "core " ++ owner ++ " " ++ id
@[coder_level 0] def file (id : String) := id ++ ".json"
@[coder_level 0] def stem (name : String) := String.ofList (name.toList.take (name.toList.length - 5))

@[coder_level 0] theorem stem_file (id : String) : stem (file id) = id := by
  apply String.toList_inj.mp
  simp only [stem,file,String.toList_ofList,String.toList_append,List.length_append,
    show ".json".toList.length = 5 from rfl,Nat.add_sub_cancel]
  rw [List.take_append_of_le_length (Nat.le_refl _),List.take_length]

@[coder_level 0] def Letter (c : Char) : Prop :=
  ('A'.val ≤ c.val ∧ c.val ≤ 'Z'.val) ∨ ('a'.val ≤ c.val ∧ c.val ≤ 'z'.val)

@[coder_level 0] theorem ascii (c : Char) : c.isAlpha = true ↔ Letter c := by
  simp [Letter,Char.isAlpha,Char.isUpper,Char.isLower]

/-- Literal raw name and exact whole line, not whitespace splitting, a
substring, a normalized symbol or a per-owner filename namespace. -/
@[coder_level 1] def registered (plan : Plan) (owner name : String) : Bool :=
  let id := stem name
  owner != "" && id != "" && name == file id && id.toList.all Char.isAlpha &&
    plan.contains (line owner id)

@[coder_level 1] def Owns (plan : Plan) (owner name : String) : Prop :=
  owner ≠ "" ∧ ∃ id, name = file id ∧ id ≠ "" ∧
    (∀ c ∈ id.toList, Letter c) ∧ line owner id ∈ plan

@[coder_level 1] theorem exact_line (plan : Plan) (owner name : String) :
    registered plan owner name = true ↔ Owns plan owner name := by
  simp only [registered,Bool.and_eq_true,bne_iff_ne,beq_iff_eq,List.all_eq_true,ascii,
    List.contains_iff_mem,Owns]
  constructor
  · rintro ⟨⟨⟨⟨who,id⟩,suffix⟩,letters⟩,matchLine⟩
    exact ⟨who,_,suffix,id,letters,matchLine⟩
  · rintro ⟨who,id,rfl,nonempty,letters,matchLine⟩
    rw [stem_file]; exact ⟨⟨⟨⟨who,nonempty⟩,rfl⟩,letters⟩,matchLine⟩

/-- Optional external uniqueness for a well-formed plan. The Rust writer
checks membership only, so it cannot enforce this premise on arbitrary text. -/
@[coder_level 1] def Unique (plan : Plan) : Prop :=
  ∀ a b id, line a id ∈ plan → line b id ∈ plan → a = b

@[coder_level 1] theorem owner_unique {plan : Plan} {a b name : String} (uniq : Unique plan)
    (x : Owns plan a name) (y : Owns plan b name) : a = b := by
  obtain ⟨_,i,rfl,_,_,first⟩ := x
  obtain ⟨_,j,eq,_,_,second⟩ := y
  have same : i = j := (String.append_left_inj ".json").mp eq
  subst j; exact uniq a b i first second

@[coder_level 0] inductive IOCase where
  | ok | createError | writeError (kept : Nat)
  deriving DecidableEq

/-- `owner` is `current.name().unwrap_or_default()`; `none` is a
serialization error, not an empty file. Disabled bypasses every check. -/
@[coder_level 0] structure Request where
  owner : String
  name : String
  encoded : Option Bytes
  io : IOCase := .ok
  enabled : Bool := true
  deriving DecidableEq

@[coder_level 0] inductive Verdict where
  | disabled | invalid | serialization | existsAlready | createError
  | created | written | writeError | noHandle
  deriving DecidableEq

/-- A claim fixes the creator and the supplied write outcome. `kept` is a
prefix length on failure; completion is tracked separately from bytes. -/
@[coder_level 0] structure Claim where
  owner : String
  bytes : Bytes
  kept : Option Nat
  deriving DecidableEq

@[coder_level 0] def Claim.payload (w : Claim) : Bytes :=
  match w.kept with | none => w.bytes | some n => w.bytes.take n

@[coder_level 0] def Claim.result (w : Claim) : Verdict :=
  if w.kept.isSome then .writeError else .written

@[coder_level 0] structure Slot where
  claim : Claim
  closed : Bool
  deriving DecidableEq

@[coder_level 0] abbrev Dir := String → Option Slot
@[coder_level 0] def empty : Dir := fun _ => none
@[coder_level 0] def put (d : Dir) (name : String) (x : Slot) : Dir :=
  fun key => if key = name then some x else d key

@[coder_level 0] structure Result where
  verdict : Verdict
  dir : Dir

/-- Respect check order even at an occupied path. `createError` here is
an unrelated failure of a vacant create, not a partial write. -/
@[coder_level 1] def select (plan : Plan) (d : Dir) (r : Request) : Except Verdict Claim :=
  if !r.enabled then .error .disabled
  else if !registered plan r.owner r.name then .error .invalid
  else match r.encoded with
    | none => .error .serialization
    | some bytes =>
      if (d r.name).isSome then .error .existsAlready
      else match r.io with
        | .createError => .error .createError
        | .ok => .ok ⟨r.owner,bytes,none⟩
        | .writeError n => .ok ⟨r.owner,bytes,some n⟩

/-- `write` is the ordinary ordered projection. `begin` + `finish` expose
the gap between exclusive creation and return for concurrent contenders.
`finish` is internal progress of that slot's creator, not an external write. -/
@[coder_level 0] inductive Event where
  | write (r : Request)
  | begin (r : Request)
  | finish (name : String)

@[coder_level 1] def install (d : Dir) (name : String) (close : Bool) (w : Claim) : Result :=
  ⟨if close then w.result else .created,put d name ⟨w,close⟩⟩

@[coder_level 1] def submit (plan : Plan) (d : Dir) (r : Request) (close : Bool) : Result :=
  match select plan d r with
  | .error v => ⟨v,d⟩
  | .ok w => install d r.name close w

@[coder_level 1] def write (plan : Plan) (d : Dir) (r : Request) := submit plan d r true

/-- One fixed directory per run. Only presence matters for `var_os`.
Return errors as data, before the outer Rust panic conversion. -/
@[coder_level 1] def observe (plan : Plan) (d : Dir) (destination thread : Option String)
    (name : String) (encoded : Option Bytes) (io : IOCase := .ok) : Result :=
  write plan d ⟨thread.getD "",name,encoded,io,destination.isSome⟩

@[coder_level 1] def finish (d : Dir) (name : String) : Result :=
  match d name with
  | some ⟨w,false⟩ => install d name true w
  | _ => ⟨.noHandle,d⟩

@[coder_level 1] def step (plan : Plan) (d : Dir) : Event → Result
  | .write r => write plan d r
  | .begin r => submit plan d r false
  | .finish name => finish d name

@[coder_level 1] def run (plan : Plan) (d : Dir) (events : List Event) : Dir :=
  events.foldl (fun s e => (step plan s e).dir) d

variable {plan : Plan} {d : Dir} {r : Request} {w : Claim} {name : String} {slot : Slot}

@[coder_level 1] def Proposes (plan : Plan) (r : Request) (w : Claim) : Prop :=
  r.enabled = true ∧ Owns plan r.owner r.name ∧ w.owner = r.owner ∧
  r.encoded = some w.bytes ∧ r.io = (match w.kept with | none => .ok | some n => .writeError n)

@[coder_level 1] theorem select_iff : select plan d r = .ok w ↔
    Proposes plan r w ∧ d r.name = none := by
  obtain ⟨owner,name,encoded,io,on⟩ := r
  obtain ⟨who,bytes,kept⟩ := w
  simp only [Proposes,← exact_line,select]
  cases on <;> cases h : registered plan owner name <;> simp
  cases encoded <;> simp
  cases occ : d name <;> simp
  cases kept <;> cases io <;> simp <;> grind

@[coder_level 1] theorem disabled (off : r.enabled = false) :
    write plan d r = ⟨.disabled,d⟩ := by simp [write,submit,select,off]

@[coder_level 1] theorem invalid (on : r.enabled = true) (bad : ¬ Owns plan r.owner r.name) :
    write plan d r = ⟨.invalid,d⟩ := by
  have unregistered : registered plan r.owner r.name = false :=
    Bool.eq_false_iff.mpr (fun h => bad ((exact_line ..).mp h))
  simp [write,submit,select,on,unregistered]

@[coder_level 1] theorem serialization (on : r.enabled = true) (owner : Owns plan r.owner r.name)
    (bad : r.encoded = none) : write plan d r = ⟨.serialization,d⟩ := by
  simp [write,submit,select,on,(exact_line ..).mpr owner,bad]

@[coder_level 1] theorem create_error (on : r.enabled = true) (owner : Owns plan r.owner r.name)
    (encoded : r.encoded.isSome) (free : d r.name = none) (bad : r.io = .createError) :
    write plan d r = ⟨.createError,d⟩ := by
  obtain ⟨_,eq⟩ := Option.isSome_iff_exists.mp encoded
  simp [write,submit,select,on,(exact_line ..).mpr owner,eq,free,bad]

@[coder_level 1] theorem duplicate (on : r.enabled = true) (owner : Owns plan r.owner r.name)
    (encoded : r.encoded.isSome) (busy : d r.name = some slot) (close : Bool) :
    submit plan d r close = ⟨.existsAlready,d⟩ := by
  obtain ⟨_,eq⟩ := Option.isSome_iff_exists.mp encoded
  simp [submit,select,on,(exact_line ..).mpr owner,eq,busy]

@[coder_level 1] theorem accepted (offer : Proposes plan r w) (free : d r.name = none) :
    write plan d r = ⟨w.result,put d r.name ⟨w,true⟩⟩ := by
  unfold write submit; rw [select_iff.mpr ⟨offer,free⟩]; rfl

/-- An occupied key always has the same writer. A completed or abandoned
slot is immutable; the only permitted evolution is finishing an open slot. -/
@[coder_invariant, coder_level 2] def Extends (d t : Dir) : Prop :=
  ∀ key old, d key = some old → ∃ new, t key = some new ∧ new.claim = old.claim ∧
    (old.closed = true → new.closed = true)

@[coder_level 1] theorem stays (d : Dir) : Extends d d := fun _ old eq => ⟨old,eq,rfl,id⟩

@[coder_level 1] theorem grows {t v : Dir} (one : Extends d t) (two : Extends t v) : Extends d v := by
  intro key old eq
  obtain ⟨mid,h,same,lock⟩ := one _ _ eq
  obtain ⟨last,hit,fixed,sealed⟩ := two _ _ h
  exact ⟨last,hit,fixed.trans same,fun done => sealed (lock done)⟩

@[coder_level 1] theorem submit_keeps (plan : Plan) (d : Dir) (r : Request) (close : Bool) :
    Extends d (submit plan d r close).dir := by
  unfold submit; cases h : select plan d r with
  | error => exact stays d
  | ok w =>
    have free := (select_iff.mp h).2
    intro key old eq
    have diff : key ≠ r.name := by intro same; subst key; rw [free] at eq; contradiction
    exact ⟨old,by simp [install,put,diff,eq],rfl,id⟩

@[coder_level 1] theorem finish_keeps (d : Dir) (name : String) : Extends d (finish d name).dir := by
  unfold finish; split
  · rename_i w openSlot
    intro key old eq
    by_cases same : key = name
    · subst key; rw [openSlot] at eq; cases eq
      exact ⟨⟨w,true⟩,by simp [install,put],rfl,fun _ => rfl⟩
    · exact ⟨old,by simp [install,put,same,eq],rfl,id⟩
  · exact stays d

@[coder_level 2] theorem history (plan : Plan) (d : Dir) (xs : List Event) : Extends d (run plan d xs) := by
  induction xs generalizing d with
  | nil => exact stays d
  | cons e es ih =>
    refine grows ?_ (ih (step plan d e).dir)
    cases e with
    | write r => exact submit_keeps plan d r true
    | begin r => exact submit_keeps plan d r false
    | finish name => exact finish_keeps d name

@[coder_level 2] theorem immutable (plan : Plan) (xs : List Event)
    (sealed : d name = some ⟨w,true⟩) : run plan d xs name = some ⟨w,true⟩ := by
  obtain ⟨⟨claim,closed⟩,hit,eq,lock⟩ := history plan d xs _ _ sealed
  have same : claim = w := eq
  have final : closed = true := lock rfl
  subst_vars; exact hit

@[coder_level 2] theorem first_write (offer : Proposes plan r w) (free : d r.name = none)
    (xs : List Event) : run plan d (.write r :: xs) r.name = some ⟨w,true⟩ := by
  apply immutable plan xs (d := (write plan d r).dir)
  simp [accepted offer free,put]

@[coder_level 0] def request : Event → Option Request
  | .begin r | .write r => some r
  | .finish _ => none

@[coder_level 0] def key : Event → String
  | .begin r | .write r => r.name
  | .finish name => name

@[coder_level 1] theorem frame (plan : Plan) (d : Dir) (e : Event) (other : String)
    (diff : other ≠ key e) : (step plan d e).dir other = d other := by
  cases e with
  | write r | begin r =>
    change other ≠ r.name at diff
    cases h : select plan d r <;> simp [step,write,submit,h,install,put,diff]
  | finish name =>
    change other ≠ name at diff
    change (finish d name).dir other = d other
    unfold finish; split <;> first | rfl | simp [install,put,diff]

@[coder_level 1] theorem new_slot {e : Event} (vacant : d name = none)
    (hit : (step plan d e).dir name = some slot) :
    ∃ r, request e = some r ∧ r.name = name ∧ Proposes plan r slot.claim := by
  have same : name = key e := by
    apply Decidable.byContradiction
    intro diff; rw [frame plan d e name diff,vacant] at hit; contradiction
  subst name
  cases e with
  | write r | begin r =>
    change d r.name = none at vacant
    cases h : select plan d r with
    | error => simp [step,key,write,submit,h,vacant] at hit
    | ok w =>
      simp [step,key,write,submit,h,install,put] at hit
      subst slot; exact ⟨r,rfl,rfl,(select_iff.mp h).1⟩
  | finish name =>
    change d name = none at vacant
    simp [key,step,finish,vacant] at hit

/-- Locate the actual creation from an arbitrary vacant start. This binds
owner, bytes, and outcome to one proposal, not just a free-standing plan row. -/
@[coder_level 2] theorem origin {xs : List Event} (vacant : d name = none)
    (hit : run plan d xs name = some slot) :
    ∃ pre e post r, xs = pre ++ e :: post ∧ request e = some r ∧ r.name = name ∧
      Proposes plan r slot.claim ∧ run plan d pre name = none ∧
      (run plan d (pre ++ [e]) name).map Slot.claim = some slot.claim := by
  induction xs generalizing d with
  | nil => change d name = some slot at hit; rw [vacant] at hit; contradiction
  | cons e xs ih =>
    let t := (step plan d e).dir
    change run plan t xs name = some slot at hit
    cases first : t name with
    | none =>
      obtain ⟨pre,a,post,r,eq,asked,same,proposal,free,created⟩ := ih first hit
      exact ⟨e :: pre,a,post,r,by rw [eq]; rfl,asked,same,proposal,free,created⟩
    | some old =>
      obtain ⟨r,asked,same,offer⟩ := new_slot (plan := plan) (e := e) vacant first
      obtain ⟨new,eq,fixed,_⟩ := history plan t xs name old first
      rw [hit] at eq; cases eq
      refine ⟨[],e,xs,r,rfl,asked,same,by rw [fixed]; exact offer,vacant,?_⟩
      change (t name).map Slot.claim = some slot.claim
      rw [first,fixed]; rfl

@[coder_invariant, coder_level 1] def Valid (plan : Plan) (d : Dir) : Prop :=
  ∀ name slot, d name = some slot → Owns plan slot.claim.owner name ∧
    slot.claim.payload <+: slot.claim.bytes

@[coder_level 0] theorem prefix_bytes (w : Claim) : w.payload <+: w.bytes := by
  unfold Claim.payload; split
  · exact ⟨[],List.append_nil _⟩
  · exact List.take_prefix _ _

@[coder_level 2] theorem safe (plan : Plan) (xs : List Event) : Valid plan (run plan empty xs) := by
  intro name slot hit
  obtain ⟨_,_,_,r,_,_,rfl,proposal,_⟩ := origin (d := empty) rfl hit
  exact ⟨by rw [proposal.2.2.1]; exact proposal.2.1,prefix_bytes _⟩

@[coder_level 1] theorem opened (offer : Proposes plan r w) (free : d r.name = none) :
    step plan d (.begin r) = ⟨.created,put d r.name ⟨w,false⟩⟩ := by
  simp [step,submit,select_iff.mpr ⟨offer,free⟩,install]

@[coder_level 2] theorem sequential (offer : Proposes plan r w) (free : d r.name = none) :
    finish (step plan d (.begin r)).dir r.name = write plan d r := by
  rw [opened offer free,accepted offer free]
  have replace : put (put d r.name ⟨w,false⟩) r.name ⟨w,true⟩ = put d r.name ⟨w,true⟩ := by
    funext key; by_cases eq : key = r.name <;> simp [put,eq]
  have hit : put d r.name ⟨w,false⟩ r.name = some ⟨w,false⟩ := by simp [put]
  simp only [finish,hit,install,replace,↓reduceIte]

/-- Interposed events can include a finish of the original handle. Even
while it is open another authorized, encoded writer cannot replace it. -/
@[coder_level 2] theorem contender {other : Request} (offer : Proposes plan r w)
    (free : d r.name = none) (same : other.name = r.name) (on : other.enabled = true)
    (ok : Owns plan other.owner other.name) (enc : other.encoded.isSome) (xs : List Event) :
    let current := run plan d (.begin r :: xs)
    (∃ closed, current r.name = some ⟨w,closed⟩) ∧
    (∀ close, submit plan current other close = ⟨.existsAlready,current⟩) ∧
    ∀ later, run plan current (.finish r.name :: later) r.name = some ⟨w,true⟩ := by
  intro current
  have initial : (step plan d (.begin r)).dir r.name = some ⟨w,false⟩ := by
    simp [opened offer free,put]
  obtain ⟨⟨claim,closed⟩,now,eq,_⟩ := history plan _ xs _ _ initial
  have fixed : claim = w := eq
  subst claim
  change current r.name = some ⟨w,closed⟩ at now
  refine ⟨⟨_,now⟩,duplicate on ok enc (by rw [same]; exact now : current other.name = some ⟨w,closed⟩),?_⟩
  intro later
  apply immutable plan later (d := (finish current r.name).dir)
  cases closed <;> simp [finish,now,install,put]

@[coder_level 2] theorem abandoned (offer : Proposes plan r w) (free : d r.name = none)
    {n : Nat} (fault : w.kept = some n) (xs : List Event) :
    (write plan d r).verdict = .writeError ∧
    run plan d (.write r :: xs) r.name = some ⟨w,true⟩ ∧ w.payload = w.bytes.take n := by
  exact ⟨by simp [accepted offer free,Claim.result,fault],first_write offer free xs,
    by simp [Claim.payload,fault]⟩

@[coder_level 1] theorem written_iff : (write plan d r).verdict = .written ↔
    r.enabled = true ∧ Owns plan r.owner r.name ∧ r.encoded.isSome ∧
    d r.name = none ∧ r.io = .ok := by
  constructor
  · intro hit
    cases h : select plan d r with
    | error v =>
      have eq : v = .written := by simpa [write,submit,h] using hit
      subst v
      unfold select at h
      split at h; cases h
      split at h; cases h
      split at h; cases h
      split at h; cases h
      split at h <;> cases h
    | ok w =>
      obtain ⟨⟨on,ok,_,eq,io⟩,free⟩ := select_iff.mp h
      cases cut : w.kept with
      | none => exact ⟨on,ok,by simp [eq],free,by rw [cut] at io; exact io⟩
      | some => simp [write,submit,h,install,Claim.result,cut] at hit
  · rintro ⟨on,ok,bytes,free,io⟩
    obtain ⟨b,enc⟩ := Option.isSome_iff_exists.mp bytes
    have offer : Proposes plan r ⟨r.owner,b,none⟩ := ⟨on,ok,rfl,enc,io⟩
    rw [accepted offer free]; rfl

/-- No one can create a second claim for this key after the first creation,
regardless of whether a delayed `finish` ever occurs. -/
@[coder_level 2] theorem no_second {xs : List Event} (busy : d r.name = some slot) :
    ∀ w, select plan (run plan d xs) r ≠ .ok w := by
  intro w attempt
  obtain ⟨_,hit,_⟩ := history plan d xs _ _ busy
  rw [(select_iff.mp attempt).2] at hit; contradiction

@[coder_level 2] theorem successful (ok : (write plan d r).verdict = .written) (xs : List Event) :
    ∃ bytes, r.encoded = some bytes ∧ Owns plan r.owner r.name ∧
      run plan d (.write r :: xs) r.name = some ⟨⟨r.owner,bytes,none⟩,true⟩ := by
  obtain ⟨on,owner,someBytes,free,io⟩ := written_iff.mp ok
  obtain ⟨bytes,enc⟩ := Option.isSome_iff_exists.mp someBytes
  have offer : Proposes plan r ⟨r.owner,bytes,none⟩ := ⟨on,owner,rfl,enc,io⟩
  exact ⟨bytes,enc,owner,first_write offer free xs⟩

/-- An external observer can distinguish occupied from not-yet-sealed.
Payload is projected only after return; no assertion about reads mid-write. -/
@[coder_level 1] def contents (d : Dir) (name : String) : Option Bytes := do
  let s ← d name
  if s.closed then some s.claim.payload else none

@[coder_level 2] def sample (plan : Plan) (d : Dir) (xs : List Event) :
    List (Verdict × Bool × Option Bytes) :=
  match xs with
  | [] => []
  | e :: rest =>
    let out := step plan d e
    (out.verdict,(out.dir (key e)).isSome,contents out.dir (key e)) :: sample plan out.dir rest

namespace Demo
@[coder_level 0] def owner := "design::receipt_owner_and_single_write_are_enforced"
@[coder_level 0] def fixture := lines "core design::receipt_owner_and_single_write_are_enforced sample\ncore other foreign"
@[coder_level 0] def first : Bytes := [91,91,49,93,93]
@[coder_level 0] def second : Bytes := [91,91,50,93,93]
@[coder_level 0] def a : Request := ⟨owner,"sample.json",some first,.ok,true⟩
@[coder_level 0] def b := {a with encoded := some second}

/-- The Rust synthetic test has two denials followed by one write and a
second attempt with a different payload. No JSON interpretation here. -/
@[coder_level 2] theorem cases_design :
    sample fixture empty [.write {a with name := "foreign.json"},
      .write {a with name := "unregistered.json"},.write a,.write b] =
    [(.invalid,false,none),(.invalid,false,none),(.written,true,some first),
      (.existsAlready,true,some first)] := by decide

@[coder_level 1] theorem names :
    let raw := ["core goal::system_goal_turns systemTurns", "core goal::pending_goal_input goalPending",
      "core agent::tool_cut::goal::restart_isolation restartIsolation"]
    lines "a\r\nb\n\nx\r" = ["a","b","","x\r"] ∧ lines "a\n" = ["a"] ∧
    registered raw "goal::system_goal_turns" "systemTurns.json" = true ∧
    registered raw "goal::pending_goal_input" "goalPending.json" = true ∧
    registered raw "agent::tool_cut::goal::restart_isolation" "restartIsolation.json" = true ∧
    registered raw "system_goal_turns" "systemTurns.json" = false ∧
    registered raw "goal::system_goal_turns" "goalPending.json" = false ∧
    registered raw "goal::system_goal_turns" "systemturns.json" = false ∧
    registered ["core t x ","core  t x"," core t x","core t xx","core t x more","editor t x",
      "core t x\r","core t"] "t" "x.json" = false := by decide

@[coder_level 1] theorem invalid_names :
    registered ["core  x"] "" "x.json" = false ∧
    registered ["core t "] "t" ".json" = false ∧
    registered ["core t x"] "t" "x.JSON" = false ∧
    registered ["core t a"] "t" "a" = false ∧
    registered ["core t x.json"] "t" "x.json.json" = false ∧
    registered ["core t ../x"] "t" "../x.json" = false ∧
    registered ["core t x1"] "t" "x1.json" = false ∧
    registered ["core t é"] "t" "é.json" = false ∧
    registered ["core t a_b"] "t" "a_b.json" = false := by decide

@[coder_level 2] theorem denied :
    sample fixture empty [.write {a with enabled := false,owner := "",encoded := none},
      .write {a with owner := "",encoded := none},.write {a with encoded := none},
      .write {a with io := .createError},.write a,.write {b with encoded := none},
      .write {b with owner := "other"},.write {b with enabled := false}] =
    [(.disabled,false,none),(.invalid,false,none),(.serialization,false,none),
      (.createError,false,none),(.written,true,some first),(.serialization,true,some first),
      (.invalid,true,some first),(.disabled,true,some first)] := by decide

@[coder_level 2] theorem abandoned_cases :
    sample fixture empty [.begin {a with io := .writeError 3},.write b,.finish a.name,
      .write b,.finish a.name] =
    [(.created,true,none),(.existsAlready,true,none),(.writeError,true,some [91,91,49]),
      (.existsAlready,true,some [91,91,49]),(.noHandle,true,some [91,91,49])] ∧
    sample fixture empty [.write {a with io := .writeError 0},.write b] =
    [(.writeError,true,some []),(.existsAlready,true,some [])] := by decide

@[coder_level 2] theorem race :
    let both := line "other" "sample" :: fixture
    let foreign := {b with owner := "other"}
    sample both empty [.begin a,.begin foreign,.finish a.name] =
      [(.created,true,none),(.existsAlready,true,none),(.written,true,some first)] ∧
    sample both empty [.begin foreign,.begin a,.finish a.name] =
      [(.created,true,none),(.existsAlready,true,none),(.written,true,some second)] := by decide

@[coder_level 1] theorem options :
    (observe fixture empty none none "../bad" none).verdict = .disabled ∧
    (observe fixture empty (some "dir") none "sample.json" (some first)).verdict = .invalid ∧
    (observe fixture empty (some "") (some owner) "sample.json" (some first) .createError).verdict =
      .createError ∧
    (observe fixture empty (some "dir") (some owner) "sample.json" (some first)).verdict = .written := by
  decide

end Demo
end Coder.System.ReceiptWriter
