import Coder.AgentPicker

/-! Antigravity permission construction, before Wire.send. Normalization must
preserve row order, multiplicity and equality of every valid string. `valid`
means nonempty, at most 256 UTF-8 bytes, unchanged by trim, no control chars.
Invalid values can never equal a valid string. No JSON or Unicode checker here. -/
namespace Coder.PermissionChoice

@[coder_level 0] inductive Field where
  | missing  -- absent or not a string
  | empty
  | invalid  -- nonempty string failing a remaining valid() check
  | valid (atom : Nat)
  deriving DecidableEq

@[coder_level 0] inductive Side | allow | reject deriving DecidableEq

@[coder_level 0] inductive Kind where
  | once (side : Side)
  | always (side : Side)
  | other
  deriving DecidableEq

@[coder_level 0] structure Row where
  kind : Kind
  id : Field
  deriving DecidableEq

-- Select by kind *before* inspecting the ID. Count across the original
-- array, including persistent, opposite-side and unrecognized kinds.
@[coder_level 1] def pick (xs : List Row) (s : Side) : Option Nat :=
  match xs.find? (fun r => decide (r.kind = .once s)) with
  | some ⟨_,.valid i⟩ =>
    if (xs.filter (fun r => decide (r.id = .valid i))).length = 1 then some i else none
  | _ => none

@[coder_level 1] def Qualifies (xs : List Row) (s : Side) (i : Nat) : Prop :=
  (∃ pre post, xs = pre ++ ⟨.once s,.valid i⟩ :: post ∧ ∀ r ∈ pre, r.kind ≠ .once s) ∧
  xs.filter (fun r => decide (r.id = .valid i)) = [⟨.once s,.valid i⟩]

@[coder_level 1] theorem pick_iff (xs : List Row) (s : Side) (i : Nat) :
    pick xs s = some i ↔ Qualifies xs s i := by
  have first : xs.find? (fun r => decide (r.kind = .once s)) = some ⟨.once s,.valid i⟩ ↔
      ∃ pre post, xs = pre ++ ⟨.once s,.valid i⟩ :: post ∧ ∀ r ∈ pre, r.kind ≠ .once s := by
    simp [List.find?_eq_some_iff_append]
  unfold Qualifies pick
  rw [← first]
  constructor
  · intro result
    cases h : xs.find? (fun r => decide (r.kind = .once s)) with
    | none => simp [h] at result
    | some row =>
      obtain ⟨kind,id⟩ := row
      have k : kind = .once s := by simpa using List.find?_some h
      subst kind
      cases id <;> simp [h] at result
      case valid j =>
        obtain ⟨one,rfl⟩ := result
        obtain ⟨a,ha⟩ := List.length_eq_one_iff.mp one
        have mem := List.mem_of_find?_eq_some h
        have mem' : (⟨.once s,.valid j⟩ : Row) ∈ xs.filter (fun r => decide (r.id = .valid j)) :=
          List.mem_filter.mpr ⟨mem,by simp⟩
        rw [ha,List.mem_singleton] at mem'
        subst a
        exact ⟨rfl,ha⟩
  · rintro ⟨h,only⟩
    simp [h,only]

@[coder_level 1] theorem exclusive {xs s t i} (a : Qualifies xs s i) (b : Qualifies xs t i) :
    s = t := by
  have h := a.2.symm.trans b.2
  simpa using h

@[coder_level 1] structure Request where
  title : Field
  options : Option (List Row)  -- none means absent or not an array

@[coder_level 1] def candidate (q : Request) (s : Side) : Option Nat :=
  match q.title, q.options with
  | .valid _, some xs => pick xs s
  | _, _ => none

@[coder_level 1] def Offered (q : Request) (s : Side) (i : Nat) : Prop :=
  ∃ title xs, q.title = .valid title ∧ q.options = some xs ∧ Qualifies xs s i

@[coder_level 1] theorem candidate_iff (q : Request) (s : Side) (i : Nat) :
    candidate q s = some i ↔ Offered q s i := by
  rcases q with ⟨title,xs⟩
  cases title <;> cases xs <;> simp [candidate,Offered,pick_iff]

-- Side is provenance, not an additional field in the selected response.
@[coder_level 0] inductive Decision where
  | cancelled
  | selected (side : Side) (id : Nat)
  deriving DecidableEq

-- yes means exactly Some("yes"); it is irrelevant without a live dialog.
@[coder_level 1] def permission (q : Request) (active yes : Bool) : Decision :=
  if !active then .cancelled else
    match candidate q .allow, yes, candidate q .reject with
    | some a, true, _ => .selected .allow a
    | _, _, some d => .selected .reject d
    | _, _, _ => .cancelled

@[coder_level 1] theorem approve_iff (q : Request) (active yes : Bool) (i : Nat) :
    permission q active yes = .selected .allow i ↔
    active = true ∧ Offered q .allow i ∧ yes = true := by
  rw [← candidate_iff]
  cases active <;> cases yes <;> cases a : candidate q .allow <;>
    cases d : candidate q .reject <;> simp [permission,a,d]

@[coder_level 1] theorem deny_iff (q : Request) (active yes : Bool) (i : Nat) :
    permission q active yes = .selected .reject i ↔
    active = true ∧ Offered q .reject i ∧ (candidate q .allow = none ∨ yes = false) := by
  rw [← candidate_iff]
  cases active <;> cases yes <;> cases a : candidate q .allow <;>
    cases d : candidate q .reject <;> simp [permission,a,d]

@[coder_level 1] theorem cancel_iff (q : Request) (active yes : Bool) :
    permission q active yes = .cancelled ↔ active = false ∨
    (candidate q .reject = none ∧ (candidate q .allow = none ∨ yes = false)) := by
  cases active <;> cases yes <;> cases a : candidate q .allow <;>
    cases d : candidate q .reject <;> simp [permission,a,d]

-- The externally selected ID does not carry the ghost side. Uniqueness
-- prevents even a valid rejection from selecting the approved offer's ID.
@[coder_level 1] theorem selected_iff (q : Request) (active yes : Bool) (i : Nat) :
    (Offered q .allow i ∧ ∃ s, permission q active yes = .selected s i) ↔
    active = true ∧ Offered q .allow i ∧ yes = true := by
  constructor
  · rintro ⟨offer,side,result⟩
    cases side with
    | allow => exact (approve_iff ..).mp result
    | reject =>
      obtain ⟨_,deny,_⟩ := (deny_iff ..).mp result
      obtain ⟨_,xs,_,eq,a⟩ := offer
      obtain ⟨_,ys,_,eq',b⟩ := deny
      have := Option.some.inj (eq.symm.trans eq')
      subst ys
      cases exclusive a b
  · exact fun h => ⟨h.2.1,.allow,(approve_iff ..).mpr h⟩

-- Only the processing caller supplies the turn bit. It does not prove
-- which prompt caused the request. A bound session has passed valid().
@[coder_level 0] inductive Method | requestPermission | update | other deriving DecidableEq

@[coder_level 1] structure Callback where
  method : Method
  id : Option Nat -- absent vs present JSON atom (including null)
  session : Field
  request : Request

@[coder_level 0] def owned (current : Option Nat) (c : Callback) : Bool :=
  match current with
  | none => false
  | some id => decide (c.session = .valid id)

@[coder_level 0] theorem owned_iff (current : Option Nat) (c : Callback) :
    owned current c = true ↔ ∃ id, current = some id ∧ c.session = .valid id := by
  cases current <;> simp [owned]

@[coder_level 1] inductive Action where
  | reply (id : Nat) (decision : Decision)
  | unsupported (id : Nat)  -- -32601
  | update
  | ignore
  deriving DecidableEq

-- Action construction only. On successful handling Agent.event returns
-- the separate `owned current c` bit, including for ignored notifications.
@[coder_level 1] def event (current : Option Nat) (turn : Bool) (c : Callback) (yes : Bool) : Action :=
  match c.id, c.method with
  | some id, .requestPermission => .reply id (permission c.request (owned current c && turn) yes)
  | some id, _ => .unsupported id
  | none, .update => if owned current c then .update else .ignore
  | none, _ => .ignore

@[coder_level 1] theorem reply_iff (current : Option Nat) (turn : Bool) (c : Callback)
    (yes : Bool) (id : Nat) (d : Decision) :
    event current turn c yes = .reply id d ↔
    c.method = .requestPermission ∧ c.id = some id ∧
    permission c.request (owned current c && turn) yes = d := by
  cases h : c.id <;> cases m : c.method <;> simp [event,h,m]
  split <;> simp

@[coder_level 1] theorem affirmative_iff (current : Option Nat) (turn : Bool) (c : Callback)
    (yes : Bool) (id i : Nat) :
    event current turn c yes = .reply id (.selected .allow i) ↔
    c.method = .requestPermission ∧ c.id = some id ∧ owned current c = true ∧
    turn = true ∧ Offered c.request .allow i ∧ yes = true := by
  simp [reply_iff,approve_iff,and_assoc]

-- The picker abstracts exactly the eligible one-shot approval, *not*
-- availability of an arbitrary option. Method and ID are outer guards.
@[coder_level 2] theorem picker (current : Option Nat) (turn : Bool) (c : Callback)
    (yes : Bool) (id : Nat) :
    (∃ i, event current turn c yes = .reply id (.selected .allow i)) ↔
    c.method = .requestPermission ∧ c.id = some id ∧
    AgentPicker.allow (owned current c) turn (candidate c.request .allow).isSome yes = true := by
  simp only [affirmative_iff,← candidate_iff,AgentPicker.allow,Bool.and_eq_true,
    Option.isSome_iff_exists]
  grind

-- Independently expose when permission() consults the dialog. Merely
-- supplying yes on any other callback cannot affect its action.
@[coder_level 1] def asks (current : Option Nat) (turn : Bool) (c : Callback) : Bool :=
  decide (c.method = .requestPermission) && c.id.isSome && owned current c && turn &&
    (candidate c.request .allow).isSome

@[coder_level 1] theorem asks_iff (current : Option Nat) (turn : Bool) (c : Callback) :
    asks current turn c = true ↔
    ∃ id i, event current turn c true = .reply id (.selected .allow i) := by
  simp only [asks,affirmative_iff,← candidate_iff,Bool.and_eq_true,decide_eq_true_eq,
    Option.isSome_iff_exists]
  grind

@[coder_level 1] theorem answer_matters (current : Option Nat) (turn : Bool) (c : Callback) :
    event current turn c true ≠ event current turn c false ↔ asks current turn c = true := by
  cases h : c.id <;> cases m : c.method <;> simp [event,h,m,asks]
  cases o : owned current c <;> cases turn <;> cases a : candidate c.request .allow <;>
    cases d : candidate c.request .reject <;> simp [permission,a,d]

namespace Example

@[coder_level 0] def offer (xs : List Row) : Callback :=
  ⟨.requestPermission,some 40,.valid 8,⟨.valid 2,some xs⟩⟩

-- Persistent row collides with the first allow ID. A later unambiguous
-- allow must not repair it. Repetition of the same row also counts twice.
@[coder_level 1] theorem duplicate :
    let a : Row := ⟨.once .allow,.valid 11⟩
    let c := offer [a,⟨.always .reject,.valid 11⟩,⟨.once .allow,.valid 12⟩]
    asks (some 8) true c = false ∧
    event (some 8) true c true = .reply 40 .cancelled ∧
    event (some 8) true (offer [a,a]) true = .reply 40 .cancelled ∧
    event (some 8) true (offer [⟨.other,.valid 11⟩,a]) true = .reply 40 .cancelled ∧
    event (some 8) true (offer [a,⟨.once .reject,.valid 11⟩]) false = .reply 40 .cancelled := by
  decide

@[coder_level 1] theorem bad_first :
    let later : Row := ⟨.once .allow,.valid 12⟩
    let deny : Row := ⟨.once .reject,.valid 13⟩
    let c := offer [⟨.once .allow,.invalid⟩,later,deny]
    asks (some 8) true c = false ∧
    event (some 8) true c true = .reply 40 (.selected .reject 13) ∧
    event (some 8) true (offer [⟨.once .allow,.missing⟩,later]) true = .reply 40 .cancelled ∧
    event (some 8) true (offer [later,⟨.once .reject,.empty⟩,deny]) false = .reply 40 .cancelled := by
  decide

@[coder_level 1] theorem alternatives :
    let p : Row := ⟨.always .allow,.valid 5⟩
    let d : Row := ⟨.always .reject,.valid 6⟩
    let c := offer [p,d,⟨.other,.invalid⟩,⟨.once .reject,.valid 13⟩,⟨.once .allow,.valid 12⟩]
    event (some 8) true (offer [p,d]) true = .reply 40 .cancelled ∧
    asks (some 8) true c = true ∧
    event (some 8) true c true = .reply 40 (.selected .allow 12) ∧
    event (some 8) true c false = .reply 40 (.selected .reject 13) ∧
    event (some 8) false c true = .reply 40 .cancelled ∧
    event (some 9) true c true = .reply 40 .cancelled ∧
    event none true c true = .reply 40 .cancelled ∧
    event (some 8) true {c with id := some 0} true = .reply 0 (.selected .allow 12) ∧
    event (some 8) true {c with id := none} true = .ignore ∧
    event (some 8) true {c with method := .update} true = .unsupported 40 := by
  decide

@[coder_level 1] theorem malformed :
    let c := offer [⟨.once .allow,.valid 12⟩,⟨.once .reject,.valid 13⟩]
    let bad := {c with request := {c.request with title := .invalid}}
    let absent := {c with request := {c.request with options := none}}
    asks (some 8) true bad = false ∧
    event (some 8) true bad true = .reply 40 .cancelled ∧
    event (some 8) true bad false = .reply 40 .cancelled ∧
    event (some 8) true absent true = .reply 40 .cancelled := by
  decide
end Example
end Coder.PermissionChoice
