import Coder.Discovery
import Coder.Pairs
import Coder.BashGrants

/- A switch is resolved locally under the conversation lock. Connection IDs
   stand for the full endpoint/auth/profile fingerprint. Key names, not key
   values, are durable. Credential resolution below models named keys; OAuth
   and Codex grant acquisition are separate Login transitions. -/
namespace Coder.Connection
open Discovery (Protocol)

structure Route where
  identity : Nat
  protocol : Protocol
  key : Nat
  options : Bool := false

-- One canonical event per visible text fragment or tool slot, after decoding
-- wire blocks and normalizing call IDs. Images, formatting and harness notes
-- are not counted as text events. Reasoning is never portable.
inductive Item
  | user (text : Nat) | answer (text : Nat) | call (id : Nat) | result (id : Nat)
  | privateReasoning | opaqueState | image
  deriving DecidableEq

-- Opaque records and provider-bound fields on otherwise visible records
-- are distinct events. Neither survives the portable projection.
def convert (xs : List Item) := xs.filter (fun i => i != .privateReasoning && i != .opaqueState)

def events (id : Nat) (xs : List Item) : List Pairs.Event := xs.filterMap fun
  | .user _ => some .prompt
  | .call k => if k = id then some .call else none
  | .result k => if k = id then some .result else none
  | _ => none

theorem portable (xs : List Item) : Item.privateReasoning ∉ convert xs ∧
    convert (convert xs) = convert xs := by
  simp [convert, List.filter_filter]

theorem no_opaque (xs : List Item) : Item.opaqueState ∉ convert xs := by
  simp [convert]

theorem slots (id : Nat) (xs : List Item) : events id (convert xs) = events id xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [events, convert, List.filterMap_cons] at ih ⊢ <;> simp [ih]

theorem same_recovery (id : Nat) (xs : List Item) :
    (Pairs.scan (events id (convert xs))).slots = (Pairs.scan (events id xs)).slots := by
  rw [slots]

structure State where
  route : Route
  items : List Item
  calls : Nat
  epoch : Nat := 0
  draft : Option Nat := none

-- An ordinary resume, credential save alone, or a declined dialog supplies
-- no consent. The first setup can select without transferring any history.
inductive Consent | keep | initial | confirmed | explicitResume
  deriving DecidableEq

structure Attempt where
  target : Route
  consent : Consent
  ready : Bool := true
  valid : Bool := true

def authorized (s : State) (a : Attempt) : Bool :=
  a.ready && a.valid && match a.consent with
    | .keep => false
    | .initial => s.items.isEmpty
    | .confirmed | .explicitResume => true

-- Same-connection login refreshes the credential in its store only. Explicit
-- CLI adoption can additionally replace options on that same connection.
def step (s : State) (a : Attempt) : State :=
  if authorized s a && (a.target.identity != s.route.identity || a.consent == .explicitResume)
  then
    let items := if a.target.identity = s.route.identity then s.items else convert s.items
    {s with route := a.target, epoch := s.epoch + 1, items}
  else s

theorem stays (s : State) (a : Attempt)
    (h : a.consent = .keep ∨ a.ready = false ∨ a.valid = false) : step s a = s := by
  rcases h with h|h|h <;> simp [step, authorized, h]

theorem requires_consent (s : State) (a : Attempt) (used : s.items ≠ [])
    (changed : (step s a).route.identity ≠ s.route.identity) :
    a.ready = true ∧ a.valid = true ∧ (a.consent = .confirmed ∨ a.consent = .explicitResume) := by
  unfold step at changed
  split at changed
  · rename_i h
    cases c : a.consent <;> simp [authorized, c, used] at h ⊢
    · exact h.1
    · exact h
  · contradiction

theorem replace (s : State) (a : Attempt) (ok : authorized s a = true)
    (other : a.target.identity ≠ s.route.identity) :
    (step s a).route = a.target ∧ (step s a).items = convert s.items ∧
    (step s a).epoch = s.epoch + 1 := by
  simp [step, ok, other]

-- No sign-in, rejection, resume or protocol round-trip sends the draft or
-- increments usage. The ordered visible transcript is invariant, not just its size.
theorem history (s : State) (as : List Attempt) :
    let final := as.foldl step s
    convert final.items = convert s.items ∧ final.calls = s.calls ∧ final.draft = s.draft := by
  induction as generalizing s with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons a as ih =>
    have ⟨items,calls,draft⟩ := ih (step s a)
    simp only [List.foldl_cons, items, calls, draft]
    unfold step
    split <;> simp only
    · split <;> simp [(portable _).2]
    · simp

theorem no_grant_transfer (s : State) (a : Attempt) (k : Nat) (g : BashGrants.Grants)
    (saved : g k = some s.route.identity) (other : (step s a).route.identity ≠ s.route.identity) :
    BashGrants.enabled g ⟨k,(step s a).route.identity,true,.inheritGrant⟩ = false := by
  simp [BashGrants.enabled, saved, Ne.symm other]

structure Keys where
  env : Nat → Option Nat
  saved : Nat → Option Nat

def credential (r : Route) (keys : Keys) := keys.env r.key <|> keys.saved r.key

theorem current_key (s : State) (a : Attempt) (ok : authorized s a = true)
    (other : a.target.identity ≠ s.route.identity) (keys : Keys) :
    credential (step s a).route keys = (keys.env a.target.key <|> keys.saved a.target.key) := by
  rw [(replace s a ok other).1]; rfl

theorem missing (r : Route) (keys : Keys) (env : keys.env r.key = none)
    (saved : keys.saved r.key = none) : credential r keys = none := by
  simp [credential, env, saved]

-- Each attempt reads fresh sources. Anonymous access is an explicit policy,
-- not a successful lookup with an empty result. No dispatch mutates history.
def attempt (s : State) (keys : Keys) (anonymous : Bool) : State :=
  if anonymous || (credential s.route keys).isSome then {s with calls := s.calls + 1} else s

theorem fails_closed (s : State) (keys : Keys) (absent : credential s.route keys = none) :
    attempt s keys false = s ∧ (attempt s keys true).calls = s.calls + 1 := by
  simp [attempt, absent]

private def initial : State := ⟨⟨0,.responses,0,true⟩,[.user 0,.answer 1],1,0,none⟩
private def messages (r : Route) := decide (r.protocol = .messages)
private def visible (s : State) := [(s.items.contains (.user 0)).toNat, (s.items.contains (.answer 1)).toNat]
private def terminal (s : State) :=
  [s.route.key, (messages s.route).toNat, s.route.options.toNat, (s.epoch != 0).toNat,
   (BashGrants.enabled (fun _ => some 0) ⟨0,s.route.identity,true,.inheritGrant⟩).toNat,
   s.draft.isSome.toNat] ++ visible s ++ [s.calls]

def terminalRuns :=
  let dest : Route := ⟨1,.messages,1,false⟩
  let declined := step initial ⟨dest,.keep,true,true⟩
  let accepted := step declined ⟨dest,.confirmed,true,true⟩
  let repaired := step {accepted with draft := some 2} ⟨⟨2,.responses,2,false⟩,.confirmed,true,true⟩
  [initial,declined,accepted,repaired].map terminal

private def observe (cross : Bool) (s : State) (n : Nat) (keys : Keys) :=
  let r := s.route
  let key := credential r keys
  [cross.toNat,n,key.getD 0,(messages r && key.isSome).toNat,r.options.toNat,
   (s.items.contains .privateReasoning).toNat] ++ visible s ++
  [(r.key == 1).toNat,(messages r).toNat,(s.epoch != 0).toNat,s.calls + 1]

def providerRuns := [false,true].flatMap fun cross =>
  let old := {initial with items := [.user 0,.privateReasoning,.answer 1]}
  let dest : Route := ⟨1,if cross then .messages else .responses,1,false⟩
  let s := [⟨dest,.explicitResume,true,false⟩,⟨dest,.explicitResume,false,true⟩,
            ⟨dest,.explicitResume,true,true⟩].foldl step old
  let keys (saved : Nat) (env : Option Nat) : Keys :=
    ⟨fun k => if k = 1 then env else some 1, fun k => if k = 1 then some saved else none⟩
  let sources := [keys 2 none, keys 3 none, keys 3 (some 4)]
  let done := sources.foldl (fun state k => attempt state k false) s
  let lost := attempt done ⟨fun _ => none, fun _ => none⟩ false
  (sources.zipIdx.map fun (current,n) => observe cross {s with calls := s.calls + n} n current) ++
    [[cross.toNat, sources.length, lost.calls, (lost.items != done.items).toNat]]

-- Responses separates the assistant text and both calls. Chat and Messages
-- pack those calls into one assistant row. Each result occupies its own row.
def conversionRuns :=
  let protocols := [Protocol.responses, .chat, .messages].zipIdx
  let visibleItems := convert [.user 0,.opaqueState,.image,.privateReasoning,.answer 1,.call 1,.call 2,.result 1,.result 2,.opaqueState]
  let tools := visibleItems.filterMap fun
    | .call id => some (10 + id)
    | .result id => some (20 + id)
    | _ => none
  let rows (p : Protocol) := (visibleItems.filter fun
    | .image => false -- embedded in the user row
    | .call _ => decide (p = .responses)
    | _ => true).length
  protocols.flatMap fun (_,src) => protocols.map fun (p,dst) =>
    [src,dst,rows p,visibleItems.count Item.privateReasoning,visibleItems.count (Item.user 0),
      visibleItems.count (Item.answer 1), visibleItems.count Item.image, visibleItems.count Item.opaqueState] ++ tools

end Coder.Connection
