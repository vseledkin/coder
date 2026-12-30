import Coder.System.Levels
import Coder.Discovery
import Coder.Pairs
import Coder.BashGrants

/- A switch is resolved locally under the conversation lock. Connection IDs
   stand for the full endpoint/auth/profile fingerprint. Key names, not key
   values, are durable. Credential resolution below models named keys; OAuth
   and Codex grant acquisition are separate Login transitions. -/
namespace Coder.Connection
open Discovery (Protocol)

@[coder_level 1] structure Route where
  identity : Nat
  protocol : Protocol
  key : Nat
  options : Bool := false

-- One canonical event per visible text fragment or tool slot, after decoding
-- wire blocks and normalizing call IDs. Images, formatting and harness notes
-- are not counted as text events. Reasoning is never portable.
@[coder_level 0] inductive Item
  | user (text : Nat) | answer (text : Nat) | call (id : Nat) | result (id : Nat)
  | privateReasoning | opaqueState | image
  deriving DecidableEq

-- Opaque records and provider-bound fields on otherwise visible records
-- are distinct events. Neither survives the portable projection.
@[coder_level 1] def convert (xs : List Item) := xs.filter (fun i => i != .privateReasoning && i != .opaqueState)

@[coder_level 0] def events (id : Nat) (xs : List Item) : List Pairs.Event := xs.filterMap fun
  | .user _ => some .prompt
  | .call k => if k = id then some .call else none
  | .result k => if k = id then some .result else none
  | _ => none

@[coder_level 1] theorem portable (xs : List Item) : Item.privateReasoning ∉ convert xs ∧
    convert (convert xs) = convert xs := by
  simp [convert, List.filter_filter]

@[coder_level 1] theorem no_opaque (xs : List Item) : Item.opaqueState ∉ convert xs := by
  simp [convert]

@[coder_level 1] theorem slots (id : Nat) (xs : List Item) : events id (convert xs) = events id xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x <;> simp [events, convert, List.filterMap_cons] at ih ⊢ <;> simp [ih]

@[coder_level 1] theorem same_recovery (id : Nat) (xs : List Item) :
    (Pairs.scan (events id (convert xs))).slots = (Pairs.scan (events id xs)).slots := by
  rw [slots]

@[coder_level 1] structure State where
  route : Route
  items : List Item
  calls : Nat
  epoch : Nat := 0
  draft : Option Nat := none

-- An ordinary resume, credential save alone, or a declined dialog supplies
-- no consent. The first setup can select without transferring any history.
@[coder_level 0] inductive Consent | keep | initial | confirmed | explicitResume
  deriving DecidableEq

@[coder_level 1] structure Attempt where
  target : Route
  consent : Consent
  ready : Bool := true
  valid : Bool := true

@[coder_level 1] def authorized (s : State) (a : Attempt) : Bool :=
  a.ready && a.valid && match a.consent with
    | .keep => false
    | .initial => s.items.isEmpty
    | .confirmed | .explicitResume => true

-- Same-connection login refreshes the credential in its store only. Explicit
-- CLI adoption can additionally replace options on that same connection.
@[coder_level 1] def step (s : State) (a : Attempt) : State :=
  if authorized s a && (a.target.identity != s.route.identity || a.consent == .explicitResume)
  then
    let items := if a.target.identity = s.route.identity then s.items else convert s.items
    {s with route := a.target, epoch := s.epoch + 1, items}
  else s

@[coder_level 1] theorem stays (s : State) (a : Attempt)
    (h : a.consent = .keep ∨ a.ready = false ∨ a.valid = false) : step s a = s := by
  rcases h with h|h|h <;> simp [step, authorized, h]

@[coder_level 1] theorem requires_consent (s : State) (a : Attempt) (used : s.items ≠ [])
    (changed : (step s a).route.identity ≠ s.route.identity) :
    a.ready = true ∧ a.valid = true ∧ (a.consent = .confirmed ∨ a.consent = .explicitResume) := by
  unfold step at changed
  split at changed
  · rename_i h
    cases c : a.consent <;> simp [authorized, c, used] at h ⊢
    · exact h.1
    · exact h
  · contradiction

@[coder_level 1] theorem replace (s : State) (a : Attempt) (ok : authorized s a = true)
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

@[coder_level 3] theorem no_grant_transfer (s : State) (a : Attempt) (k : Nat) (g : BashGrants.Grants)
    (saved : g k = some s.route.identity) (other : (step s a).route.identity ≠ s.route.identity) :
    BashGrants.enabled g ⟨k,(step s a).route.identity,true,.inheritGrant⟩ = false := by
  simp [BashGrants.enabled, saved, Ne.symm other]

@[coder_level 1] structure Keys where
  env : Nat → Option Nat
  saved : Nat → Option Nat

@[coder_level 1] def credential (r : Route) (keys : Keys) := keys.env r.key <|> keys.saved r.key

theorem current_key (s : State) (a : Attempt) (ok : authorized s a = true)
    (other : a.target.identity ≠ s.route.identity) (keys : Keys) :
    credential (step s a).route keys = (keys.env a.target.key <|> keys.saved a.target.key) := by
  rw [(replace s a ok other).1]; rfl

@[coder_level 1] theorem missing (r : Route) (keys : Keys) (env : keys.env r.key = none)
    (saved : keys.saved r.key = none) : credential r keys = none := by
  simp [credential, env, saved]

-- Each attempt reads fresh sources. Anonymous access is an explicit policy,
-- not a successful lookup with an empty result. No dispatch mutates history.
@[coder_level 1] def attempt (s : State) (keys : Keys) (anonymous : Bool) : State :=
  if anonymous || (credential s.route keys).isSome then {s with calls := s.calls + 1} else s

@[coder_level 1] theorem fails_closed (s : State) (keys : Keys) (absent : credential s.route keys = none) :
    attempt s keys false = s ∧ (attempt s keys true).calls = s.calls + 1 := by
  simp [attempt, absent]

@[coder_level 1] private def initial : State := ⟨⟨0,.responses,0,true⟩,[.user 0,.answer 1],1,0,none⟩
@[coder_level 0] private def messages (r : Route) := decide (r.protocol = .messages)
@[coder_level 0] private def visible (s : State) := [(s.items.contains (.user 0)).toNat, (s.items.contains (.answer 1)).toNat]
@[coder_level 3] private def terminal (s : State) :=
  [s.route.key, (messages s.route).toNat, s.route.options.toNat, (s.epoch != 0).toNat,
   (BashGrants.enabled (fun _ => some 0) ⟨0,s.route.identity,true,.inheritGrant⟩).toNat,
   s.draft.isSome.toNat] ++ visible s ++ [s.calls]

@[coder_level 3] def terminalRuns :=
  let dest : Route := ⟨1,.messages,1,false⟩
  let declined := step initial ⟨dest,.keep,true,true⟩
  let accepted := step declined ⟨dest,.confirmed,true,true⟩
  let repaired := step {accepted with draft := some 2} ⟨⟨2,.responses,2,false⟩,.confirmed,true,true⟩
  [initial,declined,accepted,repaired].map terminal

namespace Continuity

-- IDs below denote normalized slots and exact nonempty text fragments, not
-- native wire records. Summary text is a prompt, not an opaque compaction ID.
@[coder_level 1] structure View where
  prompts : List Nat
  answers : List Nat
  results : List Nat
  slots : List (Bool × Nat)

@[coder_level 1] def accept (old new : View) : Bool :=
  old.slots == new.slots && old.prompts.isSublist new.prompts &&
    old.answers.isSublist new.answers && old.results.isSublist new.results

@[coder_level 1] theorem keeps_context {old new : View} (ok : accept old new = true) :
    old.slots = new.slots ∧ old.prompts.Sublist new.prompts ∧
    old.answers.Sublist new.answers ∧ old.results.Sublist new.results := by
  simp only [accept, Bool.and_eq_true, beq_iff_eq, List.isSublist_iff_sublist] at ok
  exact ⟨ok.1.1.1, ok.1.1.2, ok.1.2, ok.2⟩

@[coder_level 1] theorem no_missing_summary {old new : View} {summary : Nat}
    (present : summary ∈ old.prompts) (lost : summary ∉ new.prompts) : accept old new = false := by
  cases h : accept old new with
  | false => rfl
  | true => exact (lost ((keeps_context h).2.1.subset present)).elim

@[coder_level 1] def runs :=
  let old : View := ⟨[0,1], [2], [3], [(true,1),(false,1)]⟩
  let candidates := [old, {old with prompts := [1]}, {old with prompts := [0]},
    {old with answers := []}, {old with slots := [(false,1)]},
    {old with slots := [(true,1)], results := []},
    {old with slots := [(true,1),(false,2)]}, {old with results := []}]
  [Protocol.messages, .chat, .responses].map fun _ => candidates.map fun v => (accept old v).toNat

end Continuity

namespace Picker

-- Selecting another connection is one commit, not a preference change followed
-- by a migration. A normal resume reads the committed pair, not the home model.
@[coder_level 1] structure Saved where
  session : State
  model : Nat
  home : Nat

@[coder_level 3] def choose (s : Saved) (rev : Nat → Nat) (sources : List Discovery.Listing)
    (row : Discovery.Row) (a : Attempt) : Saved :=
  if row ∈ Discovery.menu rev sources ∧ row.1.1 = a.target.identity ∧
      a.target.identity ≠ s.session.route.identity ∧ authorized s.session a then
    {s with session := step s.session a, model := row.2}
  else s

@[coder_level 3] theorem stale (s : Saved) (rev : Nat → Nat) (sources) (row : Discovery.Row) (a : Attempt) (h : row.1.2 ≠ rev row.1.1) :
    choose s rev sources row a = s := by
  unfold choose
  split
  · rename_i ok; exact (h (Discovery.row_origin ok.1).1).elim
  · rfl

@[coder_level 1] theorem unchanged (s : Saved) (rev sources row a) (h : authorized s.session a = false) :
    choose s rev sources row a = s := by simp [choose, h]

theorem exact_pair (s rev sources row a) (changed : choose s rev sources row a ≠ s) :
    let dest := choose s rev sources row a
    dest.session.route.identity = row.1.1 ∧ dest.model = row.2 ∧ dest.home = s.home ∧
      dest.session.items = convert s.session.items := by
  unfold choose at changed ⊢
  split
  · rename_i ok
    obtain ⟨_, id, other, ready⟩ := ok
    obtain ⟨route, items, _⟩ := replace _ _ ready other
    exact ⟨by simp [route, id], rfl, rfl, items⟩
  · rename_i denied
    exact (changed (ite_eq_right denied)).elim

@[coder_level 3] def runs : List (List Nat) :=
  let target : Route := ⟨1, .messages, 1, false⟩
  let start : Saved := ⟨initial, 0, 0⟩
  let lists (v : Nat) : List Discovery.Listing := [⟨(0,v), some [1]⟩, ⟨(1,v), some [1]⟩]
  let pick (s : Saved) (shown now : Nat) (consent : Consent) :=
    choose s (fun _ => now) (lists shown) ((1,shown),1) ⟨target,consent,true,true⟩
  let declined := pick start 0 0 .keep
  let rotated := pick declined 0 1 .confirmed
  let accepted := pick rotated 1 1 .confirmed
  let persisted (s : Saved) := [(Discovery.menu (fun _ => 0) (lists 0)).length,
    s.session.route.identity, s.model, (s.home == start.home).toNat, s.session.calls]
  let keys : Keys := ⟨fun _ => none, fun k => if k = 1 then some 2 else none⟩
  let wire (s : Saved) := [(credential s.session.route keys == some 2).toNat, s.model] ++ visible s.session
  let resumed := {accepted with session := attempt accepted.session keys false}
  [persisted declined, persisted rotated, persisted accepted, wire accepted, wire resumed]

end Picker

@[coder_level 1] private def observe (cross : Bool) (s : State) (n : Nat) (keys : Keys) :=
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
@[coder_level 1] def conversionRuns :=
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
