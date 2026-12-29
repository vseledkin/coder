import Coder.System.Levels
/- Discovery is scoped to the connection. Inference may change protocols
   within a gateway. Authentication here models named keys and keyless routes. -/
namespace Coder.Discovery

@[coder_level 0] inductive Protocol | messages | chat | responses
  deriving DecidableEq
@[coder_level 0] inductive Credential | absent | named | disabled
  deriving DecidableEq
@[coder_level 0] inductive Endpoint | shared | direct | anthropic
  deriving DecidableEq
@[coder_level 0] inductive Header | none | bearer | apiKey
  deriving DecidableEq

@[coder_level 1] def listRoute (gateway : Bool) (p : Protocol) (key : Credential) : Endpoint × Header :=
  let endpoint := if gateway then Endpoint.shared
                  else if p = .messages then .anthropic else .direct
  let header := if key ≠ .named then Header.none
                else if endpoint = .anthropic then .apiKey else .bearer
  (endpoint, header)

@[coder_level 1] theorem switch_invariant (p q : Protocol) (key : Credential) :
    listRoute true p key = listRoute true q key := rfl

@[coder_level 1] theorem no_implicit_key (gateway : Bool) (p : Protocol) (key : Credential)
    (h : key ≠ .named) : (listRoute gateway p key).2 = .none := by simp [listRoute, h]

@[coder_level 1] theorem native_header_scope (gateway : Bool) (p : Protocol) (key : Credential) :
    (listRoute gateway p key).2 = .apiKey ↔
    gateway = false ∧ p = .messages ∧ key = .named := by
  cases gateway <;> cases p <;> cases key <;> decide

-- A live request captures the connection and the revision of its login.
-- Pending and failed requests have no list. Empty results stay empty.
@[coder_level 0] abbrev Scope := Nat × Nat

@[coder_level 1] def suggestions (requested active : Scope) (listed : Option (List Nat)) : List Nat :=
  if requested = active then listed.getD [] else []

@[coder_level 1] theorem offered_by_active_login (requested active : Scope) (listed : Option (List Nat))
    (model : Nat) (h : model ∈ suggestions requested active listed) :
    requested = active ∧ model ∈ listed.getD [] := by
  by_cases same : requested = active <;> simp_all [suggestions]

@[coder_level 1] theorem no_fallback (requested active : Scope) :
    suggestions requested active none = [] := by simp [suggestions]

-- A row retains both its connection and the revision that supplied the ID.
-- IDs need not be unique across sources. The live revision is read again on commit.
@[coder_level 0] structure Listing where
  requested : Scope
  listed : Option (List Nat)

@[coder_level 0] abbrev Row := Scope × Nat

@[coder_level 1] def menu (revision : Nat → Nat) (sources : List Listing) : List Row :=
  sources.flatMap fun src =>
    (suggestions src.requested (src.requested.1, revision src.requested.1) src.listed).map
      fun id => (src.requested, id)

@[coder_level 1] theorem row_origin {rev : Nat → Nat} {sources : List Listing} {row : Row}
    (h : row ∈ menu rev sources) :
    row.1.2 = rev row.1.1 ∧ ∃ src ∈ sources, src.requested = row.1 ∧ row.2 ∈ src.listed.getD [] := by
  obtain ⟨src, hs, offered⟩ := List.mem_flatMap.mp h
  obtain ⟨id, hi, rfl⟩ := List.mem_map.mp offered
  obtain ⟨same, valid⟩ := offered_by_active_login _ _ _ _ hi
  exact ⟨congrArg Prod.snd same, src, hs, rfl, valid⟩

end Coder.Discovery
