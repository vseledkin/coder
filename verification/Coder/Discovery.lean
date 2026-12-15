/- Discovery is scoped to the connection. Inference may change protocols
   within a gateway. Authentication here models named keys and keyless routes. -/
namespace Coder.Discovery

inductive Protocol | messages | chat | responses
  deriving DecidableEq
inductive Credential | absent | named | disabled
  deriving DecidableEq
inductive Endpoint | shared | direct | anthropic
  deriving DecidableEq
inductive Header | none | bearer | apiKey
  deriving DecidableEq

def listRoute (gateway : Bool) (p : Protocol) (key : Credential) : Endpoint × Header :=
  let endpoint := if gateway then Endpoint.shared
                  else if p = .messages then .anthropic else .direct
  let header := if key ≠ .named then Header.none
                else if endpoint = .anthropic then .apiKey else .bearer
  (endpoint, header)

theorem switch_invariant (p q : Protocol) (key : Credential) :
    listRoute true p key = listRoute true q key := rfl

theorem no_implicit_key (gateway : Bool) (p : Protocol) (key : Credential)
    (h : key ≠ .named) : (listRoute gateway p key).2 = .none := by simp [listRoute, h]

theorem native_header_scope (gateway : Bool) (p : Protocol) (key : Credential) :
    (listRoute gateway p key).2 = .apiKey ↔
    gateway = false ∧ p = .messages ∧ key = .named := by
  cases gateway <;> cases p <;> cases key <;> decide

-- A live request captures the connection and the revision of its login.
-- Pending and failed requests have no list. Empty results stay empty.
abbrev Scope := Nat × Nat

def suggestions (requested active : Scope) (listed : Option (List Nat)) : List Nat :=
  if requested = active then listed.getD [] else []

theorem offered_by_active_login (requested active : Scope) (listed : Option (List Nat))
    (model : Nat) (h : model ∈ suggestions requested active listed) :
    requested = active ∧ model ∈ listed.getD [] := by
  by_cases same : requested = active <;> simp_all [suggestions]

theorem no_fallback (requested active : Scope) :
    suggestions requested active none = [] := by simp [suggestions]

end Coder.Discovery
