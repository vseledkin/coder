import Coder.System.ConsentPath
import Coder.System.PeerGrant

/-! Serialized successful terminal selections of one native chat. Each alias
names a terminal, not a lease. A compatible idle refresh is neither a fresh
open nor a reread of the grant store. Only explicit opens write the store.
The fingerprint and canonical project are fixed throughout. -/
namespace Coder.System.Authority.PeerSessions
open BashGrants

@[coder_level 1] structure Request where
  alias : Nat
  opening : Option BashGrants.Choice

@[coder_level 2] structure Pool where
  saved : Grants
  live : Nat → Option Bool

@[coder_level 1] def empty : Pool := ⟨fun _ => none,fun _ => none⟩

variable (k id : Nat)

@[coder_level 2] def update (s : Pool) (r : Request) : Pool :=
  match r.opening with
  | none => s
  | some choice =>
    let pick : BashGrants.Selection := ⟨k,id,true,choice⟩
    ⟨write s.saved pick,fun p => if p = r.alias then some (enabled s.saved pick) else s.live p⟩

@[coder_level 2] def pool (rs : List Request) := rs.foldl (update k id) empty

@[coder_level 1] def Allowed (r : Request) := r.opening = some .allow

@[coder_level 2] theorem other (s : Pool) (r : Request) (p : Nat) (ne : p ≠ r.alias) :
    (update k id s r).live p = s.live p := by
  cases r with | mk a b => cases b <;> simp_all [update]

@[coder_level 2] theorem forget (s : Pool) (a b : Nat) (different : a ≠ b) :
    let t := update k id s ⟨b,some .revoke⟩
    t.saved k = none ∧ t.live b = some false ∧ t.live a = s.live a ∧
      update k id t ⟨a,none⟩ = t ∧
      ∀ c, (update k id t ⟨c,some .inheritGrant⟩).live c = some false := by
  simp [update,enabled,write,different]

-- Absence of a successful allow anywhere in this history precludes both
-- durable and local restoration, even after any number of idle refreshes.
@[coder_level 2] theorem origin (rs : List Request) (p : Nat)
    (yes : (pool k id rs).live p = some true ∨ (pool k id rs).saved k ≠ none) :
    ∃ r ∈ rs, Allowed r := by
  apply Classical.byContradiction
  intro absent
  suffices off : ∀ s : Pool, s.saved k = none → (∀ a, s.live a ≠ some true) →
      let t := rs.foldl (update k id) s
      t.saved k = none ∧ ∀ a, t.live a ≠ some true by
    obtain ⟨stored,live⟩ := off empty rfl (fun _ => by simp [empty])
    exact yes.elim (live p) (fun h => h stored)
  clear yes
  induction rs with
  | nil => exact fun _ h e => ⟨h,e⟩
  | cons r rs ih =>
    intro s saved live
    apply ih (fun ⟨x,mem,h⟩ => absent ⟨x,List.mem_cons_of_mem _ mem,h⟩)
    · have no : ¬Allowed r := fun h => absent ⟨r,by simp,h⟩
      cases r with | mk a b => cases b with
        | none => exact saved
        | some ch => cases ch <;> simp_all [Allowed,update,write]
    · intro a
      by_cases same : a = r.alias
      · have no : ¬Allowed r := fun h => absent ⟨r,by simp,h⟩
        cases r with | mk b ch => cases ch with
          | none => exact live _
          | some choice => cases choice <;> simp_all [Allowed,update,enabled]
      · rw [other k id s r _ same]; exact live a

-- An actual inherited grant uses the same equality as the route menu model.
@[coder_level 3] theorem agrees (site : ConsentPath.Site) (route : Connection.State)
    (s : Pool) (p : Nat) :
    (update site.key route.route.identity s ⟨p,some .inheritGrant⟩).live p =
      some (ConsentPath.restore site route s.saved).active := by simp [update,ConsentPath.restore]

end Coder.System.Authority.PeerSessions
