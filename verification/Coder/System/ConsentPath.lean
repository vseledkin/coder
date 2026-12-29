import Coder.Connection
import Coder.Trust

/-! One eligible native terminal selection. The session key and canonical project
stay fixed; the current route supplies the variable part of the grant identity.
Menu choices and trust writes are external decisions, not decoded transcript data.
Re-enter inheritance only on a committed connection step or an explicit reopen. -/
namespace Coder.System.ConsentPath
open BashGrants

@[coder_level 1] structure Site where
  key : Nat
  project : String

@[coder_level 3] structure State where
  session : Connection.State
  chat : Chat
  projects : Trust.Table

@[coder_level 1] inductive Event where
  | tools (unlocked stored : Bool) (pick : Option Bool)
  | connect (attempt : Connection.Attempt)
  | project (allow : Bool)
  | reopen

@[coder_level 3] def restore (x : Site) (r : Connection.State) (g : Grants) : Chat :=
  ⟨g, enabled g ⟨x.key,r.route.identity,true,.inheritGrant⟩⟩

@[coder_level 3] def advance (x : Site) (s : State) : Event → State
  | .tools unlocked stored pick =>
    {s with chat := menu s.chat x.key s.session.route.identity true unlocked stored pick}
  | .connect a =>
    let r := Connection.step s.session a
    {s with session := r, chat := if r.epoch = s.session.epoch then s.chat
                                 else restore x r s.chat.grants}
  | .project allow => {s with projects := Trust.record s.projects x.project allow}
  | .reopen => {s with chat := restore x s.session s.chat.grants}

@[coder_level 3] def run (x : Site) (s : State) (es : List Event) := es.foldl (advance x) s

-- No converse: a failed durable removal turns off just the live permission.
@[coder_invariant, coder_level 3] def Bound (x : Site) (s : State) : Prop :=
  s.chat.active = true → s.chat.grants x.key = some s.session.route.identity

@[coder_level 3] def manual (s : State) (available : Bool) :=
  Manual.allows (fun f => match f with
    | .granted => s.chat.active
    | .available => available
    | _ => false) Manual.runGuard

variable {x : Site} {s : State}

@[coder_level 3] theorem manual_iff (s : State) (available : Bool) :
    manual s available = true ↔ s.chat.active = true ∧ available = true :=
  Manual.authorization _

@[coder_level 3] theorem restored (x : Site) (r : Connection.State) (g : Grants) :
    (restore x r g).active = true ↔ g x.key = some r.route.identity := by
  unfold restore
  exact (restore_iff g x.key r.route.identity true).trans (and_iff_right rfl)

@[coder_level 1] theorem enable_iff (c : Chat) (k id : Nat) (u w : Bool) (p : Option Bool)
    (off : c.active = false) :
    (menu c k id true u w p).active = true ↔ u = true ∧ w = true ∧ p = some true := by
  cases p with
  | none => simp [menu,off]
  | some on => cases on <;> cases u <;> cases w <;> simp [menu,off]

@[coder_level 1] theorem erase_iff (c : Chat) (k id : Nat) (u w : Bool) (p : Option Bool)
    (held : c.grants k ≠ none) :
    (menu c k id true u w p).grants k = none ↔ u = true ∧ w = true ∧ p = some false := by
  cases p with
  | none => simp [menu,held]
  | some on => cases on <;> cases u <;> cases w <;> cases live : c.active <;>
      simp [menu,write,live,held]

@[coder_level 3] theorem blocked (x : Site) (s : State) (u w : Bool) (p : Option Bool)
    (h : u = false ∨ p = none ∨ (p = some true ∧ s.chat.active = true)) :
    advance x s (.tools u w p) = s := by
  simp [advance,no_consent _ _ _ _ _ _ _ h]

-- Consent alone is not readiness; initial setup does not move an existing history.
@[coder_level 3] theorem refused (x : Site) (s : State) (a : Connection.Attempt)
    (h : a.consent = .keep ∨ a.ready = false ∨ a.valid = false ∨
      (a.consent = .initial ∧ s.session.items ≠ [])) :
    advance x s (.connect a) = s := by
  have same : Connection.step s.session a = s.session := by
    rcases h with h|h|h|⟨initial,used⟩
    · exact Connection.stays _ _ (.inl h)
    · exact Connection.stays _ _ (.inr (.inl h))
    · exact Connection.stays _ _ (.inr (.inr h))
    · simp [Connection.step,Connection.authorized,initial,used]
  simp [advance,same]

@[coder_level 3] theorem change_iff (x : Site) (s : State) (a : Connection.Attempt)
    (used : s.session.items ≠ []) :
    (advance x s (.connect a)).session.route.identity ≠ s.session.route.identity ↔
      a.ready = true ∧ a.valid = true ∧ (a.consent = .confirmed ∨ a.consent = .explicitResume) ∧
        a.target.identity ≠ s.session.route.identity := by
  change (Connection.step s.session a).route.identity ≠ _ ↔ _
  constructor
  · intro changed
    obtain ⟨ready,valid,choice⟩ := Connection.requires_consent _ _ used changed
    refine ⟨ready,valid,choice,?_⟩
    intro same
    unfold Connection.step at changed
    split at changed <;> exact changed (by first | exact same | rfl)
  · rintro ⟨ready,valid,choice,other⟩
    have ok : Connection.authorized s.session a = true := by
      rcases choice with h|h <;> simp [Connection.authorized,ready,valid,h]
    rw [(Connection.replace _ _ ok other).1]
    exact other

@[coder_level 3] theorem confirmed (x : Site) (s : State) (a : Connection.Attempt)
    (yes : a.consent = .confirmed) (ready : a.ready = true) (valid : a.valid = true)
    (other : a.target.identity ≠ s.session.route.identity) :
    let t := advance x s (.connect a)
    t.session.route = a.target ∧ t.session.items = Connection.convert s.session.items ∧
    t.session.epoch = s.session.epoch + 1 ∧ t.session.calls = s.session.calls ∧
    t.session.draft = s.session.draft ∧ t.projects = s.projects ∧ t.chat.grants = s.chat.grants ∧
    (t.chat.active = true ↔ s.chat.grants x.key = some a.target.identity) ∧
    (s.chat.grants x.key = some s.session.route.identity → t.chat.active = false) := by
  have ok : Connection.authorized s.session a = true := by
    simp [Connection.authorized,yes,ready,valid]
  obtain ⟨route,items,epoch⟩ := Connection.replace _ _ ok other
  obtain ⟨_,calls,draft⟩ := Connection.history s.session [a]
  have changed : (Connection.step s.session a).route.identity ≠ s.session.route.identity := by
    rw [route]; exact other
  refine ⟨route,items,epoch,calls,draft,rfl,?_⟩
  simp only [advance,epoch,Nat.succ_ne_self,ite_false]
  refine ⟨rfl,?_,fun held => Connection.no_grant_transfer _ _ _ _ held changed⟩
  rw [restored,route]

@[coder_level 3] theorem preserve (h : Bound x s) (e : Event) : Bound x (advance x s e) := by
  cases e with
  | project => exact h
  | reopen => exact (restored ..).mp
  | tools u w p =>
    cases p with
    | none => exact h
    | some on =>
      cases u <;> cases w <;> cases on <;> cases live : s.chat.active <;>
        simp [Bound,advance,menu,write,live] <;> exact h live
  | connect a =>
    unfold Bound
    simp only [advance]
    split
    · rename_i same
      unfold Connection.step at same ⊢
      split at same <;> rename_i cond
      · simp at same
      · rw [ite_eq_right cond]; exact h
    · exact (restored ..).mp

@[coder_level 3] theorem maintained (h : Bound x s) (es : List Event) : Bound x (run x s es) := by
  induction es generalizing s with
  | nil => exact h
  | cons e _ ih => exact ih (preserve h e)

-- Retention is measured at *every* cut, not by comparing just the two ends.
@[coder_invariant, coder_level 3] def Retained (x : Site) (s : State) (es : List Event) (id : Nat) : Prop :=
  ∀ pre post, es = pre ++ post → (run x s pre).chat.grants x.key = some id

@[coder_level 3] theorem created (x : Site) (s : State) (e : Event) (id : Nat)
    (now : (advance x s e).chat.grants x.key = some id) (new : s.chat.grants x.key ≠ some id) :
    e = .tools true true (some true) ∧ s.chat.active = false ∧ s.session.route.identity = id := by
  cases e with
  | project | reopen => exact (new now).elim
  | connect a =>
    simp only [advance] at now
    split at now <;> exact (new now).elim
  | tools u w p =>
    cases p with
    | none => exact (new now).elim
    | some on =>
      cases u <;> cases w <;> cases on <;> cases live : s.chat.active <;>
        simp [advance,menu,write,live,new] at now ⊢
      exact now

@[coder_level 3] theorem origin (x : Site) (s : State) (es : List Event) (id : Nat)
    (saved : (run x s es).chat.grants x.key = some id) :
    Retained x s es id ∨ ∃ pre post, es = pre ++ .tools true true (some true) :: post ∧
      let t := run x s pre
      t.chat.active = false ∧ t.session.route.identity = id ∧ t.chat.grants x.key ≠ some id ∧
      Retained x (advance x t (.tools true true (some true))) post id := by
  induction es generalizing s with
  | nil =>
    left; intro pre post eq
    cases pre with
    | nil => exact saved
    | cons => contradiction
  | cons e es ih =>
    rcases ih (advance x s e) saved with held|⟨pre,post,split,rest⟩
    · by_cases old : s.chat.grants x.key = some id
      · left; intro pre post eq
        cases pre with
        | nil => exact old
        | cons a pre =>
          obtain ⟨rfl,tail⟩ := List.cons.inj eq
          exact held _ _ tail
      · obtain ⟨rfl,off,route⟩ := created x s e id (held [] es rfl) old
        exact .inr ⟨[],es,rfl,off,route,old,held⟩
    · exact .inr ⟨e::pre,post,by rw [split]; rfl,rest⟩

-- A manual authorization is a read of live permission and availability,
-- never of project trust. Inherited grants need no invented dialog event.
@[coder_level 3] theorem consent (h : Bound x s) (es : List Event) (available : Bool)
    (empty : s.chat.grants x.key = none) (ok : manual (run x s es) available = true) :
    available = true ∧ ∃ pre post, es = pre ++ .tools true true (some true) :: post ∧
      let t := run x s pre
      t.chat.active = false ∧ t.session.route.identity = (run x s es).session.route.identity ∧
      Retained x (advance x t (.tools true true (some true))) post t.session.route.identity := by
  obtain ⟨live,ready⟩ := (manual_iff ..).mp ok
  refine ⟨ready,?_⟩
  rcases origin x s es _ (maintained h es live) with old|⟨pre,post,split,off,route,_,held⟩
  · have clash := old [] es rfl
    change s.chat.grants x.key = some _ at clash
    rw [empty] at clash; contradiction
  · exact ⟨pre,post,split,off,route,route.symm ▸ held⟩

@[coder_level 1] def attempt : Event → Option Connection.Attempt
  | .connect a => some a
  | _ => none

@[coder_level 3] theorem frame (x : Site) (s : State) (es : List Event) :
    let t := run x s es
    t.session = (es.filterMap attempt).foldl Connection.step s.session ∧
    (∀ k, k ≠ x.key → t.chat.grants k = s.chat.grants k) ∧
    (∀ p, p ≠ x.project → t.projects p = s.projects p) := by
  induction es generalizing s with
  | nil => exact ⟨rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  | cons e es ih =>
    obtain ⟨route,grants,projects⟩ := ih (advance x s e)
    refine ⟨route.trans ?_,fun k h => (grants k h).trans ?_,fun p h => (projects p h).trans ?_⟩
    · cases e <;> rfl
    · cases e with
      | tools => exact other_chats _ _ _ _ _ _ _ _ h
      | connect => simp only [advance]; split <;> rfl
      | _ => rfl
    · cases e with
      | project => exact Trust.preserve_other _ _ _ _ h
      | _ => rfl

@[coder_level 3] theorem history (x : Site) (s : State) (es : List Event) :
    let t := run x s es
    Connection.convert t.session.items = Connection.convert s.session.items ∧
    t.session.calls = s.session.calls ∧ t.session.draft = s.session.draft ∧
    ∀ id, Connection.events id t.session.items = Connection.events id s.session.items := by
  intro t
  have hist := Connection.history s.session (es.filterMap attempt)
  rw [← (frame x s es).1] at hist
  refine ⟨hist.1,hist.2.1,hist.2.2,fun id => ?_⟩
  rw [← Connection.slots id t.session.items,hist.1,Connection.slots]

-- Use the portable view, not merely a nonempty initial list. A switch
-- may strip every opaque item and hence change the initial-setup check.
@[coder_level 3] theorem continuing (x : Site) (s : State) (es : List Event)
    (visible : Connection.convert s.session.items ≠ []) (a : Connection.Attempt) :
    let t := run x s es
    (advance x t (.connect a)).session.route.identity ≠ t.session.route.identity ↔
      a.ready = true ∧ a.valid = true ∧ (a.consent = .confirmed ∨ a.consent = .explicitResume) ∧
        a.target.identity ≠ t.session.route.identity := by
  intro t
  apply change_iff
  intro empty
  apply visible
  rw [← (history x s es).1,empty]; rfl

@[coder_level 1] def decision : Event → Option Bool
  | .project allow => some allow
  | _ => none

@[coder_level 3] theorem trust (x : Site) (s : State) (es : List Event) (p : String) :
    Trust.decode ((run x s es).projects p) =
      if p = x.project then (es.filterMap decision).getLast?.or (Trust.decode (s.projects p))
      else Trust.decode (s.projects p) := by
  by_cases same : p = x.project
  · subst p; rw [ite_eq_left rfl]
    rw [← List.reverse_reverse es]
    generalize es.reverse = rs
    induction rs with
    | nil => rfl
    | cons e rs ih =>
      rw [List.reverse_cons,show run x s (rs.reverse ++ [e]) = advance x (run x s rs.reverse) e by
        simp [run]]
      cases e with
      | project => simp [advance,Trust.remembered,decision]
      | _ => simpa [advance,decision] using ih
  · rw [ite_eq_right same,(frame x s es).2.2 p same]

@[coder_level 3] theorem no_self (x : Site) (s : State) (es : List Event) (p : String)
    (before : Trust.visible s.projects p = false)
    (after : Trust.visible (run x s es).projects p = true) :
    p = x.project ∧ .project true ∈ es := by
  unfold Trust.visible at before after
  rw [trust] at after
  split at after
  · rename_i same
    refine ⟨same,?_⟩
    cases h : (es.filterMap decision).getLast? with
    | none => simp [h,Option.or,before] at after
    | some b =>
      have yes : b = true := by simpa [h,Option.or] using after
      subst b
      obtain ⟨e,mem,d⟩ := List.mem_filterMap.mp (List.mem_of_getLast? h)
      cases e <;> simp [decision] at d
      subst_vars; exact mem
  · rw [before] at after; contradiction

-- Same external choices, different initial table: no change to either the
-- terminal grant or connection. This does not assert equal prompt contents.
@[coder_level 3] theorem separate (x : Site) (s : State) (es : List Event) (t : Trust.Table) :
    let a := run x s es
    let b := run x {s with projects := t} es
    b.chat = a.chat ∧ b.session = a.session := by
  induction es generalizing s t with
  | nil => exact ⟨rfl,rfl⟩
  | cons e es ih =>
    cases e with
    | project allow => exact ih (advance x s (.project allow)) (Trust.record t x.project allow)
    | tools u w p => exact ih (advance x s (.tools u w p)) t
    | connect a => exact ih (advance x s (.connect a)) t
    | reopen => exact ih (advance x s .reopen) t

@[coder_level 3] theorem failure (h : Bound x s) (live : s.chat.active = true) :
    let f := advance x s (.tools true false (some false))
    f.chat.active = false ∧ f.chat.grants = s.chat.grants ∧
    (∀ available, manual f available = false) ∧
    (advance x f .reopen).chat.active = true ∧
    (∀ a : Connection.Attempt, a.consent = .keep → advance x f (.connect a) = f) := by
  intro f
  have eq : f.chat = ⟨s.chat.grants,false⟩ :=
    failed_change s.chat x.key s.session.route.identity false (by simp [live])
  refine ⟨by rw [eq],by rw [eq],?_,?_,
    fun a keep => refused x f a (.inl keep)⟩
  · intro available
    simp [manual,eq,Manual.allows,Manual.runGuard]
  · exact (restored x f.session f.chat.grants).mpr (by rw [eq]; exact h live)

-- A successful retry is permitted even when already locally off, and does
-- not depend on the identity of the grant left by the failed operation.
@[coder_level 3] theorem repair (x : Site) (s : State) :
    let f := advance x s (.tools true false (some false))
    let t := advance x f (.tools true true (some false))
    f.chat.active = false ∧ f.chat.grants = s.chat.grants ∧ t.chat.active = false ∧
    t.chat.grants x.key = none ∧ advance x t (.tools true true (some false)) = t ∧
    ∀ r, (restore x r t.chat.grants).active = false := by
  intro f t
  have fixed := BashGrants.repair s.chat x.key s.session.route.identity
  obtain ⟨off,saved,disabled,_,stable⟩ := fixed s.session.route.identity
  refine ⟨off,saved,disabled,?_,?_,fun r => (fixed r.route.identity).2.2.2.1⟩
  · simp [t,advance,menu,write]
  · change {t with chat := menu t.chat x.key s.session.route.identity true true true (some false)} = t
    exact congrArg (fun c => {t with chat := c}) stable

-- Every finite suffix lacking a successful Enable stays off, even with
-- arbitrary connection, trust and reopen inputs. No fairness assumption.
@[coder_level 3] theorem stays_off (x : Site) (s : State) (es : List Event)
    (no : Event.tools true true (some true) ∉ es) :
    let off := advance x s (.tools true true (some false))
    let t := run x off es
    t.chat.grants x.key = none ∧ t.chat.active = false ∧ ∀ available, manual t available = false := by
  intro off t
  have empty : off.chat.grants x.key = none := by simp [off,advance,menu,write]
  have clear : t.chat.grants x.key = none := by
    cases eq : t.chat.grants x.key with
    | none => rfl
    | some id =>
      rcases origin x off es id eq with held|⟨pre,post,split,_⟩
      · have clash : off.chat.grants x.key = some id := held [] es rfl
        rw [empty] at clash; contradiction
      · exact (no (by rw [split]; simp)).elim
  have start : Bound x off := by simp [Bound,off,advance,menu]
  have down : t.chat.active = false := by
    cases eq : t.chat.active with
    | false => rfl
    | true =>
      have clash : t.chat.grants x.key = some t.session.route.identity := maintained start es eq
      rw [clear] at clash; contradiction
  exact ⟨clear,down,fun available => by simp [manual,Manual.allows,Manual.runGuard,down]⟩

-- Contrast two returns to the exact original route from the same off state.
-- A declined switch is not a reopen. A confirmed switch is not an erasure.
@[coder_level 4] theorem roundTrip (h : Bound x s) (live : s.chat.active = true)
    (dest : Connection.Route) (different : dest.identity ≠ s.session.route.identity) :
    let f := advance x s (.tools true false (some false))
    let a := advance x f (.connect ⟨dest,.keep,true,true⟩)
    let b := advance x a (.connect ⟨dest,.confirmed,true,true⟩)
    let back := Event.connect ⟨s.session.route,.confirmed,true,true⟩
    let retry := advance x b (.tools true true (some false))
    a = f ∧ a.chat.active = false ∧ b.session.route = dest ∧ b.chat.active = false ∧
    b.chat.grants x.key = some s.session.route.identity ∧
    (advance x b back).chat.active = true ∧ retry.chat.grants x.key = none ∧
    (advance x retry back).chat.active = false ∧ (advance x retry back).projects = s.projects ∧
    (advance x retry back).session = (advance x b back).session := by
  intro f a b back retry
  obtain ⟨off,saved,_,_,decline⟩ := failure h live
  have same : a = f := decline _ rfl
  have prior : a.chat.grants x.key = some a.session.route.identity := by
    rw [same]; exact (congrFun saved x.key).trans (h live)
  have diff : dest.identity ≠ a.session.route.identity := by rw [same]; exact different
  obtain ⟨route,_,_,_,_,_,kept,_,blockedOld⟩ :=
    confirmed x a ⟨dest,.confirmed,true,true⟩ rfl rfl rfl diff
  have store : b.chat.grants x.key = some s.session.route.identity := by
    exact (congrFun kept x.key).trans (prior.trans (by rw [same]; rfl))
  have ret : s.session.route.identity ≠ b.session.route.identity := by
    rw [show b.session.route = dest from route]; exact Ne.symm different
  obtain ⟨_,_,_,_,_,_,_,inheritOld,_⟩ := confirmed x b ⟨s.session.route,.confirmed,true,true⟩ rfl rfl rfl ret
  refine ⟨same,by rw [same]; exact off,route,blockedOld prior,store,inheritOld.mpr store,?_,?_,rfl,rfl⟩
  · simp [retry,advance,menu,write]
  · exact (stays_off x b [back] (by simp [back])).2.1

namespace Controls

@[coder_level 0] def site : Site := ⟨7,"delta"⟩

@[coder_level 0] def initial : State :=
  ⟨⟨⟨3,.responses,1,false⟩,[.user 1,.privateReasoning,.answer 2,.opaqueState],1,5,some 9⟩,
    ⟨fun _ => none,false⟩,fun _ => none⟩

@[coder_level 0] def target : Connection.Route := ⟨4,.responses,1,false⟩

@[coder_level 1] def lead : List Event :=
  [.reopen,.project false,.tools true true none,.tools true false (some true)]

-- Start without any durable grant. The successful menu action is a real
-- false-to-true edge after failed storage, not an already-on no-op.
@[coder_level 4] theorem witness :
    let start := run site initial lead
    let on := advance site start (.tools true true (some true))
    let failed := advance site on (.tools true false (some false))
    let away := run site failed [.connect ⟨target,.keep,true,true⟩,
      .connect ⟨target,.confirmed,true,true⟩]
    let back := Event.connect ⟨initial.session.route,.confirmed,true,true⟩
    let unrepaired := advance site away back
    let final := run site away [.tools true true (some false),back,.reopen]
    start.chat.active = false ∧ start.chat.grants site.key = none ∧
    Trust.decode (on.projects site.project) = some false ∧ manual on true = true ∧
    manual on false = false ∧ failed.chat.grants site.key = some 3 ∧ manual failed true = false ∧
    away.session.route.identity = 4 ∧ away.chat.active = false ∧
    manual unrepaired true = true ∧ final.session = unrepaired.session ∧
    final.session.epoch = 7 ∧ final.session.items = [.user 1,.answer 2] ∧
    final.session.calls = 1 ∧ final.session.draft = some 9 ∧ final.chat.grants site.key = none ∧
    manual final true = false ∧ Trust.decode (final.projects site.project) = some false ∧
    Trust.visible (advance site final (.project true)).projects "delta " = false ∧
    Trust.visible (advance site final (.project true)).projects site.project = true ∧
    manual (advance site final (.project true)) true = false := by
  intro start on failed away back unrepaired final
  have empty : Bound site initial := by simp [Bound,initial]
  have valid : Bound site on := preserve (maintained empty lead) _
  obtain ⟨_,_,_,down,_,restoredOld,_,removed,_,same⟩ := roundTrip valid rfl target (by decide +kernel)
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,down,(manual_iff _ _).mpr ⟨restoredOld,rfl⟩,
    same,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- Why continuing requires a nonempty portable view. This is a control on
-- Connection.authorized, not a claim of reachable Rust onboarding.
@[coder_level 3] theorem opaqueOnly :
    let s := {initial with session := {initial.session with items := [.opaqueState]}}
    let a : Connection.Attempt := ⟨initial.session.route,.initial,true,true⟩
    let t := advance site s (.connect ⟨target,.confirmed,true,true⟩)
    s.session.items ≠ [] ∧ t.session.items = [] ∧ a.consent = .initial ∧
    (advance site t (.connect a)).session.route.identity ≠ t.session.route.identity ∧
    (advance site t (.connect a)).chat.active = false := by
  decide +kernel

end Controls
end Coder.System.ConsentPath
