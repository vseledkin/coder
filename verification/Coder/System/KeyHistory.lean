import Coder.Connection
import Coder.Login
import Coder.System.RequestPin

/-! One fixed issuer, well formed account records, explicit plan Responses destination.
Numbers are synthetic equality labels (time in integral seconds). No auto/key fallback.
A login grant has plan scope and both tokens. An existing registration receives a
matching issued ID in this slice; fresh registration uses the Login callback guard. -/
namespace Coder.System.KeyHistory
open Connection (Item)

@[coder_level 0] structure Pair where
  access : Nat
  rotation : Nat
  expires : Nat
  deriving DecidableEq

@[coder_level 1] structure Store where
  active : Option Nat
  saved : Nat → Option (Pair × Bool)

@[coder_level 1] def select (s : Store) : Option Nat := do
  let id ← s.active
  let (_,plan) ← s.saved id
  if plan then some id else none

@[coder_level 1] theorem selection (s : Store) (id : Nat) :
    select s = some id ↔ s.active = some id ∧ ∃ p, s.saved id = some (p,true) := by
  cases h : s.active with
  | none => simp [select,h]
  | some i =>
    by_cases eq : i = id
    · subst i; cases j : s.saved id with
      | none => simp [select,h,j]
      | some v => rcases v with ⟨p,b⟩; cases b <;> simp [select,h,j]
    · cases j : s.saved i with
      | none => simp [select,h,j,eq]
      | some v => rcases v with ⟨p,b⟩; cases b <;> simp [select,h,j,eq]

@[coder_level 1] def put (s : Store) (id : Nat) (v : Option (Pair × Bool)) : Store :=
  {s with saved := fun j => if j = id then v else s.saved j}

@[coder_level 1] structure Sign where
  subject : Nat
  replace : Bool
  callbacks : List Login.Callback
  grant : Pair

@[coder_level 2] def accepted (s : Store) (x : Sign) :=
  Login.saved (x.callbacks.foldl Login.handle .waiting) &&
    (x.replace || s.active.isNone || s.active == some x.subject)

@[coder_level 2] theorem guarded (s : Store) (x : Sign) (before after : List Login.Callback)
    (c : Login.Callback) (trace : x.callbacks = before ++ c :: after)
    (foreign : ∀ e ∈ before, e = .unrelated ∨ e = .wrongState)
    (stop : Login.handle .waiting c ≠ .waiting) :
    accepted s x = true ↔ c = .code true true ∧
      (x.replace = true ∨ s.active = none ∨ s.active = some x.subject) := by
  simp only [accepted,trace,List.foldl_append,Login.ignores_foreign _ _ foreign,
    List.foldl_cons,Login.final _ stop,Bool.and_eq_true,Login.requires_nonce]
  simp [or_assoc]

@[coder_level 0] inductive Reply where
  | terminal | transient | rotated (newPair : Pair) (scope : Option Bool)

@[coder_level 1] structure Demand where
  now : Nat
  rejected : Option Nat
  reply : Reply

-- The returned store can change even with no bearer. Only a successful
-- fresh grant or a non-rejected cached access with >300s left can pass.
@[coder_level 1] def token (s : Store) (id : Nat) (d : Demand) : Store × Option Nat :=
  if s.active != some id then (s,none) else
  match s.saved id with
  | some (p,true) =>
    if d.rejected != some p.access && decide (d.now + 300 < p.expires) then (s,some p.access)
    else match d.reply with
      | .terminal => (put s id none,none)
      | .transient => (s,none)
      | .rotated q scope =>
        let plan := scope.getD true
        (put s id (some (q,plan)),if plan then some q.access else none)
  | _ => (s,none)

@[coder_level 2] theorem locked (s : Store) (id : Nat) (d : Demand)
    (miss : select s ≠ some id) : token s id d = (s,none) := by
  by_cases a : s.active = some id
  · cases h : s.saved id with
    | none => simp [token,a,h]
    | some v =>
      rcases v with ⟨p,b⟩; cases b
      · simp [token,a,h]
      · exact (miss ((selection s id).mpr ⟨a,p,h⟩)).elim
  · simp [token,a]

@[coder_level 2] theorem issued (s : Store) (id k : Nat) (d : Demand)
    (ok : (token s id d).2 = some k) :
    select s = some id ∧ select (token s id d).1 = some id ∧
    ∃ p, (token s id d).1.saved id = some (p,true) ∧ k = p.access := by
  by_cases hit : select s = some id
  · obtain ⟨a,p,h⟩ := (selection s id).mp hit
    refine ⟨hit,?_⟩
    simp only [token,a,h,bne_self_eq_false,Bool.false_eq_true,↓reduceIte] at ok ⊢
    by_cases use : (d.rejected != some p.access && decide (d.now + 300 < p.expires)) = true <;> simp only [use,↓reduceIte] at ok ⊢
    · exact ⟨hit,p,h,(Option.some.inj ok).symm⟩
    · cases r : d.reply with
      | terminal | transient => simp [r] at ok
      | rotated q scope =>
        cases b : scope.getD true <;> simp [r,b] at ok ⊢
        exact ⟨(selection _ _).mpr ⟨a,q,by simp [put]⟩,q,by simp [put],ok.symm⟩
  · simp [locked s id d hit] at ok

@[coder_level 1] inductive Edit where
  | login (x : Sign) | logout | renew (id : Nat) (d : Demand)

@[coder_level 2] def update (s : Store) : Edit → Store
  | .login x => if accepted s x then
      {put s x.subject (some (x.grant,true)) with active := some x.subject} else s
  | .logout => match s.active with | none => s | some i => put s i none
  | .renew id d => (token s id d).1

@[coder_level 2] theorem cleared (s : Store) :
    let t := update s .logout
    t.active = s.active ∧ select t = none ∧
    ∀ i, t.saved i = if s.active = some i then none else s.saved i := by
  cases h : s.active <;> simp [update,h,select,put] <;> grind

-- Neither a stale refresh nor an inactive retained account can resurrect access.
@[coder_level 2] theorem no_gain (s : Store) (e : Edit) (id : Nat)
    (hit : select (update s e) = some id) :
    select s = some id ∨ ∃ x, e = .login x ∧ accepted s x = true ∧ x.subject = id := by
  cases e with
  | logout => rw [(cleared s).2.1] at hit; contradiction
  | login x =>
    by_cases a : accepted s x = true
    · exact .inr ⟨x,rfl,a,Option.some.inj (by simpa [update,a] using ((selection _ _).mp hit).1)⟩
    · exact .inl (by simpa [update,a] using hit)
  | renew j d =>
    left
    by_cases ok : select s = some j
    · have active : (token s j d).1.active = s.active := by
        unfold token; split
        · rfl
        · split
          · split
            · rfl
            · cases d.reply <;> rfl
          · rfl
      have eq := ((selection _ _).mp hit).1
      change (token s j d).1.active = some id at eq
      rw [active,((selection _ _).mp ok).1] at eq
      exact ok.trans eq
    · simpa [update,locked s j d ok] using hit

@[coder_level 2] theorem isolated (s : Store) (j : Nat) (e : Edit)
    (other : match e with
      | .login x => j ≠ x.subject
      | .logout => s.active ≠ some j
      | .renew id _ => j ≠ id) : (update s e).saved j = s.saved j := by
  cases e with
  | login x => simp only at other; simp [update,put]; split <;> simp [other]
  | logout => simp only at other; simp [update,put]; split <;> simp <;> grind
  | renew id d =>
    change j ≠ id at other
    simp only [update,token]
    split
    · rfl
    · split
      · split
        · rfl
        · cases d.reply <;> simp [put,other]
      · rfl

@[coder_level 1] theorem cached (s : Store) (id : Nat) (p : Pair) (d : Demand)
    (a : s.active = some id) (h : s.saved id = some (p,true))
    (fresh : d.now + 300 < p.expires) (ok : d.rejected ≠ some p.access) :
    token s id d = (s,some p.access) := by simp [token,a,h,fresh,ok]

-- One alternate profile. The identity is a fixed route fingerprint, not
-- the account, bearer, or model. The key slot is unused on explicit plan.
@[coder_level 1] def plan : Connection.Route := ⟨1,.responses,0,false⟩

@[coder_level 2] structure State where
  auth : Store
  chat : Connection.State

@[coder_level 1] inductive Event where
  | account (e : Edit)
  | switch (confirmed : Bool)

@[coder_level 3] def advance (s : State) : Event → State
  | .account e => {s with auth := update s.auth e}
  | .switch yes =>
    let a : Connection.Attempt := ⟨plan,if yes then .confirmed else .keep,
      (select s.auth).isSome,true⟩
    {s with chat := Connection.step s.chat a}

@[coder_level 2] def converted (c : Connection.State) : Connection.State :=
  {c with route := plan, epoch := c.epoch+1, items := Connection.convert c.items}

@[coder_level 3] theorem switch_rule (s : State) (yes : Bool) :
    (advance s (.switch yes)).chat =
      if yes ∧ (select s.auth).isSome ∧ plan.identity ≠ s.chat.route.identity
      then converted s.chat else s.chat := by
  cases yes <;> by_cases h : plan.identity = s.chat.route.identity <;>
    simp [advance,Connection.step,Connection.authorized,converted,h]

-- Continuity is at account granularity: rotation and successful re-login
-- to that subject need not keep the same token, or even the registration.
@[coder_level 2, coder_invariant] def Held (id : Nat) (s : State) : List Event → Prop
  | [] => select s.auth = some id
  | e :: es => select s.auth = some id ∧ Held id (advance s e) es

@[coder_level 2] theorem held_start {id s xs} (h : Held id s xs) : select s.auth = some id := by
  cases xs with
  | nil => exact h
  | cons => exact h.1

@[coder_level 2] def Signed (s : State) (xs : List Event) (id : Nat) : Prop :=
  ∃ pre x post, xs = pre ++ .account (.login x) :: post ∧
    accepted (pre.foldl advance s).auth x = true ∧ x.subject = id ∧
    Held id (advance (pre.foldl advance s) (.account (.login x))) post

@[coder_level 2] theorem origin (s : State) (xs : List Event) (id : Nat)
    (hit : select (xs.foldl advance s).auth = some id) :
    Held id s xs ∨ Signed s xs id := by
  induction xs generalizing s with
  | nil => exact .inl hit
  | cons e es ih =>
    rcases ih (advance s e) hit with old | ⟨pre,x,post,eq,h,i,held⟩
    · cases e with
      | switch b => exact .inl ⟨held_start (s := advance s (.switch b)) old,old⟩
      | account a =>
        rcases no_gain s.auth a id (held_start old) with same | ⟨x,rfl,h,i⟩
        · exact .inl ⟨same,old⟩
        · exact .inr ⟨[],x,es,rfl,h,i,old⟩
    · exact .inr ⟨e::pre,x,post,by rw [eq]; rfl,h,i,held⟩

@[coder_level 3, coder_invariant] def Frame (s : State) (xs : List Event) : Prop :=
  let t := xs.foldl advance s
  t.chat = s.chat ∨
    (t.chat = converted s.chat ∧ plan.identity ≠ s.chat.route.identity ∧
      ∃ pre post id, xs = pre ++ .switch true :: post ∧
        (pre.foldl advance s).chat = s.chat ∧ select (pre.foldl advance s).auth = some id)

@[coder_level 3] theorem maintained (s : State) (xs : List Event) : Frame s xs := by
  suffices all : ∀ ys : List Event, Frame s ys.reverse by simpa using all xs.reverse
  intro ys
  induction ys with
  | nil => exact Or.inl rfl
  | cons e es ih =>
    unfold Frame at ih ⊢
    simp only [List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil]
    have keep (h : (advance (es.reverse.foldl advance s) e).chat =
        (es.reverse.foldl advance s).chat) : Frame s (es.reverse ++ [e]) := by
      unfold Frame
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,h]
      rcases ih with same | ⟨eq,diff,pre,post,id,cut,eq',ready⟩
      · exact .inl same
      · exact .inr ⟨eq,diff,pre,post ++ [e],id,by rw [cut]; simp,eq',ready⟩
    cases e with
    | account => simpa only [Frame,List.foldl_append,List.foldl_cons,List.foldl_nil] using keep rfl
    | switch yes =>
      by_cases guard : yes ∧ (select (es.reverse.foldl advance s).auth).isSome ∧
          plan.identity ≠ (es.reverse.foldl advance s).chat.route.identity
      · obtain ⟨rfl,ready,diff⟩ := guard
        rcases ih with same | ⟨eq,_⟩
        · obtain ⟨id,h⟩ := Option.isSome_iff_exists.mp ready
          refine .inr ⟨?_,by rwa [same] at diff,es.reverse,[],id,rfl,same,h⟩
          rw [switch_rule,ite_eq_left ⟨rfl,ready,diff⟩,same]
        · rw [eq] at diff; exact (diff rfl).elim
      · simpa only [Frame,List.foldl_append,List.foldl_cons,List.foldl_nil] using keep (by rw [switch_rule,ite_eq_right guard])

@[coder_level 3] theorem history (s : State) (xs : List Event) (i : Nat) :
    let c := (xs.foldl advance s).chat
    c.calls = s.chat.calls ∧ c.draft = s.chat.draft ∧
    Connection.events i c.items = Connection.events i s.chat.items ∧
    (c.route.identity ≠ s.chat.route.identity →
      c.items = Connection.convert s.chat.items ∧ Item.privateReasoning ∉ c.items ∧
      Item.opaqueState ∉ c.items ∧ c.epoch = s.chat.epoch + 1) := by
  rcases maintained s xs with h | ⟨h,_⟩
  · simp [h]
  · simp [h,converted,Connection.slots,(Connection.portable _).1,Connection.no_opaque]

-- Re-read selection on each open attempt; edits in the gap occur after
-- selection but before locked mint. No mint for a changed or absent pin source.
@[coder_level 2] def source (s : State) :=
  if s.chat.route.identity = plan.identity then select s.auth else none

@[coder_level 3] def request (s : State) (pin : RequestPin.Pin) (gap : List Edit) (d : Demand) :=
  let live := gap.foldl update s.auth
  let result := match source s with
    | none => (live,none)
    | some i => if pin = none ∨ pin = some (RequestPin.Source.plan i) then token live i d else (live,none)
  (result.1,RequestPin.step ⟨pin,false⟩ ⟨(source s).map RequestPin.Source.plan,result.2⟩)

@[coder_level 3] theorem dispatch (s : State) (pin : RequestPin.Pin) (gap : List Edit) (d : Demand)
    (u : RequestPin.State) (c : RequestPin.Source) (t : Option Nat)
    (sent : (request s pin gap d).2 = some (u,.dispatch c t)) :
    ∃ id p, s.chat.route.identity = plan.identity ∧ select s.auth = some id ∧
      (pin = none ∨ pin = some (.plan id)) ∧ select (gap.foldl update s.auth) = some id ∧
      c = .plan id ∧ t = some p.access ∧ u = ⟨some (.plan id),false⟩ ∧
      (request s pin gap d).1.saved id = some (p,true) ∧
      select (request s pin gap d).1 = some id := by
  simp only [request] at sent ⊢
  obtain ⟨_,sel,allowed,minted,rfl⟩ := RequestPin.dispatch.mp sent
  change (source s).map RequestPin.Source.plan = some c at sel
  obtain ⟨id,h,rfl⟩ := Option.map_eq_some_iff.mp sel
  have route : s.chat.route.identity = plan.identity := by
    by_cases a : s.chat.route.identity = plan.identity
    · exact a
    · simp [source,a] at h
  have act : select s.auth = some id := by simpa [source,route] using h
  simp only [RequestPin.Token,h,ite_eq_left allowed] at minted ⊢
  obtain ⟨rfl,present⟩ := minted
  obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp present
  obtain ⟨live,post,p,hp,eq⟩ := issued _ id k d hk
  exact ⟨id,p,route,act,allowed,live,rfl,hk.trans (congrArg some eq),rfl,hp,post⟩

-- Eligibility to share THIS portable history, not a serialization or a POST.
-- The subject authorizing destination readiness need not be the one now selected.
@[coder_level 4] theorem disclosure (s : State) (xs : List Event) (pin : RequestPin.Pin)
    (gap : List Edit) (d : Demand) (u : RequestPin.State) (c : RequestPin.Source) (t : Option Nat)
    (other : plan.identity ≠ s.chat.route.identity) (off : select s.auth = none)
    (sent : (request (xs.foldl advance s) pin gap d).2 = some (u,.dispatch c t)) :
    (xs.foldl advance s).chat = converted s.chat ∧
    ∃ pre post thenId nowId p, xs = pre ++ .switch true :: post ∧
      (pre.foldl advance s).chat = s.chat ∧ Signed s pre thenId ∧ Signed s xs nowId ∧
      c = .plan nowId ∧ (pin = none ∨ pin = some c) ∧
      select (gap.foldl update (xs.foldl advance s).auth) = some nowId ∧
      (request (xs.foldl advance s) pin gap d).1.saved nowId = some (p,true) ∧ t = some p.access := by
  have fresh (es : List Event) (id : Nat) (hit : select (es.foldl advance s).auth = some id) :
      Signed s es id := by
    rcases origin s es id hit with held | sign
    · have bad := held_start held; rw [off] at bad; contradiction
    · exact sign
  obtain ⟨id,p,route,act,allowed,live,rfl,bearer,_,saved,_⟩ := dispatch _ _ _ _ _ _ _ sent
  rcases maintained s xs with same | ⟨eq,_,pre,post,first,cut,fixed,ready⟩
  · rw [same] at route; exact (other route.symm).elim
  · exact ⟨eq,pre,post,first,id,p,cut,fixed,fresh pre first ready,fresh xs id act,
      rfl,allowed,live,saved,bearer⟩

@[coder_level 3] theorem lost (s : State) (id : Nat) (gap : List Edit) (d : Demand)
    (pin : RequestPin.Pin) (pre : source s = some id)
    (ok : pin = none ∨ pin = some (.plan id)) (off : select (gap.foldl update s.auth) ≠ some id) :
    request s pin gap d = (gap.foldl update s.auth,
      some (⟨some (.plan id),true⟩,.refuse .unavailable)) := by
  simp only [request,pre,ite_eq_left ok,locked _ _ d off,Option.map_some]
  exact congrArg (Prod.mk _) (RequestPin.unavailable rfl ok rfl rfl (.inr (.inl ⟨id,rfl⟩)))

@[coder_level 2] theorem rotation (s : Store) (id : Nat) (p q : Pair) (scope : Option Bool)
    (now : Nat) (bad : Option Nat) (a : s.active = some id) (h : s.saved id = some (p,true))
    (due : bad = some p.access ∨ p.expires ≤ now + 300) :
    let r := token s id ⟨now,bad,.rotated q scope⟩
    r.1.saved id = some (q,scope.getD true) ∧
    (∀ j, j ≠ id → r.1.saved j = s.saved j) ∧ r.1.active = s.active ∧
    r.2 = (if scope = some false then none else some q.access) := by
  have no : ¬(bad ≠ some p.access ∧ now + 300 < p.expires) := by grind
  cases scope with
  | none => simp [token,a,h,no,put]; grind
  | some b => cases b <;> simp [token,a,h,no,put] <;> grind

-- Replay consumes the actual pin and post-mint store. The chat is fixed;
-- only the credential file may change between these open checks.
@[coder_level 2] def later (s : State) (post : Store) (edits : List Edit) : State :=
  {s with auth := edits.foldl update post}

@[coder_level 3] theorem replay (s : State) (gap changes gap' : List Edit) (a b : Demand)
    (u : RequestPin.State) (id : Nat) (t : Option Nat)
    (sent : (request s none gap a).2 = some (u,.dispatch (.plan id) t)) :
    let r := later s (request s none gap a).1 changes
    let live := gap'.foldl update r.auth
    let next := request r u.pin gap' b
    (select r.auth = none → next = (live,some (⟨u.pin,true⟩,.refuse .missing))) ∧
    (∀ j, select r.auth = some j → id ≠ j → next = (live,some (⟨u.pin,true⟩,.refuse .changed))) ∧
    (∀ v c k, next.2 = some (v,.dispatch c k) →
      c = .plan id ∧ v = u ∧ select live = some id ∧ select next.1 = some id) := by
  obtain ⟨i,_,route,_,_,_,same,_,rfl,_,_⟩ := dispatch _ _ _ _ _ _ _ sent
  cases same
  intro r live next
  have sel : source r = select r.auth := by simp [source,later,r,route]
  refine ⟨?_,?_,?_⟩
  · intro h
    simp [next,request,sel,h,live,RequestPin.step,RequestPin.check]
  · intro j h diff
    simp [next,request,sel,h,live,diff,RequestPin.step,RequestPin.check]
  · intro v c k hit
    obtain ⟨j,_,_,_,ok,now,rfl,_,rfl,_,post⟩ := dispatch r _ gap' b v c k hit
    simp only [reduceCtorEq,false_or,Option.some.injEq,RequestPin.Source.plan.injEq] at ok
    subst j
    exact ⟨rfl,rfl,now,post⟩

namespace Controls

@[coder_level 2] def start : State :=
  ⟨⟨none,fun _ => none⟩,⟨⟨0,.messages,4,true⟩,
    [.user 1,.privateReasoning,.call 7,.opaqueState,.result 7,.answer 2,.image],3,5,some 8⟩⟩

@[coder_level 1] def first : Sign :=
  ⟨1,false,[.unrelated,.wrongState,.code true true],⟨10,11,401⟩⟩

@[coder_level 1] def second : Sign :=
  ⟨2,true,[.code true true],⟨20,21,500⟩⟩

@[coder_level 2] def path : List Event :=
  [.switch true,.account (.login first),.switch false,.switch true]

@[coder_level 1] def due : Demand := ⟨101,none,.rotated ⟨12,13,800⟩ none⟩

@[coder_level 3] theorem dialogue :
    let a := advance start (.account (.login first))
    let t := path.foldl advance start
    (advance start (.switch true)).chat = start.chat ∧
    (advance a (.switch false)).chat = start.chat ∧
    update start.auth (.login {first with callbacks := [.code true false,.code true true]}) = start.auth ∧
    update start.auth (.login {first with callbacks := [.code false true]}) = start.auth ∧
    update a.auth (.login {second with replace := false}) = a.auth ∧
    select a.auth = some 1 ∧ t.chat.route = plan ∧ t.chat.epoch = 6 ∧
    t.chat.items = [.user 1,.call 7,.result 7,.answer 2,.image] ∧
    t.chat.calls = 3 ∧ t.chat.draft = some 8 ∧ (advance t (.switch true)).chat = t.chat := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- Compare cached 301s with exactly 300s and a rejected cached access.
-- The second request starts with the pin returned by the first successful check.
@[coder_level 4] theorem refresh :
    let t := path.foldl advance start
    let pinned : RequestPin.State := ⟨some (.plan 1),false⟩
    let cached := request t none [] {due with now := 100}
    let rotated := request {t with auth := cached.1} pinned.pin [] due
    let denied := request t pinned.pin [] {due with reply := .rotated ⟨12,13,800⟩ (some false)}
    cached = (t.auth,some (pinned,.dispatch (.plan 1) (some 10))) ∧
    rotated.2 = some (pinned,.dispatch (.plan 1) (some 12)) ∧
    rotated.1.saved 1 = some (⟨12,13,800⟩,true) ∧
    request t pinned.pin [] {due with now := 100,rejected := some 10} = rotated ∧
    denied.2 = some (⟨pinned.pin,true⟩,.refuse .unavailable) ∧
    denied.1.saved 1 = some (⟨12,13,800⟩,false) ∧ select denied.1 = none ∧
    (request t pinned.pin [] {due with reply := .terminal}).1.saved 1 = none ∧
    request t pinned.pin [] {due with reply := .transient} =
      (t.auth,some (⟨pinned.pin,true⟩,.refuse .unavailable)) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- Switch under subject 1, then explicitly adopt subject 2. A fresh call
-- differs from a retry. Logout does not fall back to the retained first grant.
@[coder_level 4] theorem replacement :
    let t := path.foldl advance start
    let r := advance t (.account (.renew 1 due))
    let b := advance r (.account (.login second))
    let out := advance b (.account .logout)
    let pin := some (RequestPin.Source.plan 1)
    select t.auth = some 1 ∧ select b.auth = some 2 ∧ b.chat = t.chat ∧
    request b pin [] due = (b.auth,some (⟨pin,true⟩,.refuse .changed)) ∧
    (request b none [] due).2 = some (⟨some (.plan 2),false⟩,.dispatch (.plan 2) (some 20)) ∧
    request r pin [.login second] due = (b.auth,some (⟨pin,true⟩,.refuse .unavailable)) ∧
    request b none [.logout] due = (out.auth,some (⟨some (.plan 2),true⟩,.refuse .unavailable)) ∧
    out.chat = t.chat ∧ out.auth.active = some 2 ∧ out.auth.saved 2 = none ∧
    out.auth.saved 1 = some (⟨12,13,800⟩,true) ∧ select out.auth = none ∧
    (request out none [] due).2 = some (⟨none,true⟩,.refuse .missing) ∧
    update out.auth (.login first) = out.auth ∧ token out.auth 1 due = (out.auth,none) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- A logout is not a generation check. Restoring the same subject before
-- the next lock can satisfy that check with a different grant.
@[coder_level 4] theorem restored :
    let t := path.foldl advance start
    let pin := some (RequestPin.Source.plan 1)
    let back := Edit.login {first with replace := true, grant := ⟨30,31,700⟩}
    (request t pin [.logout] due).2 = some (⟨pin,true⟩,.refuse .unavailable) ∧
    (request t pin [.logout,back] due).2 = some (⟨pin,false⟩,.dispatch (.plan 1) (some 30)) := by
  exact ⟨rfl,rfl⟩

end Controls
end Coder.System.KeyHistory
