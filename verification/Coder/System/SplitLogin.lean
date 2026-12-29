import Coder.System.KeyHistory

/-! One fixed issuer and consistent subject labels. Begin samples the active
registration (even after local logout), not plan eligibility. A matching
completion supplies the normalized callback trace and a well-formed grant
if the callback succeeds. Its plan bit is independent. Publication assumes a
successful locked reload/save. IDs are ghost names, not credentials. -/
namespace Coder.System.SplitLogin
open KeyHistory

@[coder_level 1] structure Snapshot where
  active : Option Nat
  replace : Bool
  deriving DecidableEq

@[coder_level 1] structure Answer where
  attempt : Nat
  subject : Nat
  callbacks : List Login.Callback
  grant : Pair
  plan : Bool

-- The answer cannot set the replacement flag.
@[coder_level 1] def sign (b : Snapshot) (a : Answer) : Sign :=
  ⟨a.subject,b.replace,a.callbacks,a.grant⟩

@[coder_level 2] def allowed (b : Snapshot) (a : Answer) : Bool :=
  accepted ⟨b.active,fun _ => none⟩ (sign b a)

@[coder_level 2] theorem sampled (s : Store) (b : Snapshot) (a : Answer)
    (same : b.active = s.active) : allowed b a = accepted s (sign b a) := by
  simp only [allowed,accepted,same]

@[coder_level 2] theorem guard (b : Snapshot) (a : Answer) (pre post : List Login.Callback)
    (c : Login.Callback) (trace : a.callbacks = pre ++ c :: post)
    (foreign : ∀ e ∈ pre, e = .unrelated ∨ e = .wrongState)
    (stop : Login.handle .waiting c ≠ .waiting) :
    allowed b a = true ↔ c = .code true true ∧
      (b.replace = true ∨ b.active = none ∨ b.active = some a.subject) :=
  guarded ⟨b.active,fun _ => none⟩ (sign b a) pre post c trace foreign stop

@[coder_level 1] inductive Slot where
  | fresh | pending (b : Snapshot) | spent
  deriving DecidableEq

@[coder_level 2] structure World where
  store : Store
  slot : Nat → Slot

@[coder_level 1] def init (s : Store) : World := ⟨s,fun _ => .fresh⟩

@[coder_level 1] inductive Action where
  | begin (id : Nat) (replace : Bool)
  | finish (id : Nat) (a : Answer)
  | logout
  | renew (subject : Nat) (d : Demand)

@[coder_level 1] inductive Outcome where
  | ignored | began | rejected | published (plan : Bool) | edited
  deriving DecidableEq

-- CLI login success through the plan check, not later configuration work.
@[coder_level 1] def cli : Outcome → Option Bool
  | .rejected => some false
  | .published p => some p
  | _ => none

@[coder_level 1] def putSlot (s : World) (i : Nat) (v : Slot) : World :=
  {s with slot := fun j => if j = i then v else s.slot j}

@[coder_level 1] def publish (current : Store) (a : Answer) : Store :=
  {put current a.subject (some (a.grant,a.plan)) with active := some a.subject}

-- A foreign completion cannot consume the intended attempt. A matched
-- terminal result consumes it, including a callback or subject rejection.
@[coder_level 2] def step (s : World) : Action → Outcome × World
  | .begin i replace =>
    if s.slot i = .fresh then (.began,putSlot s i (.pending ⟨s.store.active,replace⟩))
    else (.ignored,s)
  | .finish i a =>
    match s.slot i with
    | .pending b =>
      if a.attempt = i then
        let t := putSlot s i .spent
        if allowed b a then (.published a.plan,{t with store := publish s.store a})
        else (.rejected,t)
      else (.ignored,s)
    | _ => (.ignored,s)
  | .logout => (.edited,{s with store := update s.store .logout})
  | .renew id d => (.edited,{s with store := update s.store (.renew id d)})

@[coder_level 2] def run (s : World) (xs : List Action) := xs.foldl (fun t e => (step t e).2) s

variable {s : World} {i : Nat} {a : Answer} {b : Snapshot} {p : Bool}

@[coder_level 2] theorem matched :
    (step s (.finish i a)).1 = .published p ↔
    a.attempt = i ∧ a.plan = p ∧ ∃ snap, s.slot i = .pending snap ∧ allowed snap a = true := by
  cases h : s.slot i with
  | fresh | spent => simp [step,h]
  | pending snap =>
    by_cases right : a.attempt = i <;> cases ok : allowed snap a <;> simp [step,h,right,ok]

-- Other entries are from the publication pre-state, not the old snapshot.
@[coder_level 2] theorem frame (hit : (step s (.finish i a)).1 = .published p) :
    let t := (step s (.finish i a)).2
    t.store.active = some a.subject ∧ t.store.saved a.subject = some (a.grant,p) ∧
    (∀ j, j ≠ a.subject → t.store.saved j = s.store.saved j) ∧
    (∀ k, k ≠ i → t.slot k = s.slot k) ∧
    select t.store = (if p then some a.subject else none) ∧
    cli (step s (.finish i a)).1 = some p := by
  obtain ⟨right,rfl,snap,slot,yes⟩ := matched.mp hit
  simp only [step,slot,right,yes,↓reduceIte]
  refine ⟨rfl,by simp [publish,put],fun j h => ?_,fun k h => ?_,?_,rfl⟩
  · simp [publish,put,h]
  · simp [putSlot,h]
  · simp [publish,put,select]

-- No change to the original full-scope sequential rule if the active
-- subject agrees. Other entries may have changed in the meantime.
@[coder_level 2] theorem agrees (pending : s.slot i = .pending b) (right : a.attempt = i)
    (same : b.active = s.store.active) (plan : a.plan = true) :
    (step s (.finish i a)).2.store = update s.store (.login (sign b a)) := by
  simp only [step,pending,right,↓reduceIte,sampled s.store b a same,update]
  split <;> simp [publish,sign,plan,putSlot]

@[coder_level 2] theorem noScope (pending : s.slot i = .pending b) (right : a.attempt = i)
    (grant : allowed b a = true) (off : a.plan = false) :
    let r := step s (.finish i a)
    r.1 = .published false ∧ cli r.1 = some false ∧
    r.2.store.active = some a.subject ∧ r.2.store.saved a.subject = some (a.grant,false) ∧
    select r.2.store = none ∧ ∀ j d, token r.2.store j d = (r.2.store,none) := by
  intro r
  have hit : r.1 = .published false := matched.mpr ⟨right,off,b,pending,grant⟩
  obtain ⟨active,saved,_,_,none,exit⟩ := frame hit
  refine ⟨hit,exit,active,saved,none,fun j d => locked _ _ d ?_⟩
  rw [none]; simp

@[coder_level 2] theorem foreign (wrong : a.attempt ≠ i) :
    step s (.finish i a) = (.ignored,s) := by
  cases h : s.slot i <;> simp [step,h,wrong]

@[coder_level 2] theorem denied (pending : s.slot i = .pending b) (right : a.attempt = i)
    (bad : allowed b a = false) :
    step s (.finish i a) = (.rejected,putSlot s i .spent) ∧
    (step s (.finish i a)).2.store = s.store ∧ cli (step s (.finish i a)).1 = some false := by
  simp [step,pending,right,bad,putSlot,cli]

@[coder_level 2] theorem consumed (used : (step s (.finish i a)).1 ≠ .ignored) :
    a.attempt = i ∧ (∃ snap, s.slot i = .pending snap) ∧
    (step s (.finish i a)).2.slot i = .spent := by
  have right : a.attempt = i := Classical.byContradiction fun h => used (congrArg Prod.fst (foreign h))
  cases h : s.slot i with
  | fresh | spent => simp [step,h] at used
  | pending snap =>
    exact ⟨right,⟨snap,rfl⟩,by cases ok : allowed snap a <;> simp [step,h,right,ok,putSlot]⟩

-- No event reopens a retired name, including a later explicit replacement.
@[coder_level 2] theorem permanent (gone : s.slot i = .spent) (xs : List Action) :
    (run s xs).slot i = .spent := by
  induction xs generalizing s with
  | nil => exact gone
  | cons e xs ih =>
    apply ih
    cases e with
    | logout | renew => exact gone
    | begin j replace =>
      by_cases same : i = j
      · subst j; simp [step,gone]
      · simp only [step]; split <;> simp [putSlot,same,gone]
    | finish j r =>
      by_cases same : i = j
      · subst j; simp [step,gone]
      · cases h : s.slot j with
        | fresh | spent => exact (by simp [step,h,gone])
        | pending snap =>
          by_cases right : r.attempt = j <;> cases ok : allowed snap r <;>
            simp [step,h,right,ok,putSlot,same,gone]

@[coder_level 2] theorem once (used : (step s (.finish i a)).1 ≠ .ignored) (xs : List Action) :
    let t := run (step s (.finish i a)).2 xs
    (∀ replace, step t (.begin i replace) = (.ignored,t)) ∧
    (∀ r, step t (.finish i r) = (.ignored,t)) := by
  intro t
  have h : t.slot i = .spent := permanent (consumed used).2.2 xs
  simp [step,h]

-- An occupied name cannot be silently rebound, even with equal active labels.
@[coder_level 2] theorem pendingStep (e : Action) (hit : (step s e).2.slot i = .pending b) :
    s.slot i = .pending b ∨
    (e = .begin i b.replace ∧ s.slot i = .fresh ∧ b.active = s.store.active) := by
  cases e with
  | logout | renew => exact .inl hit
  | begin j replace =>
    by_cases same : i = j
    · subst j
      simp only [step] at hit
      split at hit
      · rename_i fresh
        simp [putSlot] at hit
        subst b; exact .inr ⟨rfl,fresh,rfl⟩
      · exact .inl hit
    · left
      simp only [step] at hit
      split at hit <;> simpa [putSlot,same] using hit
  | finish j r =>
    left
    by_cases used : (step s (.finish j r)).1 = .ignored
    · cases h : s.slot j with
      | fresh | spent => simpa [step,h] using hit
      | pending snap =>
        by_cases right : r.attempt = j
        · cases ok : allowed snap r <;> simp [step,h,right,ok] at used
        · rwa [foreign right] at hit
    · have ne : i ≠ j := by
        intro same
        subst j
        rw [(consumed used).2.2] at hit
        contradiction
      obtain ⟨right,⟨snap,h⟩,_⟩ := consumed used
      cases ok : allowed snap r <;> simpa [step,h,right,ok,putSlot,ne] using hit

@[coder_invariant, coder_level 2] def Waiting (s : World) (i : Nat) (b : Snapshot) : List Action → Prop
  | [] => s.slot i = .pending b
  | e :: xs => s.slot i = .pending b ∧ Waiting (step s e).2 i b xs

@[coder_level 2] theorem origin (s : World) (xs : List Action)
    (hit : (run s xs).slot i = .pending b) :
    Waiting s i b xs ∨ ∃ pre post, xs = pre ++ .begin i b.replace :: post ∧
      let atBegin := run s pre
      atBegin.slot i = .fresh ∧ b.active = atBegin.store.active ∧
      Waiting (step atBegin (.begin i b.replace)).2 i b post := by
  induction xs generalizing s with
  | nil => exact .inl hit
  | cons e xs ih =>
    rcases ih (step s e).2 hit with old | ⟨pre,post,eq,rest⟩
    · have prev : (step s e).2.slot i = .pending b := by
        cases xs with
        | nil => exact old
        | cons => exact old.1
      rcases pendingStep e prev with prior | ⟨rfl,fresh,active⟩
      · exact .inl ⟨prior,old⟩
      · exact .inr ⟨[],xs,rfl,fresh,active,old⟩
    · exact .inr ⟨e::pre,post,by rw [eq]; rfl,rest⟩

-- A published answer is justified at the earlier begin, not at the locked
-- reload. No continuously selected subject is required across the gap.
@[coder_level 2] theorem provenance (initial : Store) (xs : List Action)
    (hit : (step (run (init initial) xs) (.finish i a)).1 = .published p) :
    a.attempt = i ∧ a.plan = p ∧ ∃ pre post snap, xs = pre ++ .begin i snap.replace :: post ∧
      let atBegin := run (init initial) pre
      atBegin.slot i = .fresh ∧ snap.active = atBegin.store.active ∧
      accepted atBegin.store (sign snap a) = true ∧
      Waiting (step atBegin (.begin i snap.replace)).2 i snap post := by
  obtain ⟨right,scope,snap,slot,yes⟩ := matched.mp hit
  rcases origin (init initial) xs slot with old | ⟨pre,post,split,fresh,active,wait⟩
  · cases xs <;> simp [Waiting,init] at old
  · exact ⟨right,scope,pre,post,snap,split,fresh,active,(sampled _ _ _ active).symm.trans yes,wait⟩

-- A pending or spent ID cannot be begun a second time, even while its
-- first authorization is still in progress.
@[coder_level 2] theorem reserved (used : s.slot i ≠ .fresh) (xs : List Action) (replace : Bool) :
    let t := run s xs
    step t (.begin i replace) = (.ignored,t) := by
  induction xs generalizing s with
  | nil => simp [run,step,used]
  | cons e xs ih =>
    apply ih
    cases e with
    | logout | renew => exact used
    | begin j r =>
      simp only [step]; split
      · by_cases eq : i = j <;> simp [putSlot,eq,used] at *
      · exact used
    | finish j a =>
      cases h : s.slot j with
      | fresh | spent => simp [step,h,used]
      | pending snap =>
        by_cases right : a.attempt = j <;> cases ok : allowed snap a <;>
          simp [step,h,right,ok,putSlot,used] <;> split <;> simp [used]

@[coder_level 2] theorem beginOnce {replace : Bool} (began : (step s (.begin i replace)).1 = .began)
    (xs : List Action) :
    let t := (step s (.begin i replace)).2
    s.slot i = .fresh ∧ t.slot i = .pending ⟨s.store.active,replace⟩ ∧ t.store = s.store ∧
    ∀ r, step (run t xs) (.begin i r) = (.ignored,run t xs) := by
  intro t
  have fresh : s.slot i = .fresh := by
    by_cases yes : s.slot i = .fresh
    · exact yes
    · simp [step,yes] at began
  have pending : t.slot i = .pending ⟨s.store.active,replace⟩ := by simp [t,step,fresh,putSlot]
  exact ⟨fresh,pending,by simp [t,step,fresh,putSlot],reserved (by rw [pending]; simp) xs⟩

-- The original atomic no-gain theorem suffices for both non-login edits.
-- A gain here identifies a real split publication, not necessarily a login
-- that would be accepted against the publication pre-state.
@[coder_level 2] theorem gain (e : Action) (id : Nat) (old : select s.store ≠ some id)
    (now : select (step s e).2.store = some id) :
    ∃ i a, e = .finish i a ∧ (step s e).1 = .published true ∧ a.subject = id := by
  cases e with
  | logout => exact (old ((no_gain s.store .logout id now).resolve_right (by simp))).elim
  | renew j d => exact (old ((no_gain s.store (.renew j d) id now).resolve_right (by simp))).elim
  | begin i r =>
    have eq : (step s (.begin i r)).2.store = s.store := by simp only [step]; split <;> rfl
    rw [eq] at now; contradiction
  | finish i a =>
    have hit : (step s (.finish i a)).1 = .published a.plan := by
      cases h : s.slot i with
      | fresh | spent => simp [step,h,old] at now
      | pending b =>
        by_cases right : a.attempt = i
        · cases ok : allowed b a with
          | false => simp [step,h,right,ok,putSlot,old] at now
          | true => exact matched.mpr ⟨right,rfl,b,h,ok⟩
        · rw [foreign right] at now; exact (old now).elim
    have eq := (frame hit).2.2.2.2.1.symm.trans now
    split at eq
    · rename_i on
      exact ⟨i,a,rfl,hit.trans (congrArg Outcome.published on),Option.some.inj eq⟩
    · cases eq

-- The same ordinary result over the same final store is admitted only in
-- the first order. The second has sampled the changed account already.
@[coder_level 2] theorem order (early late : World) (a : Answer) (other : Nat)
    (diff : other ≠ a.subject) (same : early.store = late.store)
    (active : late.store.active = some other)
    (old : early.slot a.attempt = .pending ⟨some a.subject,false⟩)
    (new : late.slot a.attempt = .pending ⟨some other,false⟩)
    (ok : Login.saved (a.callbacks.foldl Login.handle .waiting) = true) :
    let first := step early (.finish a.attempt a)
    let second := step late (.finish a.attempt a)
    first.1 = .published a.plan ∧ first.2.store.active = some a.subject ∧
    second.1 = .rejected ∧ second.2.store = early.store ∧
    (update early.store (.login (sign ⟨some a.subject,false⟩ a))).active ≠ first.2.store.active := by
  intro first second
  have yes : first.1 = .published a.plan :=
    matched.mpr ⟨rfl,rfl,_,old,by simp [allowed,accepted,sign,ok]⟩
  have no := denied new (a := a) rfl (by simp [allowed,accepted,sign,diff])
  have sel := (frame yes).1
  refine ⟨yes,sel,congrArg Prod.fst no.1,no.2.1.trans same.symm,?_⟩
  rw [sel,same]
  simp [update,accepted,sign,active,diff]

namespace Controls

-- Baseline A already has a selectable registration. The pending result
-- differs from its old grant so preservation cannot pass by coincidence.
@[coder_level 2] def initial := init (update KeyHistory.Controls.start.auth (.login KeyHistory.Controls.first))
@[coder_level 1] def returning : Answer := ⟨7,1,[.wrongState,.code true true],⟨30,31,800⟩,true⟩
@[coder_level 1] def change : Answer := ⟨8,2,[.code true true],KeyHistory.Controls.second.grant,true⟩
@[coder_level 1] def replacement : List Action := [.begin 8 true,.finish 8 change]
@[coder_level 1] def rotate : Action := .renew 2 ⟨100,some 20,.rotated ⟨22,23,900⟩ none⟩

-- The overlapped execution has a different active subject from BOTH
-- serial orders of the original atomic logins.
@[coder_level 3] theorem overlap :
    let early := run initial (.begin 7 false :: replacement)
    let late := run initial (replacement ++ [.begin 7 false])
    let hit := step early (.finish 7 returning)
    let miss := step late (.finish 7 returning)
    let x := sign ⟨some 1,false⟩ returning
    let y := sign ⟨some 1,true⟩ change
    early.store = late.store ∧ select early.store = some 2 ∧
    hit.1 = .published true ∧ select hit.2.store = some 1 ∧
    hit.2.store.saved 2 = some (change.grant,true) ∧
    miss.1 = .rejected ∧ miss.2.store = early.store ∧
    select (update (update initial.store (.login x)) (.login y)) = some 2 ∧
    select (update (update initial.store (.login y)) (.login x)) = some 2 := by
  intro early late hit miss x y
  obtain ⟨yes,_,no,saved,_⟩ := order early late returning 2 (by decide) rfl rfl rfl rfl rfl
  exact ⟨rfl,rfl,yes,rfl,rfl,no,saved,rfl,rfl⟩

-- The intervening B rotation and logout are real KeyHistory edits.
-- Keep B cleared, even though A's pending operation predates both writes.
@[coder_level 3] theorem delayed :
    let waiting := run initial (.begin 7 false :: replacement)
    let rotated := (step waiting rotate).2
    let out := (step rotated .logout).2
    let later := (step out (.begin 9 false)).2
    let stale := step later (.finish 9 {returning with attempt := 9})
    let done := step stale.2 (.finish 7 returning)
    rotated.store.saved 2 = some (⟨22,23,900⟩,true) ∧ select rotated.store = some 2 ∧
    (step rotated (.finish 7 returning)).2.store.saved 2 = some (⟨22,23,900⟩,true) ∧
    out.store.active = some 2 ∧ select out.store = none ∧ out.store.saved 2 = none ∧
    out.store.saved 1 = some (KeyHistory.Controls.first.grant,true) ∧
    later.slot 9 = .pending ⟨some 2,false⟩ ∧ stale.1 = .rejected ∧
    stale.2.slot 9 = .spent ∧ stale.2.store = out.store ∧
    done.1 = .published true ∧ select done.2.store = some 1 ∧
    done.2.store.saved 1 = some (returning.grant,true) ∧ done.2.store.saved 2 = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- Identical CLI failure flags, different durable states. A mismatched ID
-- does not consume the attempt; a failed nonce does, despite a later code.
@[coder_level 3] theorem failure :
    let s := (step initial (.begin 8 true)).2
    let bad := step s (.finish 8 {change with callbacks := [.code true false,.code true true]})
    let off := step s (.finish 8 {change with plan := false})
    step s (.finish 8 returning) = (.ignored,s) ∧ step s (.begin 8 false) = (.ignored,s) ∧
    cli bad.1 = some false ∧ cli off.1 = some false ∧
    bad.1 = .rejected ∧ bad.2.store = initial.store ∧ select bad.2.store = some 1 ∧
    off.1 = .published false ∧ off.2.store.active = some 2 ∧ select off.2.store = none ∧
    off.2.store.saved 2 = some (change.grant,false) ∧
    off.2.store.saved 1 = initial.store.saved 1 ∧
    step bad.2 (.finish 8 change) = (.ignored,bad.2) ∧
    step off.2 (.begin 8 true) = (.ignored,off.2) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Controls
end Coder.System.SplitLogin
