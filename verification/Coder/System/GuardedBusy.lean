import Coder.System.BusyGoal

/-! Proposed objective-incarnation check on the serialized BusyGoal adapter.
The delayed sample and current revision must be trustworthy. No protocol for
persisting or acquiring those values is implied by these ghost histories. -/
namespace Coder.System.GuardedBusy
open BusyGoal Lifecycle AccountedGoal

-- Do not compare status, turn, usage, or the latest panel publication.
@[coder_level 1] def target (l : Lifecycle.State) : Nat × Option Nat :=
  (l.revision,l.goal.map Goal.State.objective)

@[coder_level 2] def agrees (d : Intent) (l : Lifecycle.State) : Bool :=
  d.seen.goal.isSome && decide (target l =
    (d.seen.revision,d.seen.goal.map Goal.State.objective))

@[coder_level 2] theorem same (d : Intent) (l : Lifecycle.State) :
    agrees d l ↔ d.seen.goal.isSome ∧ l.revision = d.seen.revision ∧
      l.goal.map Goal.State.objective = d.seen.goal.map Goal.State.objective := by
  simp [agrees,target]

@[coder_level 1] theorem settlement (l : Lifecycle.State) (r : Reply Session.Receipt) :
    target (receive decode l r).2 = target l := by
  simp only [receive]; split
  · cases h : l.goal with
    | none => simp [target,h]
    | some g => simp [target,h,Goal.settle]; split <;> rfl
  · rfl

@[coder_level 1] theorem parking (l : Lifecycle.State) (limited : Bool) :
    target (park l limited).2 = target l := by
  simp only [park]; split
  · rfl
  · cases h : l.goal with
    | none => simp [target,h]
    | some g =>
      simp [target,h,Goal.reopen]
      repeat' split
      all_goals rfl

@[coder_level 1] theorem pausing (l : Lifecycle.State) (x : Checks) :
    target (command l .pause x).2 = target l := by
  cases h : l.goal <;> simp only [command,h,inFlight,store]
  all_goals repeat' split
  all_goals simp [target,h]

@[coder_level 1] def editable (g : Goal.State) : Bool :=
  g.status == .paused || g.status == .usageLimited

-- The only delivery override is fresh, idle, occupied and mismatched.
-- Failed acquisition still receives the original unavailable handling.
@[coder_level 3] def mismatch (s : Frame) : Bool :=
  !s.ui.busy && s.ui.delayed.any (fun d => !agrees d s.book.localState)

@[coder_level 3] def route (s : Frame) (e : Action) : Cut :=
  match e with
  | .deliver true x =>
    if mismatch s then ⟨.rejected,{s.ui with delayed := none},none⟩
    else BusyGoal.route s (.deliver true x)
  | .peerEdit f t x =>
    if s.ui.busy || !s.ui.delayed.isSome || !s.book.localState.goal.any editable then
      ⟨.outside,s.ui,none⟩
    else if f then submit s s.ui (.edit (some t)) x none
    else ⟨.unavailable,s.ui,none⟩
  | _ => BusyGoal.route s e

@[coder_level 3] def step (s : Frame) (e : Action) : Frame :=
  let c := route s e
  ⟨match c.proposal with | none => s.book | some a => advance s.book a,c.panel⟩

@[coder_level 2] def run (s : Frame) (xs : List Action) : Frame := xs.foldl step s

@[coder_level 3] theorem reuse (s : Frame) (e : Action)
    (base : route s e = BusyGoal.route s e) : step s e = BusyGoal.step s e := by
  simp only [step,BusyGoal.step,base]
  cases (BusyGoal.route s e).proposal <;> rfl

@[coder_level 3] theorem busy (s : Frame) (e : Action) (h : s.ui.busy = true) :
    route s e = BusyGoal.route s e ∧ step s e = BusyGoal.step s e := by
  suffices base : route s e = BusyGoal.route s e from ⟨base,reuse s e base⟩
  cases e with
  | deliver f x => cases f <;> simp [route,mismatch,h]
  | peerEdit _ _ _ => simp [route,BusyGoal.route,h]
  | _ => rfl

-- Guard success is permission to submit, not a guarantee of a saved verdict.
@[coder_level 3] theorem deliver_iff (s : Frame) (f : Bool) (x : Checks) (a : Proposal) :
    (route s (.deliver f x)).proposal = some a ↔
      s.ui.busy = false ∧ f = true ∧ ∃ d, s.ui.delayed = some d ∧
        agrees d s.book.localState ∧ a = ⟨none,.command d.verb.cmd x⟩ := by
  cases h : s.ui.delayed with
  | none => cases f <;> cases b : s.ui.busy <;> simp [route,mismatch,BusyGoal.route,b,h]
  | some d =>
    cases f <;> cases b : s.ui.busy <;> cases g : agrees d s.book.localState <;>
      simp [route,mismatch,BusyGoal.route,b,h,g,submit,post]
    exact eq_comm

@[coder_level 3] theorem refused (s : Frame) (d : Intent) (x : Checks)
    (idle : s.ui.busy = false) (mail : s.ui.delayed = some d)
    (changed : agrees d s.book.localState = false) :
    let e := Action.deliver true x
    (route s e).notice = .rejected ∧ (route s e).proposal = none ∧
      step s e = {s with ui := {s.ui with delayed := none}} := by
  simp [step,route,mismatch,idle,mail,changed]

@[coder_level 3] theorem current (s : Frame) (d : Intent) (x : Checks)
    (idle : s.ui.busy = false) (mail : s.ui.delayed = some d)
    (good : agrees d s.book.localState) :
    let a : Proposal := ⟨none,.command d.verb.cmd x⟩
    (route s (.deliver true x)).notice = .owner (result s.book a) ∧
    (step s (.deliver true x)).book = advance s.book a ∧
    (step s (.deliver true x)).ui.delayed = none := by
  have base : route s (.deliver true x) = BusyGoal.route s (.deliver true x) := by
    simp [route,mismatch,mail,good]
  rw [reuse _ _ base,base]
  have h := BusyGoal.fresh s d x idle mail
  exact ⟨h.1,h.2.1,h.2.2.1⟩

@[coder_level 3] theorem unavailable (s : Frame) (d : Intent) (x : Checks)
    (idle : s.ui.busy = false) (mail : s.ui.delayed = some d) :
    (route s (.deliver false x)).notice = .unavailable ∧
    (step s (.deliver false x)).book = s.book ∧
    (step s (.deliver false x)).ui.delayed = none := by
  rw [reuse s (.deliver false x) rfl]
  exact (BusyGoal.fresh s d x idle mail).2.2.2

@[coder_level 3] theorem simulate (i : Nat) (s : Frame) (e : Action) :
    match (route s e).proposal with
    | none => (step s e).book = s.book
    | some a => ∃ v, (route s e).notice = .owner v ∧
        (AccountedGoal.system i).step s.book (a,v) (step s e).book := by
  by_cases base : route s e = BusyGoal.route s e
  · rw [reuse s e base,base]; exact BusyGoal.simulate i s e
  cases e with
  | deliver f x =>
    cases f with
    | false => exact False.elim (base rfl)
    | true =>
      cases h : mismatch s with
      | false => exact False.elim (base (by simp [route,h]))
      | true => simp [step,route,h]
  | peerEdit f t x =>
    cases h : (s.ui.busy || !s.ui.delayed.isSome || !s.book.localState.goal.any editable) <;>
      cases f <;> simp only [step,route,h,Bool.false_eq_true,↓reduceIte,submit,post]
    all_goals first | rfl | exact ⟨_,rfl,rfl,rfl⟩
  | _ => exact False.elim (base rfl)

@[coder_level 3] def proposals (s : Frame) : List Action → List Proposal
  | [] => []
  | a :: xs => (route s a).proposal.toList ++ proposals (step s a) xs

@[coder_level 3] theorem project (s : Frame) (xs : List Action) :
    (run s xs).book = (proposals s xs).foldl advance s.book := by
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih =>
    change (run (step s e) xs).book = _
    rw [ih,proposals,List.foldl_append]
    congr 1
    simp only [step]
    cases (route s e).proposal <;> rfl

@[coder_level 3] theorem history (s : Frame) (xs : List Action) (i : Nat)
    (ok : AccountedGoal.Valid i s.book) :
    let t := (run s xs).book
    let es := events s.book (proposals s xs)
    let rs := replies decode s.book.localState es
    AccountedGoal.Valid i t ∧ Advances s.book.localState t.localState ∧
      t.localState = Lifecycle.run decode s.book.localState es ∧
      (rs.map Reply.key).Nodup ∧ (∀ r ∈ rs, r.key.owner = i) ∧
      t.meter.bill = (rs.map fun r => r.payload.call).foldl Accounting.record s.book.meter.bill := by
  intro t es rs
  have h := AccountedGoal.history ok (proposals s xs)
  unfold t
  rw [project]
  exact ⟨h.1,h.2.1,(AccountedGoal.project ok _).1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩

-- Every peer attempt (even an inadmissible one) preserves the panel and
-- lifetime meter. A saved edit changes exactly objective and revision.
@[coder_level 3] theorem peer (s : Frame) (f : Bool) (t : Text) (x : Checks) :
    let e := Action.peerEdit f t x
    let u := step s e
    let l := s.book.localState
    u.ui = s.ui ∧ u.book.meter = s.book.meter ∧
    (if (route s e).notice = .owner .saved then
      ∃ g, l.goal = some g ∧ editable g ∧ u.book.localState =
        {l with goal := some {g with objective := t.label},revision := l.revision + 1}
     else u.book = s.book) := by
  intro e u l
  unfold u e l
  cases gate : (s.ui.busy || !s.ui.delayed.isSome || !s.book.localState.goal.any editable) with
  | true => simp only [step,route,gate,↓reduceIte]; simp
  | false =>
    simp only [step,route,gate,Bool.false_eq_true,↓reduceIte]
    simp at gate
    cases old : s.book.localState.goal with
    | none => simp [old] at gate
    | some g =>
      have can : editable g := by simpa [old] using gate.2
      have ne : g.status ≠ .complete := by
        intro h
        simp [editable,h] at can
      have eq : {s.ui with busy := false} = s.ui := by rw [← gate.1.1]
      cases f with
      | false => simp
      | true =>
        cases free : s.book.localState.pending <;> cases valid : t.ok <;> cases save : x.persist <;>
          simp [submit,post,advance,result,authorize,Lifecycle.next,Lifecycle.apply,command,
            free,inFlight,old,ne,valid,store,save,impact,Lifetime.step,can,eq]

@[coder_level 3] theorem peer_totals (s : Frame) (f : Bool) (t : Text) (x : Checks) :
    let u := step s (.peerEdit f t x)
    u.book.meter = s.book.meter ∧ used u.book.localState = used s.book.localState ∧
      u.book.localState.goal.map Goal.State.budget = s.book.localState.goal.map Goal.State.budget := by
  have h := peer s f t x
  refine ⟨h.2.1,?_⟩
  have effect := h.2.2
  split at effect
  · obtain ⟨g,old,_,eq⟩ := effect
    simp [eq,used,old]
  · simp [effect]

@[coder_level 3] theorem peer_save (s : Frame) (d : Intent) (g : Goal.State)
    (idle : s.ui.busy = false) (mail : s.ui.delayed = some d)
    (free : s.book.localState.pending = false) (old : s.book.localState.goal = some g)
    (can : g.status = .paused ∨ g.status = .usageLimited) (t : Text) (x : Checks) :
    (route s (.peerEdit true t x)).notice = .owner .saved ↔ t.ok ∧ x.persist := by
  rcases can with h | h <;> cases v : t.ok <;> cases p : x.persist <;>
    simp [route,idle,mail,old,editable,h,submit,post,result,authorize,Lifecycle.apply,command,
      free,v,store,p]

@[coder_level 3] theorem sound (s : Frame) (i : Nat) (ok : Sound i s) (e : Action) :
    Sound i (step s e) := by
  by_cases base : route s e = BusyGoal.route s e
  · rw [reuse _ _ base]; exact BusyGoal.preserve s i ok e
  cases e with
  | deliver f x =>
    cases f with
    | false => exact False.elim (base rfl)
    | true =>
      cases h : mismatch s with
      | false => exact False.elim (base (by simp [route,h]))
      | true => simpa [Sound,step,route,h] using ok
  | peerEdit f t x =>
    refine ⟨(history s [.peerEdit f t x] i ok.1).1,?_⟩
    have h := peer s f t x
    rw [h.1]
    have effect := h.2.2
    split at effect
    · obtain ⟨g,old,_,eq⟩ := effect
      simpa [eq,active,old] using ok.2
    · rw [effect]; exact ok.2
  | _ => exact False.elim (base rfl)

-- A delayed capture can be older than the record already at enqueue time.
-- Bounds, not equality, survive a publication or an intervening peer edit.
@[coder_invariant, coder_level 3] def Dated (i : Nat) (s : Frame) : Prop :=
  Sound i s ∧ s.ui.sample.revision ≤ s.book.localState.revision ∧
    ∀ d, s.ui.delayed = some d → d.seen.revision ≤ s.book.localState.revision

@[coder_level 1] theorem capture (p : Panel) (a : Input) (d : Intent)
    (mail : (screen p a).2.delayed = some d) : p.delayed = some d ∨ d.seen = p.sample := by
  cases b : p.busy <;> cases a <;> simp [screen,b] at mail <;> try exact .inl mail
  repeat' split at mail
  all_goals first | exact .inl mail | simp at mail; subst d; exact .inr rfl

@[coder_level 3] theorem sources (s : Frame) (e : Action) :
    let p := (step s e).ui
    (p.sample = s.ui.sample ∨ p.sample = snapshot s) ∧
    (∀ d, p.delayed = some d → s.ui.delayed = some d ∨ d.seen = s.ui.sample) := by
  cases e with
  | input a => exact ⟨.inl (screen_sample _ _),capture _ a⟩
  | peerEdit f t x =>
    rw [(peer s f t x).1]
    exact ⟨.inl rfl,fun _ h => .inl h⟩
  | publish => exact ⟨.inr rfl,fun _ h => .inl h⟩
  | deliver f x =>
    cases b : s.ui.busy <;> cases m : s.ui.delayed <;> cases f <;>
      simp [step,route,mismatch,BusyGoal.route,b,m,submit,post]
    all_goals split <;> simp
  | _ =>
    simp only [step,route,BusyGoal.route,submit,post]
    all_goals repeat' split
    all_goals exact ⟨.inl rfl,fun _ h => .inl h⟩

@[coder_level 3] theorem preserve (s : Frame) (i : Nat) (ok : Dated i s) (e : Action) :
    Dated i (step s e) := by
  have more : s.book.localState.revision ≤ (step s e).book.localState.revision :=
    (history s [e] i ok.1.1).2.1.2.1
  obtain ⟨sample,mail⟩ := sources s e
  refine ⟨sound s i ok.1 e,?_,?_⟩
  · rcases sample with same | new
    · rw [same]; exact Nat.le_trans ok.2.1 more
    · rw [new]; exact more
  · intro d h
    rcases mail d h with old | seen
    · exact Nat.le_trans (ok.2.2 d old) more
    · rw [seen]; exact Nat.le_trans ok.2.1 more

@[coder_level 3] theorem reachable (i : Nat) (xs : List Action) :
    Dated i (run (BusyGoal.start i) xs) := by
  have all : ∀ (ys : List Action) (s : Frame), Dated i s → Dated i (run s ys) := by
    intro ys
    induction ys with
    | nil => exact fun _ h => h
    | cons e ys ih => exact fun s h => ih _ (preserve s i h e)
  exact all xs _ ⟨(BusyGoal.reachable i []).1,Nat.le_refl _,by simp [BusyGoal.start]⟩

@[coder_level 1] theorem issuing (l : Lifecycle.State) (b : Bool) :
    target (send l b).2 = target l := by
  cases h : l.goal <;> simp only [send,h]
  all_goals repeat' split
  all_goals simp [target,h]

-- Count actual peer saves, not proposed commands or text inequality.
@[coder_level 2] def change (s : Frame) : Action → Nat
  | .peerEdit f t x => if (route s (.peerEdit f t x)).notice = .owner .saved then 1 else 0
  | _ => 0

@[coder_level 3] def edits (s : Frame) : List Action → Nat
  | [] => 0
  | e :: xs => change s e + edits (step s e) xs

-- The interval ends at the first idle delivery attempt (successful or not).
-- Busy delivery attempts may occur arbitrarily often inside the interval.
@[coder_invariant, coder_level 3] def Unconsumed (s : Frame) : List Action → Prop
  | [] => True
  | e :: xs => (∀ f x, e = .deliver f x → s.ui.busy) ∧ Unconsumed (step s e) xs

-- While occupied, fresh direct commands cannot slip past the delayed command.
-- Driver boundaries including settlement and parking do not revise it.
@[coder_level 3] theorem occupied (s : Frame) (d : Intent) (e : Action)
    (mail : s.ui.delayed = some d) (other : ∀ f x, e = .deliver f x → s.ui.busy) :
    let u := step s e
    u.ui.delayed = some d ∧ (s.ui.busy = false → u.ui.busy = false) ∧
    u.book.localState.revision = s.book.localState.revision + change s e ∧
    (change s e = 0 → target u.book.localState = target s.book.localState) := by
  cases e with
  | deliver f x =>
    have b := other f x rfl
    rw [(busy s (.deliver f x) b).2,(busy_delivery s b f x .inspect none).1]
    exact ⟨mail,id,rfl,fun _ => rfl⟩
  | input a =>
    exact ⟨retained _ _ _ mail,fun h => (screen_busy s.ui a).trans h,rfl,fun _ => rfl⟩
  | publish => exact ⟨mail,id,rfl,fun _ => rfl⟩
  | locked f c x cap => simp [step,route,BusyGoal.route,mail,change]
  | peerEdit f t x =>
    have h := peer s f t x
    have effect := h.2.2
    simp only [h.1,mail,change]
    split at effect
    · next saved =>
      obtain ⟨_,_,_,eq⟩ := effect
      simp [eq,saved]
    · next notSaved => simp [notSaved,effect]
  | issue b cap =>
    simp only [step,route,BusyGoal.route,post,change]
    split
    · have h := issuing s.book.localState (b && allowed s.book.meter cap)
      exact ⟨mail,id,congrArg Prod.fst h,fun _ => h⟩
    · exact ⟨mail,id,rfl,fun _ => rfl⟩
  | reply r =>
    simp only [step,route,BusyGoal.route,post,change]
    split
    · have h := settlement s.book.localState r
      exact ⟨mail,id,congrArg Prod.fst h,fun _ => h⟩
    · exact ⟨mail,id,rfl,fun _ => rfl⟩
  | stop b =>
    simp only [step,route,BusyGoal.route,post,change]
    split
    · have h := parking s.book.localState b
      exact ⟨mail,fun _ => rfl,congrArg Prod.fst h,fun _ => h⟩
    · exact ⟨mail,id,rfl,fun _ => rfl⟩

@[coder_level 3] theorem interval (s : Frame) (d : Intent) (xs : List Action)
    (mail : s.ui.delayed = some d) (before : Unconsumed s xs) :
    let u := run s xs
    u.ui.delayed = some d ∧ (s.ui.busy = false → u.ui.busy = false) ∧
    u.book.localState.revision = s.book.localState.revision + edits s xs ∧
    (edits s xs = 0 → target u.book.localState = target s.book.localState) := by
  induction xs generalizing s with
  | nil => exact ⟨mail,id,rfl,fun _ => rfl⟩
  | cons e xs ih =>
    rw [Unconsumed] at before
    obtain ⟨head,tail⟩ := before
    obtain ⟨carried,idle,one,frame⟩ := occupied s d e mail head
    obtain ⟨final,stay,total,stable⟩ := ih (step s e) carried tail
    refine ⟨final,fun h => stay (idle h),?_,?_⟩
    · change (run (step s e) xs).book.localState.revision = _
      rw [total,one,edits,Nat.add_assoc]
    · intro zero
      rw [edits] at zero
      exact (stable (by omega)).trans (frame (by omega))

@[coder_level 3] theorem edited_idle (s : Frame) (d : Intent) (xs : List Action)
    (mail : s.ui.delayed = some d) (before : Unconsumed s xs) (changed : 0 < edits s xs) :
    (run s xs).ui.busy = false := by
  induction xs generalizing s with
  | nil => simp [edits] at changed
  | cons e xs ih =>
    rw [Unconsumed] at before
    rw [edits] at changed
    obtain ⟨held,stay,_,_⟩ := occupied s d e mail before.1
    cases b : s.ui.busy with
    | false => exact (interval (step s e) d xs held before.2).2.1 (stay b)
    | true =>
      have zero : change s e = 0 := by cases e <;> simp [change,route,b]
      exact ih (step s e) held before.2 (by omega)

-- This iff is about submission. The existing command kernel can still
-- return ended, saveFailed, etc. The agreement is with the ORIGINAL sample.
@[coder_level 3] theorem eligible (i : Nat) (s : Frame) (ok : Dated i s)
    (d : Intent) (xs : List Action) (mail : s.ui.delayed = some d)
    (before : Unconsumed s xs) (f : Bool) (x : Checks) :
    let u := run s xs
    let a : Proposal := ⟨none,.command d.verb.cmd x⟩
    (route u (.deliver f x)).proposal = some a ↔
      u.ui.busy = false ∧ f = true ∧ agrees d s.book.localState ∧ edits s xs = 0 := by
  intro u a
  obtain ⟨held,_,total,stable⟩ := interval s d xs mail before
  have iff : agrees d u.book.localState ↔ agrees d s.book.localState ∧ edits s xs = 0 := by
    constructor
    · intro good
      have bound := ok.2.2 d mail
      have eq := ((same d _).mp good).2.1
      change u.book.localState.revision = _ at total
      have zero : edits s xs = 0 := by omega
      exact ⟨by unfold agrees at good ⊢; rw [← stable zero]; exact good,zero⟩
    · rintro ⟨good,zero⟩
      unfold agrees at good ⊢
      unfold u
      rw [stable zero]
      exact good
  change u.ui.delayed = some d at held
  rw [deliver_iff]
  simp [held,iff,a]

@[coder_level 3] theorem no_retarget (s : Frame) (f : Bool) (x : Checks) (a : Proposal)
    (posted : (route s (.deliver f x)).proposal = some a) :
    s.ui.busy = false ∧ f = true ∧ ∃ d old now, s.ui.delayed = some d ∧
      d.seen.goal = some old ∧ s.book.localState.goal = some now ∧
      d.seen.revision = s.book.localState.revision ∧ old.objective = now.objective ∧
      a = ⟨none,.command d.verb.cmd x⟩ := by
  obtain ⟨idle,fresh,d,mail,good,eq⟩ := (deliver_iff s f x a).mp posted
  obtain ⟨live,rev,obj⟩ := (same d _).mp good
  cases h : d.seen.goal with
  | none => simp [h] at live
  | some old =>
    cases k : s.book.localState.goal with
    | none => simp [h,k] at obj
    | some now =>
      simp [h,k] at obj
      exact ⟨idle,fresh,d,old,now,mail,h,rfl,rev.symm,obj.symm,eq⟩

-- Quantify over arbitrary reachable prefixes and arbitrary subsequent words
-- up to idle delivery. Even a text-preserving edit invalidates it.
@[coder_level 3] theorem stale (i : Nat) (prior xs : List Action) (d : Intent)
    (mail : (run (BusyGoal.start i) prior).ui.delayed = some d)
    (before : Unconsumed (run (BusyGoal.start i) prior) xs)
    (changed : 0 < edits (run (BusyGoal.start i) prior) xs) (x : Checks) :
    let s := run (BusyGoal.start i) prior
    let u := run s xs
    let e := Action.deliver true x
    (route u e).notice = .rejected ∧ (route u e).proposal = none ∧
    step u e = {u with ui := {u.ui with delayed := none}} ∧
    ∀ later, proposals u (e :: later) = proposals {u with ui := {u.ui with delayed := none}} later := by
  intro s u e
  have ok := reachable i prior
  have idle := edited_idle s d xs mail before changed
  obtain ⟨held,_,total,_⟩ := interval s d xs mail before
  have bound := ok.2.2 d mail
  have bad : agrees d u.book.localState = false := by
    cases good : agrees d u.book.localState with
    | false => rfl
    | true =>
      have eq := ((same _ _).mp good).2.1
      change u.book.localState.revision = s.book.localState.revision + edits s xs at total
      change d.seen.revision ≤ s.book.localState.revision at bound
      change 0 < edits s xs at changed
      omega
  obtain ⟨reject,nop,consume⟩ := refused u d x idle held bad
  refine ⟨reject,nop,consume,fun later => ?_⟩
  unfold e
  rw [proposals,nop,consume]
  rfl

-- Positive commands under default successful checks. The guard does not
-- manufacture a save: use the old command kernel at the current cut.
@[coder_level 3] theorem clear (s : Frame) (i : Nat) (ok : Sound i s)
    (idle : s.ui.busy = false) (seen : Sample) (mail : s.ui.delayed = some ⟨.clear,seen⟩)
    (good : agrees ⟨.clear,seen⟩ s.book.localState) :
    let e := Action.deliver true {}
    let u := step s e
    (route s e).notice = .owner .saved ∧ u.ui.delayed = none ∧
      u.book.localState.goal = none ∧ u.book.localState.revision = s.book.localState.revision + 1 ∧
      u.book.meter.bill = s.book.meter.bill ∧
      u.book.meter.retired = s.book.meter.retired + used s.book.localState := by
  intro e u
  have base : route s e = BusyGoal.route s e := by simp [e,route,mismatch,mail,good]
  have h := BusyGoal.clear_target s i ok idle seen mail
  have consumed := (current s ⟨.clear,seen⟩ {} idle mail good).2.2
  refine ⟨base ▸ ?_,consumed,?_⟩
  · exact h.1
  · unfold u
    rw [reuse _ _ base]
    exact h.2

@[coder_level 3] theorem pause (s : Frame) (i : Nat) (ok : Sound i s)
    (idle : s.ui.busy = false) (seen : Sample) (mail : s.ui.delayed = some ⟨.pause,seen⟩)
    (good : agrees ⟨.pause,seen⟩ s.book.localState) (g : Goal.State)
    (old : s.book.localState.goal = some g) (can : g.status ≠ .complete ∧ g.status ≠ .budgetLimited) :
    let e := Action.deliver true {}
    let u := step s e
    (route s e).notice = .owner .saved ∧ u.ui.delayed = none ∧
    u.book.localState = {s.book.localState with goal := some {g with status := .paused}} ∧
    u.book.meter = s.book.meter := by
  have free : s.book.localState.pending = false := by
    cases h : s.book.localState.pending with
    | false => rfl
    | true => have := ok.2 (ok.1.1.2.1 h).1; simp [idle] at this
  have h := current s ⟨.pause,seen⟩ {} idle mail good
  simp only [h.1,h.2.1,h.2.2]
  simp [advance,result,authorize,Verb.cmd,Lifecycle.next,Lifecycle.apply,command,free,old,
    can.1,can.2,store,impact,Lifetime.step]

namespace Controls
open BusyGoal.Controls

-- Interrupt during a pending reply. A busy delivery attempt has no effect.
-- Settlement and a limited park change the goal; publication updates the
-- screen. None invalidates the captured objective incarnation.
@[coder_level 2] def interrupted (v : Verb) : List Action := waiting ++
  [.input (.interrupt v),.deliver true {},paid .progress,.stop true,.publish]

@[coder_level 3] theorem own_changes :
    let s := run (BusyGoal.start 7) (interrupted .pause)
    let p := step s (.deliver true {})
    let t := run (BusyGoal.start 7) (interrupted .clear)
    let c := step t (.deliver true {})
    s.ui.delayed = some ⟨.pause,early⟩ ∧ s.ui.sample ≠ early ∧
    s.book.localState.goal = some {objective := 9,status := .usageLimited,used := 27} ∧
    (route s (.deliver true {})).notice = .owner .saved ∧
    p.ui.delayed = none ∧ p.book.localState.revision = 1 ∧
    p.book.localState.goal = some {objective := 9,status := .paused,used := 27} ∧
    (route t (.deliver true {})).notice = .owner .saved ∧
    c.ui.delayed = none ∧ c.book.localState.goal = none ∧ c.book.localState.revision = 2 ∧
    c.book.meter.retired = 27 ∧ c.book.meter.bill.input = 100 := by decide

-- The peer uses the real usageLimited goal. No synthetic pause to get through
-- the old peer gate. A duplicate delivery cannot replay the consumed intent.
@[coder_level 3] theorem limited_edit :
    let s := run (BusyGoal.start 7) (interrupted .clear)
    let e := Action.peerEdit true ⟨10,2⟩ {}
    let t := step s e
    let u := step t (.deliver true {})
    (BusyGoal.route s e).notice = .outside ∧ (route s e).notice = .owner .saved ∧
    t.book.localState.goal = some {objective := 10,status := .usageLimited,used := 27} ∧
    t.book.localState.revision = 2 ∧ t.ui.delayed = some ⟨.clear,early⟩ ∧
    (route t (.deliver true {})).notice = .rejected ∧ u.ui.delayed = none ∧
    u.book.localState = t.book.localState ∧ u.book.meter.retired = 0 ∧
    u.book.meter.bill.input = 100 ∧ u.book.meter.bill.cached = 80 ∧
    (route u (.deliver true {})).notice = .outside ∧
    (route u (.locked true .clear {} none)).notice = .owner .saved := by decide

-- Reproduce the unguarded application's destructive decision on EXACTLY the
-- same pre-state, then show the new rejection on a text-preserving edit.
@[coder_level 3] theorem same_text :
    let s := run (BusyGoal.start 7) delayed
    let e := Action.peerEdit true ⟨9,1⟩ {}
    let t := step s e
    let u := step t (.deliver true {})
    (route s e).notice = .owner .saved ∧ s.book.localState.goal = t.book.localState.goal ∧
    s.book.localState.revision = 1 ∧ t.book.localState.revision = 2 ∧
    (BusyGoal.route t (.deliver true {})).notice = .owner .saved ∧
    (BusyGoal.step t (.deliver true {})).book.localState.goal = none ∧
    (route t (.deliver true {})).notice = .rejected ∧ u.ui.delayed = none ∧
    u.book.localState.goal = some {objective := 9,status := .paused,used := 27} ∧
    u.book.localState.revision = 2 := by decide

@[coder_level 3] theorem restored :
    let s := run (BusyGoal.start 7) (interrupted .pause)
    let xs := [Action.peerEdit true ⟨10,2⟩ {},.publish,.peerEdit true ⟨9,1⟩ {},.publish]
    let t := run s xs
    let u := step t (.deliver true {})
    edits s xs = 2 ∧ s.book.localState.goal = t.book.localState.goal ∧
    t.ui.sample.revision = 3 ∧ t.ui.delayed = some ⟨.pause,early⟩ ∧
    (route t (.deliver true {})).notice = .rejected ∧ u.ui.delayed = none ∧
    u.book.localState.goal = some {objective := 9,status := .usageLimited,used := 27} := by decide

-- Failed peer persistence is not an edit. A failed acquisition consumes the
-- automatic slot without posting. A matched pause can still encounter ended.
@[coder_level 3] theorem neighbors :
    let s := run (BusyGoal.start 7) delayed
    let e := Action.peerEdit true ⟨10,2⟩ {persist := false}
    let t := step s e
    let a := step t (.deliver false {})
    let ended := run (BusyGoal.start 7) (waiting ++
      [paid .complete,.input (.interrupt .pause),.stop false])
    (route s e).notice = .owner .saveFailed ∧ change s e = 0 ∧
    (route t (.deliver true {})).notice = .owner .saved ∧
    (route t (.deliver true {persist := false})).notice = .owner .saveFailed ∧
    (route t (.deliver false {})).notice = .unavailable ∧ a.ui.delayed = none ∧
    a.book.localState = s.book.localState ∧
    (route ended (.deliver true {})).notice = .owner .ended ∧
    (step ended (.deliver true {})).ui.delayed = none := by decide

end Controls
end Coder.System.GuardedBusy
