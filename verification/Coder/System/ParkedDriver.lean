import Coder.System.GoalPacket

/-! One serialized foreground job and one automatic stop. A successful start
owns the foreground even between requests and after terminal settlement.
The driver must park, unlock and acquire again before applying the packet.
Lock/refresh outcomes and canonical input classification are supplied. -/
namespace Coder.System.ParkedDriver
open Lifecycle AccountedGoal _root_.Coder.System.Goal

@[coder_level 1] inductive Phase where
  | idle | ready | busy | done
  deriving DecidableEq

@[coder_level 1] inductive Lease where
  | failed | current | reloaded
  deriving DecidableEq

@[coder_level 2] structure Frame where
  driver : Driver
  phase : Phase := .idle
  mail : Option Packet := none

@[coder_level 2] inductive Action where
  | acquire (outcome : Lease)
  | direct (cmd : Command) (x : Checks) (cap : Option Nat)
  | issue (permit : Bool) (cap : Option Nat)
  | reply (r : Reply Session.Receipt)
  | interrupt (v : BusyGoal.Verb)
  | park (limited : Bool)
  | release
  | deliver (operand : Option BusyGoal.Verb) (x : Checks)

@[coder_level 2] structure Cut where
  phase : Phase
  mail : Option Packet
  post : Option Goal.Input := none

@[coder_level 2] def start (i : Nat) : Frame := ⟨Goal.initial i,.idle,none⟩

-- One submission per acquisition. A failed lock drops this delivery, not
-- the writer's token. A real reload erases the token via the existing step.
@[coder_level 3] def route (s : Frame) (e : Action) : Cut :=
  let stay : Cut := ⟨s.phase,s.mail,none⟩
  match e with
  | .acquire l =>
    if s.phase != .idle then stay else match l with
    | .failed => ⟨.idle,none,none⟩
    | .current => ⟨.ready,s.mail,none⟩
    | .reloaded => ⟨.ready,s.mail,some (.work ⟨none,.reopen⟩)⟩
  | .direct c x cap =>
    if s.phase != .ready || s.mail.isSome then stay else
    let a : Proposal := ⟨cap,.command c x⟩
    ⟨if result s.driver.book a == .started then .busy else .done,none,some (.work a)⟩
  | .issue ok cap =>
    if s.phase == .busy && s.mail.isNone then
      ⟨.busy,none,some (.work ⟨cap,.dispatch ok⟩)⟩ else stay
  | .reply r =>
    if s.phase == .busy then ⟨.busy,s.mail,some (.work ⟨none,.reply r⟩)⟩ else stay
  | .interrupt v =>
    if s.phase == .busy && s.mail.isNone then ⟨.busy,capture s.driver v,none⟩ else stay
  | .park b =>
    if s.phase == .busy && !s.driver.book.localState.pending then
      ⟨.done,s.mail,some (.work ⟨none,.stop b⟩)⟩ else stay
  | .release => if s.phase == .done then ⟨.idle,s.mail,none⟩ else stay
  | .deliver o x =>
    if s.phase != .ready then stay else match s.mail with
    | none => stay
    | some p => ⟨.done,none,Goal.dispatch s.driver p o true x⟩

@[coder_level 3] def step (s : Frame) (e : Action) : Frame :=
  let z := route s e
  ⟨match z.post with | none => s.driver | some a => Goal.step s.driver a,z.phase,z.mail⟩

@[coder_level 3] def run (s : Frame) (xs : List Action) := xs.foldl step s

@[coder_level 3] def inputs (s : Frame) : List Action → List Goal.Input
  | [] => []
  | a :: xs => (route s a).post.toList ++ inputs (step s a) xs

@[coder_level 3] theorem project (s : Frame) (xs : List Action) :
    (run s xs).driver = execute s.driver (inputs s xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    change (run (step s a) xs).driver = _
    rw [ih,inputs]
    unfold execute
    rw [List.foldl_append]
    congr 1
    simp only [step]
    cases (route s a).post <;> rfl

variable {s : Frame} {i : Nat} {p : Packet}

@[coder_level 3] theorem history (ok : Bound i s.driver) (xs : List Action) :
    let t := (run s xs).driver
    let ps := script s.driver (inputs s xs)
    let es := events s.driver.book ps
    let rs := replies decode s.driver.book.localState es
    Bound i t ∧ t.book = ps.foldl advance s.driver.book ∧
      t.book.localState = Lifecycle.run decode s.driver.book.localState es ∧
      Advances s.driver.book.localState t.book.localState ∧ (rs.map Reply.key).Nodup ∧
      (∀ r ∈ rs, r.key.owner = i) ∧
      t.book.meter.bill = (rs.map fun r => r.payload.call).foldl Accounting.record s.driver.book.meter.bill ∧
      s.driver.book.meter.retired ≤ t.book.meter.retired := by
  rw [project]
  have h := Goal.history ok (inputs s xs)
  exact ⟨h.1,Goal.projection _ _,h.2⟩

@[coder_invariant, coder_level 3] def Sound (i : Nat) (s : Frame) : Prop :=
  Bound i s.driver ∧ (active s.driver.book.localState → s.phase = .busy)

@[coder_level 3] theorem quiet (ok : Sound i s) (idle : s.phase ≠ .busy) :
    active s.driver.book.localState = false ∧ s.driver.book.localState.pending = false := by
  have off : ¬active s.driver.book.localState := fun h => idle (ok.2 h)
  have free : ¬s.driver.book.localState.pending := fun h => off (ok.1.1.1.2.1 h).1
  exact ⟨by simpa using off,by simpa using free⟩

@[coder_level 3] theorem holds (busy : s.phase = .busy) (e : Action)
    (left : (step s e).phase ≠ .busy) :
    ∃ b, e = .park b ∧ s.driver.book.localState.pending = false ∧
      result s.driver.book ⟨none,.stop b⟩ = .parked ∧
      (step s e).phase = .done ∧ active (step s e).driver.book.localState = false := by
  cases e with
  | park b =>
    cases h : s.driver.book.localState.pending with
    | true => simp [step,route,busy,h] at left
    | false =>
      refine ⟨b,rfl,rfl,?_,?_,?_⟩
      · simp [result,authorize,Lifecycle.apply,Lifecycle.park,h]
      · simp [step,route,busy,h]
      · simpa [step,route,busy,h,Goal.step,Goal.route,commit,advance,authorize,
          Lifecycle.next,Lifecycle.apply] using Lifecycle.parked h b
  | _ => simp [step,route,busy] at left <;> split at left <;> simp at left

@[coder_level 3] theorem enters (ok : Sound i s) (idle : s.phase ≠ .busy) (a : Proposal)
    (on : active (advance s.driver.book a).localState) : result s.driver.book a = .started := by
  have g := Lifecycle.preserve decode ok.1.1.1 (authorize s.driver.book.meter a)
  rcases g.2.2.2 on with before | inc
  · exact False.elim (idle (ok.2 before))
  exact (g.2.2.1 (by omega)).2

@[coder_level 3] theorem preserve (ok : Sound i s) (e : Action) : Sound i (step s e) := by
  constructor
  · exact (history ok.1 [e]).1
  intro on
  by_cases busy : s.phase = .busy
  · apply Classical.byContradiction
    intro left
    obtain ⟨_,_,_,_,_,off⟩ := holds busy e left
    simp [off] at on
  have off := (quiet ok busy).1
  cases e with
  | direct c x cap =>
    by_cases ready : s.phase = .ready
    · cases mail : s.mail with
      | some p => simp [step,route,ready,mail,off] at on
      | none =>
        simp only [step,route,ready,mail,Goal.step,Goal.route,commit] at on ⊢
        have hit := enters ok busy ⟨cap,.command c x⟩ on
        simp [hit]
    · simp [step,route,ready,off] at on
  | acquire l =>
    by_cases h : s.phase = .idle
    · cases l with
      | reloaded =>
        have no := Lifecycle.parked (quiet ok busy).2 false
        simp [step,route,h,Goal.step,Goal.route,commit,advance,authorize,Lifecycle.next,
          Lifecycle.apply,no] at on
      | _ => simp [step,route,h,off] at on
    · simp [step,route,h,off] at on
  | deliver o x =>
    by_cases ready : s.phase = .ready
    · cases m : s.mail with
      | none => simp [step,route,ready,m,off] at on
      | some p =>
        by_cases hit : o = some p.intent.verb ∧ admits s.driver p.key true
        · simp [step,route,ready,m,Goal.dispatch,hit.1,hit.2,Goal.step,Goal.route,commit] at on
          exact False.elim ((management s.driver.book p.intent.verb x).1 (enters ok busy _ on))
        · simp [step,route,ready,m,Goal.dispatch,hit,off] at on
    · simp [step,route,ready,off] at on
  | release => by_cases h : s.phase = .done <;> simp [step,route,h,off] at on
  | _ => simp [step,route,busy,off] at on

@[coder_level 3] theorem reachable (i : Nat) (xs : List Action) : Sound i (run (start i) xs) := by
  have init : Sound i (start i) :=
    ⟨⟨AccountedGoal.initial i,by simp [start,Goal.initial]⟩,by simp [start,Goal.initial,AccountedGoal.start,active]⟩
  suffices ∀ s : Frame, Sound i s → Sound i (run s xs) from this _ init
  induction xs with
  | nil => exact fun _ h => h
  | cons e xs ih => exact fun _ h => ih _ (preserve h e)

-- No owner command (including a direct inspection) is reentrant. A local
-- read-only screen can still display its sample; that is not a driver post.
@[coder_level 3] theorem excluded (busy : s.phase = .busy) (c : Command) (x : Checks)
    (cap : Option Nat) (o : Option BusyGoal.Verb) :
    step s (.direct c x cap) = s ∧ (route s (.direct c x cap)).post = none ∧
    step s (.deliver o x) = s ∧ (route s (.deliver o x)).post = none ∧
    step s .release = s ∧ ∀ l, step s (.acquire l) = s := by
  simp [step,route,busy]
  rw [← busy]
  exact ⟨rfl,fun _ => rfl⟩

@[coder_level 3] theorem active_block (ok : Sound i s) (on : active s.driver.book.localState)
    (c : Command) (x : Checks) (cap : Option Nat) :
    step s (.direct c x cap) = s ∧ (route s (.direct c x cap)).post = none := by
  have h := excluded (ok.2 on) c x cap none
  exact ⟨h.1,h.2.1⟩

@[coder_level 3] theorem launch_iff (s : Frame) (c : Command) (x : Checks) (cap : Option Nat)
    (free : s.phase ≠ .busy) :
    (step s (.direct c x cap)).phase = .busy ↔ s.phase = .ready ∧ s.mail = none ∧
      result s.driver.book ⟨cap,.command c x⟩ = .started := by
  cases m : s.mail <;> by_cases h : s.phase = .ready <;> simp [step,route,h,m,free]

@[coder_level 3] theorem launch (s : Frame) (c : Command) (x : Checks) (cap : Option Nat)
    (free : s.phase ≠ .busy) (hit : (step s (.direct c x cap)).phase = .busy) :
    let t := (step s (.direct c x cap)).driver
    let a : Proposal := ⟨cap,.command c x⟩
    s.phase = .ready ∧ s.mail = none ∧ Explicit (authorize s.driver.book.meter a) ∧
    allowed s.driver.book.meter cap ∧ t.slot = some (identity t.book.localState) ∧
    t.book.localState.run = s.driver.book.localState.run + 1 ∧ active t.book.localState := by
  obtain ⟨ready,empty,yes⟩ := (launch_iff _ _ _ _ free).mp hit
  obtain ⟨exp,auth,newer,on⟩ := Goal.started _ _ yes
  refine ⟨ready,empty,exp,auth,?_⟩
  simpa [step,route,ready,empty,Goal.step,Goal.route,commit,yes] using And.intro newer on

@[coder_level 3] theorem pending (busy : s.phase = .busy) (debt : s.driver.book.localState.pending)
    (b : Bool) : step s (.park b) = s ∧ (route s (.park b)).post = none := by
  simp [step,route,busy,debt]
  rw [← busy]

@[coder_level 3] theorem dropped (idle : s.phase = .idle) :
    step s (.acquire .failed) = {s with mail := none} ∧
    (route s (.acquire .failed)).post = none := by simp [step,route,idle]

@[coder_level 3] theorem submit_iff (s : Frame) (o : Option BusyGoal.Verb) (x : Checks)
    (a : Goal.Input) : (route s (.deliver o x)).post = some a ↔
      s.phase = .ready ∧ ∃ p, s.mail = some p ∧ Goal.dispatch s.driver p o true x = some a := by
  by_cases h : s.phase = .ready <;> cases m : s.mail <;> simp [route,h,m]

@[coder_level 3] theorem dequeue (ready : s.phase = .ready) (mail : s.mail = some p)
    (o : Option BusyGoal.Verb) (x : Checks) :
    step s (.deliver o x) = ⟨receivePacket s.driver p o true x,.done,none⟩ := by
  simp [step,route,ready,mail,receivePacket]
  cases Goal.dispatch s.driver p o true x <;> rfl

-- Locate an actual change producing the final state, allowing later stutters.
@[coder_level 2] theorem last_change (s : Frame) (xs : List Action) (diff : run s xs ≠ s) :
    ∃ pre e tail, xs = pre ++ e :: tail ∧
      run s xs = step (run s pre) e ∧ run s xs ≠ run s pre := by
  induction xs generalizing s with
  | nil => exact False.elim (diff rfl)
  | cons a xs ih =>
    by_cases eq : run (step s a) xs = step s a
    · exact ⟨[],a,xs,rfl,eq,diff⟩
    obtain ⟨pre,e,tail,h,now,old⟩ := ih _ eq
    exact ⟨a :: pre,e,tail,by rw [h]; rfl,now,old⟩

-- A ready command boundary comes from acquisition, including the first
-- direct command (which need not have any packet in the mailbox).
@[coder_level 3] theorem acquired (i : Nat) (xs : List Action)
    (ready : (run (start i) xs).phase = .ready) :
    ∃ pre l tail, xs = pre ++ .acquire l :: tail ∧
      (run (start i) pre).phase = .idle ∧ (l = .current ∨ l = .reloaded) ∧
      run (start i) xs = step (run (start i) pre) (.acquire l) := by
  have diff : run (start i) xs ≠ start i := by
    intro same
    rw [same] at ready
    contradiction
  obtain ⟨pre,e,tail,eq,now,old⟩ := last_change _ _ diff
  rw [now] at old ready
  suffices ∃ l, e = .acquire l ∧ (run (start i) pre).phase = .idle ∧
        (l = .current ∨ l = .reloaded) by
    obtain ⟨l,rfl,h,yes⟩ := this
    exact ⟨pre,l,tail,eq,h,yes,now⟩
  generalize run (start i) pre = f at old ready ⊢
  cases e with
  | acquire l =>
    by_cases h : f.phase = .idle
    · cases l <;> simp [step,route,h] at ready ⊢
    · simp [step,route,h] at old
  | direct c x cap =>
    by_cases bad : f.phase != .ready || f.mail.isSome
    · simp [step,route,bad] at old
    · simp at bad; simp [step,route,bad] at ready; split at ready <;> contradiction
  | deliver o x =>
    by_cases h : f.phase = .ready
    · cases m : f.mail with
      | none =>
        apply False.elim
        apply old
        simp [step,route,h,m]
        rw [← h,← m]
      | some p => simp [step,route,h,m] at ready
    · simp [step,route,h] at old
  | release =>
    by_cases h : f.phase = .done
    · simp [step,route,h] at ready
    · simp [step,route,h] at old
  | reply _ =>
    by_cases h : f.phase = .busy
    · simp [step,route,h] at ready
    · simp [step,route,h] at old
  | park b =>
    by_cases h : f.phase = .busy
    · cases q : f.driver.book.localState.pending <;> simp [step,route,h,q] at ready
    · simp [step,route,h] at old
  | issue | interrupt =>
    by_cases h : f.phase = .busy
    · cases m : f.mail <;> simp [step,route,h,m] at ready
    · simp [step,route,h] at old

-- Read the previous cut backwards from an occupied, non-busy state.
@[coder_level 3] theorem incoming (e : Action) (diff : step s e ≠ s)
    (mail : (step s e).mail = some p) (off : (step s e).phase ≠ .busy) :
    s.mail = some p ∧
    (match (step s e).phase with
     | .ready => s.phase = .idle ∧ (e = .acquire .current ∨ e = .acquire .reloaded)
     | .idle => s.phase = .done ∧ e = .release
     | .done => s.phase = .busy ∧ ∃ b, e = .park b
     | .busy => False) := by
  cases e with
  | acquire l =>
    by_cases idle : s.phase = .idle
    · cases l <;> simp [step,route,idle] at mail ⊢ <;> exact mail
    · simp [step,route,idle] at diff
  | direct c x cap =>
    by_cases bad : s.phase != .ready || s.mail.isSome
    · simp [step,route,bad] at diff
    · simp at bad; simp [step,route,bad] at mail
  | deliver o x =>
    by_cases h : s.phase = .ready
    · cases m : s.mail with
      | some p => simp [step,route,h,m] at mail
      | none => simp [step,route,h,m] at mail
    · simp [step,route,h] at diff
  | release => by_cases h : s.phase = .done
               · simp [step,route,h] at mail ⊢; exact mail
               · simp [step,route,h] at diff
  | park b =>
    by_cases h : s.phase = .busy
    · cases f : s.driver.book.localState.pending with
      | false => simp [step,route,h,f] at mail ⊢; exact mail
      | true => simp [step,route,h,f] at off
    · simp [step,route,h] at diff
  | reply r => by_cases h : s.phase = .busy
               · simp [step,route,h] at off
               · simp [step,route,h] at diff
  | issue | interrupt =>
    by_cases h : s.phase = .busy
    · cases m : s.mail <;> simp [step,route,h,m] at off
    · simp [step,route,h] at diff

@[coder_level 3] theorem previous (i : Nat) (xs : List Action) (q : Phase)
    (phase : (run (start i) xs).phase = q) (mail : (run (start i) xs).mail = some p)
    (off : q ≠ .busy) :
    ∃ pre e tail, xs = pre ++ e :: tail ∧
      run (start i) xs = step (run (start i) pre) e ∧
      (run (start i) pre).mail = some p ∧
      (match q with
       | .ready => (run (start i) pre).phase = .idle ∧ (e = .acquire .current ∨ e = .acquire .reloaded)
       | .idle => (run (start i) pre).phase = .done ∧ e = .release
       | .done => (run (start i) pre).phase = .busy ∧ ∃ b, e = .park b
       | .busy => False) := by
  have changed : run (start i) xs ≠ start i := by
    intro same
    rw [same] at mail
    contradiction
  obtain ⟨pre,e,tail,h,now,diff⟩ := last_change _ _ changed
  rw [now] at diff mail phase
  have before := incoming e diff mail (phase ▸ off : (step (run (start i) pre) e).phase ≠ .busy)
  rw [phase] at before
  refine ⟨pre,e,tail,h,now,?_⟩
  cases q <;> exact before

-- The cut is real even if the intervening words contain repeated failed
-- attempts. Reopening would remove the slot, hence cannot explain a hit.
@[coder_level 3] theorem corridor (i : Nat) (xs : List Action) (o : Option BusyGoal.Verb)
    (x : Checks) (a : Goal.Input) (ready : (run (start i) xs).phase = .ready)
    (mail : (run (start i) xs).mail = some p)
    (sent : Goal.dispatch (run (start i) xs).driver p o true x = some a) :
    ∃ pre b mid wait tail,
      xs = ((pre ++ .park b :: mid) ++ .release :: wait) ++ .acquire .current :: tail ∧
      let s := run (start i) pre
      s.phase = .busy ∧ s.mail = some p ∧ s.driver.book.localState.pending = false ∧
      result s.driver.book ⟨none,.stop b⟩ = .parked ∧
      run (start i) (pre ++ .park b :: mid) = step s (.park b) ∧
      run (start i) ((pre ++ .park b :: mid) ++ .release :: wait) = step (step s (.park b)) .release ∧
      run (start i) xs = step (step (step s (.park b)) .release) (.acquire .current) := by
  obtain ⟨z,last,tail,hz,tz,mz,idle,choice⟩ := previous i xs .ready ready mail (by decide)
  have current : last = .acquire .current := by
    rcases choice with yes | reload
    · exact yes
    rw [tz,reload] at sent
    have dead : (step (run (start i) z) (.acquire .reloaded)).driver.slot = none := by
      simpa [step,route,idle] using Goal.loaded (run (start i) z).driver none
    simp [Goal.dispatch,admits,dead] at sent
  obtain ⟨y,r,wait,hy,ty,my,done,rel⟩ := previous i z .idle idle mz (by decide)
  obtain ⟨pre,e,mid,h,t,m,busy,b,stop⟩ := previous i y .done done my (by decide)
  subst last r e
  have left : (step (run (start i) pre) (.park b)).phase ≠ .busy := by rw [← t,done]; decide
  obtain ⟨j,eq,free,verdict,_⟩ := holds busy _ left
  cases eq
  subst z y
  refine ⟨pre,b,mid,wait,tail,hz,busy,m,free,verdict,t,?_,?_⟩
  · rw [ty,t]
  · rw [tz,ty,t]

@[coder_level 3] theorem created (s : Frame) (e : Action) (mail : (step s e).mail = some p) :
    s.mail = some p ∨ ∃ v, e = .interrupt v ∧ s.phase = .busy ∧ s.mail = none ∧
      capture s.driver v = some p := by
  cases e with
  | acquire l => cases l <;> simp only [step,route] at mail <;> split at mail <;> simp_all
  | interrupt v =>
    by_cases busy : s.phase = .busy <;> cases m : s.mail <;>
      simp [step,route,busy,m] at mail ⊢ <;> exact mail
  | deliver o x =>
    by_cases h : s.phase = .ready <;> cases m : s.mail <;>
      simp [step,route,h,m] at mail ⊢ <;> exact mail
  | _ => simp only [step,route] at mail <;> split at mail <;> simp_all

@[coder_level 3] theorem origin (s : Frame) (xs : List Action)
    (mail : (run s xs).mail = some p) :
    s.mail = some p ∨ ∃ pre v gap, xs = pre ++ .interrupt v :: gap ∧
      (run s pre).phase = .busy ∧ (run s pre).mail = none ∧
      capture (run s pre).driver v = some p := by
  induction xs generalizing s with
  | nil => exact .inl mail
  | cons e xs ih =>
    rcases ih (step s e) mail with h | ⟨pre,v,gap,eq,source⟩
    · rcases created s e h with old | ⟨v,rfl,src⟩
      · exact .inl old
      · exact .inr ⟨[],v,xs,rfl,src⟩
    · exact .inr ⟨e :: pre,v,gap,by rw [eq]; rfl,source⟩

-- Lift a particular projected occurrence back to its action, rather than
-- merely finding a similar proposal somewhere in the history.
@[coder_level 3] theorem locate (s : Frame) (xs : List Action) (left right : List Goal.Input)
    (a : Goal.Input) (eq : inputs s xs = left ++ a :: right) :
    ∃ pre e tail, xs = pre ++ e :: tail ∧ (route (run s pre) e).post = some a ∧
      (run s pre).driver = execute s.driver left := by
  induction xs generalizing s left with
  | nil => simp [inputs] at eq
  | cons e xs ih =>
    have driver : (step s e).driver = execute s.driver (route s e).post.toList := by
      simpa [run,inputs] using project s [e]
    rw [inputs] at eq
    cases h : (route s e).post with
    | none =>
      rw [h] at eq driver
      obtain ⟨pre,b,tail,sub,hit,old⟩ := ih (step s e) left eq
      rw [driver] at old
      exact ⟨e :: pre,b,tail,by rw [sub]; rfl,hit,old⟩
    | some j =>
      rw [h] at eq driver
      cases left with
      | nil =>
        have same : j = a := (List.cons.inj eq).1
        exact ⟨[],e,xs,rfl,same ▸ h,rfl⟩
      | cons k left =>
        obtain ⟨rfl,rest⟩ := List.cons.inj eq
        obtain ⟨pre,b,tail,sub,hit,old⟩ := ih (step s e) left rest
        rw [driver] at old
        exact ⟨e :: pre,b,tail,by rw [sub]; rfl,hit,old⟩

@[coder_level 3] theorem direct_only (s : Frame) (e : Action) (a : Proposal)
    (hit : (route s e).post = some (.work a)) (go : result s.driver.book a = .started) :
    ∃ c x, e = .direct c x a.cap ∧ a.event = .command c x ∧
      s.phase = .ready ∧ s.mail = none ∧ (step s e).phase = .busy := by
  have exp := (Goal.started _ _ go).1
  cases e with
  | direct c x cap =>
    simp only [route] at hit
    split at hit
    · contradiction
    · rename_i free
      simp at hit free
      subst a
      exact ⟨c,x,rfl,rfl,free.1,free.2,(launch_iff _ _ _ _ (by rw [free.1]; decide)).mpr
        ⟨free.1,free.2,go⟩⟩
  | deliver o x =>
    obtain ⟨_,p,_,sent⟩ := (submit_iff _ _ _ _).mp hit
    unfold Goal.dispatch at sent
    split at sent <;> cases sent
  | acquire l =>
    cases l <;> simp only [route] at hit <;> split at hit <;> simp at hit
    subst a; contradiction
  | _ => simp only [route] at hit <;> split at hit <;> simp at hit
         all_goals subst a; contradiction

@[coder_level 3] theorem minted (i : Nat) (xs : List Action) (k : Token)
    (held : (run (start i) xs).driver.slot = some k) :
    ∃ pre c x cap tail, xs = pre ++ .direct c x cap :: tail ∧
      let s := run (start i) pre
      let a : Proposal := ⟨cap,.command c x⟩
      s.phase = .ready ∧ s.mail = none ∧ result s.driver.book a = .started ∧
      Explicit (authorize s.driver.book.meter a) ∧ allowed s.driver.book.meter cap ∧
      (step s (.direct c x cap)).phase = .busy ∧ k = identity (advance s.driver.book a).localState := by
  rw [project] at held
  rcases Goal.source _ _ held with dead | ⟨left,a,right,eq,go,exp,cost,same⟩
  · contradiction
  obtain ⟨pre,e,tail,h,post,was⟩ := locate _ _ _ _ _ eq
  rw [← was] at go exp cost same
  obtain ⟨c,x,cmd,event,ready,empty,busy⟩ := direct_only _ _ _ post go
  subst e
  cases a with
  | mk cap event' =>
    change event' = _ at event
    subst event'
    exact ⟨pre,c,x,cap,tail,h,ready,empty,go,exp,cost,busy,same⟩

-- Every accepted delivery has its own real interrupt, successful park,
-- release and current reacquisition. The capture is derived, not supplied.
@[coder_level 3] theorem authorized (i : Nat) (xs : List Action) (o : Option BusyGoal.Verb)
    (x : Checks) (a : Goal.Input) (hit : (route (run (start i) xs) (.deliver o x)).post = some a) :
    let t := run (start i) xs
    let u := step t (.deliver o x)
    ∃ pre v gap b mid wait tail p,
      xs = (((pre ++ .interrupt v :: gap) ++ .park b :: mid) ++ .release :: wait) ++ .acquire .current :: tail ∧
      let seen := run (start i) pre
      let paid := run (start i) (pre ++ .interrupt v :: gap)
      seen.phase = .busy ∧ seen.mail = none ∧ capture seen.driver v = some p ∧
      seen.driver.slot = some p.key ∧ paid.phase = .busy ∧ paid.mail = some p ∧
      paid.driver.book.localState.pending = false ∧ result paid.driver.book ⟨none,.stop b⟩ = .parked ∧
      t.phase = .ready ∧ t.mail = some p ∧ o = some v ∧ a = .delayed p.key v true x ∧
      GuardedBusy.agrees p.intent t.driver.book.localState ∧ t.driver.book.localState.pending = false ∧
      p.key.owner = i ∧ u.phase = .done ∧ u.mail = none ∧ u.driver.slot = none ∧
      u.driver.book = advance t.driver.book (commandFor v x) ∧
      u.driver.book.meter.bill = t.driver.book.meter.bill ∧
      ∀ later other lock y, Goal.dispatch (run u later).driver p other lock y = none := by
  intro t u
  obtain ⟨ready,p,mail,sent⟩ := (submit_iff _ _ _ _).mp hit
  obtain ⟨before,b,mid,wait,tail,order,busy,held,free,parked,_⟩ := corridor i xs o x a ready mail sent
  rcases origin _ _ held with impossible | ⟨pre,v,gap,eq,live,empty,cap⟩
  · contradiction
  subst before
  have token := (Goal.enter cap).2.1
  let rest := .interrupt v :: (gap ++ .park b :: (mid ++ .release :: (wait ++ .acquire .current :: tail)))
  have split : xs = pre ++ rest := by rw [order]; simp [rest,List.append_assoc]
  let pre' := inputs (start i) pre
  let gap' := inputs (run (start i) pre) rest
  have left : (run (start i) pre).driver = execute (Goal.initial i) pre' := project _ _
  have right : t.driver = execute (execute (Goal.initial i) pre') gap' := by
    rw [← left]
    unfold t
    rw [split]
    change (List.foldl step _ (pre ++ rest)).driver = _
    rw [List.foldl_append]
    exact project _ _
  have crossing := Goal.crossing (i := i) pre' gap' v p o true x a (by rw [← left]; exact cap)
    (by rw [← right]; exact sent)
  dsimp only at crossing
  rw [← right] at crossing
  obtain ⟨_,operand,_,event,same,noDebt,owner,book,bill,_,once⟩ := crossing
  have effect : u = ⟨receivePacket t.driver p o true x,.done,none⟩ := dequeue ready mail o x
  have gone : (receivePacket t.driver p o true x).slot = none := by
    have hit' : admits t.driver p.key true := by
      unfold Goal.dispatch at sent
      split at sent
      · exact (Bool.and_eq_true _ _ |>.mp (by assumption)).2
      · contradiction
    have posted : Goal.dispatch t.driver p o true x = some (.delayed p.key v true x) := sent.trans (congrArg some event)
    unfold receivePacket
    rw [posted]
    exact (Goal.accepted (reachable i xs).1 true hit' v x).2.2.2.2.2.2.1
  rw [effect]
  refine ⟨pre,v,gap,b,mid,wait,tail,p,order,live,empty,cap,token,busy,held,free,parked,
    ready,mail,operand,event,same,noDebt,owner,rfl,rfl,gone,book,bill,?_⟩
  intro later other lock y
  rw [project]
  exact once _ _ _ _

@[coder_level 3] theorem handoff (busy : s.phase = .busy) (free : s.driver.book.localState.pending = false)
    (b : Bool) (o : Option BusyGoal.Verb) (x : Checks) :
    let parked := step s (.park b)
    let released := step parked .release
    let next := step released (.acquire .current)
    parked.phase = .done ∧ (route parked (.deliver o x)).post = none ∧
      released.phase = .idle ∧ (route released (.deliver o x)).post = none ∧
      next.phase = .ready ∧ next.mail = s.mail ∧
      next.driver = Goal.step s.driver (.work ⟨none,.stop b⟩) ∧
      next.driver.book.meter.bill = s.driver.book.meter.bill := by
  simp [step,route,busy,free,Goal.step,Goal.route,commit,advance,authorize,impact,Lifetime.step]

@[coder_level 3] theorem occupied (busy : s.phase = .busy) (mail : s.mail = some p)
    (r : Reply Session.Receipt) (permit : Bool) (cap : Option Nat) (v : BusyGoal.Verb) :
    (route s (.issue permit cap)).post = none ∧ (route s (.interrupt v)).mail = some p ∧
      step s (.reply r) = ⟨Goal.step s.driver (.work ⟨none,.reply r⟩),.busy,some p⟩ := by
  simp [step,route,busy,mail]

@[coder_level 3] theorem wrong (ready : s.phase = .ready) (mail : s.mail = some p)
    (o : Option BusyGoal.Verb) (x : Checks) (bad : o ≠ some p.intent.verb) :
    (route s (.deliver o x)).post = none ∧ step s (.deliver o x) = ⟨s.driver,.done,none⟩ := by
  obtain ⟨no,same⟩ := Goal.mismatch s.driver p o true x (.inl bad)
  rw [dequeue ready mail,same]
  simp [route,ready,mail,no]

-- No token is lost during a busy round, even if a reply ends activity.
@[coder_invariant, coder_level 3] def Retained (s : Frame) : Prop :=
  s.phase = .busy → ∀ p, s.mail = some p → s.driver.slot = some p.key

@[coder_level 3] theorem keep (old : Retained s) (e : Action) : Retained (step s e) := by
  intro busy p mail
  cases e with
  | acquire l =>
    by_cases idle : s.phase = .idle
    · cases l <;> simp [step,route,idle] at busy
    · simp [step,route,idle] at busy mail ⊢; exact old busy p mail
  | direct c x cap =>
    by_cases h : s.phase = .ready
    · cases m : s.mail with
      | none => simp [step,route,h,m] at mail
      | some p => simp [step,route,h,m] at busy
    · simp [step,route,h] at busy mail ⊢; exact old busy p mail
  | deliver o x =>
    by_cases h : s.phase = .ready
    · cases m : s.mail <;> simp [step,route,h,m] at busy
    · simp [step,route,h] at busy mail ⊢; exact old busy p mail
  | release =>
    by_cases h : s.phase = .done
    · simp [step,route,h] at busy
    · simp [step,route,h] at busy mail ⊢; exact old busy p mail
  | reply r =>
    by_cases h : s.phase = .busy
    · simp [step,route,h] at mail
      simp [step,route,h,Goal.step,Goal.route,commit,fromDisk,result,advance,authorize,
        Lifecycle.next,Lifecycle.apply,receive,old h p mail]
      split <;> simp
    · simp [step,route,h] at busy
  | park b =>
    by_cases h : s.phase = .busy
    · cases f : s.driver.book.localState.pending with
      | false => simp [step,route,h,f] at busy
      | true => simp [step,route,h,f] at mail ⊢; exact old h p mail
    · simp [step,route,h] at busy
  | interrupt v =>
    by_cases h : s.phase = .busy
    · cases m : s.mail with
      | none =>
        simp [step,route,h,m] at mail ⊢
        exact (Goal.enter mail).2.1
      | some q =>
        simp [step,route,h,m] at mail ⊢
        exact mail ▸ old h q m
    · simp [step,route,h] at busy
  | issue ok cap =>
    by_cases h : s.phase = .busy
    · cases m : s.mail with
      | none => simp [step,route,h,m] at mail
      | some q =>
        simp [step,route,h,m] at mail ⊢
        exact mail ▸ old h q m
    · simp [step,route,h] at busy

@[coder_level 3] theorem retained (i : Nat) (xs : List Action) : Retained (run (start i) xs) := by
  suffices ∀ s : Frame, Retained s → Retained (run s xs) from this _ (by simp [Retained,start])
  induction xs with
  | nil => exact fun _ h => h
  | cons e xs ih => exact fun _ h => ih _ (keep h e)

-- Converse for any paid or pre-issue cut. This is submission, not a
-- guarantee that pause is legal for a completed goal or that a save works.
@[coder_level 3] theorem available (i : Nat) (xs : List Action) (b : Bool) (x : Checks)
    (busy : (run (start i) xs).phase = .busy) (mail : (run (start i) xs).mail = some p)
    (free : (run (start i) xs).driver.book.localState.pending = false) :
    let t := run (run (start i) xs) [.park b,.release,.acquire .current]
    (route t (.deliver (some p.intent.verb) x)).post = some (.delayed p.key p.intent.verb true x) := by
  intro t
  let f := run (start i) xs
  obtain ⟨_,_,_,_,ready,carry,driver,_⟩ := handoff busy free b (some p.intent.verb) x
  have slot := retained i xs busy p mail
  have off := Lifecycle.parked free b
  apply (submit_iff _ _ _ _).mpr
  refine ⟨ready,p,carry.trans mail,?_⟩
  change Goal.dispatch (step (step (step f (.park b)) .release) (.acquire .current)).driver _ _ _ _ = _
  unfold f
  rw [driver]
  have same : (Goal.step (run (start i) xs).driver (.work ⟨none,.stop b⟩)).slot = some p.key := by
    simp [Goal.step,Goal.route,commit,result,authorize,Lifecycle.apply,Lifecycle.park,free,
      fromDisk,advance,Lifecycle.next,slot]
  simp [Goal.dispatch,admits,same,show (Goal.step (run (start i) xs).driver
    (.work ⟨none,.stop b⟩)).book.localState = (Lifecycle.park (run (start i) xs).driver.book.localState b).2
    from rfl,off]
  simp [Lifecycle.park,free]

-- Compare the actual phase and delayed slot at the submission cut. The
-- display sample is not consulted; no equivalence of refusal policies.
@[coder_level 2] def view (s : Frame) : BusyGoal.Frame :=
  ⟨s.driver.book,{busy := s.phase == .busy,delayed := s.mail.map (·.intent)}⟩

@[coder_level 3] theorem guarded (i : Nat) (xs : List Action) (o : Option BusyGoal.Verb)
    (x : Checks) (a : Goal.Input) (hit : (route (run (start i) xs) (.deliver o x)).post = some a) :
    let t := run (start i) xs
    let u := step t (.deliver o x)
    ∃ v, o = some v ∧ (view t).ui.busy = false ∧
      (GuardedBusy.route (view t) (.deliver true x)).notice = .owner (result t.driver.book (commandFor v x)) ∧
      GuardedBusy.step (view t) (.deliver true x) = view u := by
  intro t u
  obtain ⟨pre,v,gap,b,mid,wait,tail,p,_,_,_,cap,_,_,_,_,_,ready,mail,operand,_,same,_,_,done,empty,_,book,_⟩ :=
    authorized i xs o x a hit
  have verb : p.intent.verb = v := congrArg BusyGoal.Intent.verb (Goal.enter cap).2.2.1
  have idle : (view t).ui.busy = false := by simp [view,t,ready]
  have queued : (view t).ui.delayed = some p.intent := by simp [view,t,mail]
  obtain ⟨notice,effect,clear⟩ := GuardedBusy.current (view t) p.intent x idle queued same
  refine ⟨v,operand,idle,?_,?_⟩
  · rw [verb] at notice
    exact notice
  · have posted : (GuardedBusy.step (view t) (.deliver true x)).book = u.driver.book := by
      rw [verb] at effect
      exact effect.trans book.symm
    have panel : (GuardedBusy.step (view t) (.deliver true x)).ui = (view u).ui := by
      have no := (Goal.management (run (start i) xs).driver.book p.intent.verb x).1
      unfold commandFor at no
      simp only [GuardedBusy.step,GuardedBusy.route,GuardedBusy.mismatch,idle,queued]
      simp [BusyGoal.route,BusyGoal.submit,BusyGoal.post,view,u,t,done,empty,ready,mail,same,no]
    exact congr (congrArg BusyGoal.Frame.mk posted) panel

namespace Controls

@[coder_level 1] def create (persist : Bool) : Action :=
  .direct (.replace ⟨9,13⟩ (some 100) .plain) {persist} none

@[coder_level 2] def live : Frame := run (start 7) [.acquire .current,create true]

@[coder_level 1] def pause : Action := .deliver (some .pause) {}

@[coder_level 2] def packet : Packet := ⟨Goal.Controls.seen,⟨.pause,Goal.sample live.driver⟩⟩

@[coder_level 2] def waiting : Frame := run live [.issue true none,.interrupt .pause]

@[coder_level 2] def settled : Frame :=
  step waiting (.reply ⟨⟨7,1,1,1⟩,DelayedReplay.receipt true⟩)

@[coder_level 2] def unlocked : Frame := run settled [.park false,.release]

-- Direct clear would succeed in the underlying driver even before issue.
@[coder_level 3] theorem first_gap :
    let no := run (start 7) [.acquire .current,create false]
    let raw := Goal.step live.driver (.work ⟨none,.command .clear {}⟩)
    step (start 7) (create true) = start 7 ∧ no.phase = .done ∧ no.driver.slot = none ∧
    no.driver.book.localState.goal = none ∧ live.phase = .busy ∧
    live.driver = Goal.step (Goal.initial 7) Goal.Controls.launch ∧
    live.driver.book.localState.pending = false ∧ raw.book.localState.goal = none ∧
    step live (.direct .clear {} none) = live ∧ waiting.mail = some packet ∧
    waiting.driver.book.localState.pending = true ∧ step waiting (.park false) = waiting ∧
    step waiting .release = waiting := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- Same packet, same book and checks, same held writer. The old dispatch
-- succeeds before park because the matching reply already ended activity.
@[coder_level 3] theorem counterexample :
    let d := settled.driver
    let raw := receivePacket d packet (some .pause) true {}
    settled.phase = .busy ∧ settled.mail = some packet ∧ d.book.localState.pending = false ∧
      active d.book.localState = false ∧ d.book.localState.goal.map (·.status) = some .usageLimited ∧
      Goal.dispatch d packet (some .pause) true {} = some (.delayed Goal.Controls.seen .pause true {}) ∧
      raw.book.localState.goal.map (·.status) = some .paused ∧ raw.slot = none ∧
      (route settled pause).post = none ∧ step settled pause = settled ∧
      step settled (.direct .clear {} none) = settled ∧
      run settled [.release,.acquire .current,pause] = settled ∧ d.book.meter.bill.calls = 1 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

@[coder_level 3] theorem positive :
    let parked := step settled (.park false)
    let ready := step unlocked (.acquire .current)
    let u := step ready pause
    parked.phase = .done ∧ step parked pause = parked ∧ unlocked.phase = .idle ∧
      step unlocked pause = unlocked ∧ ready.phase = .ready ∧ ready.mail = some packet ∧
      ready.driver = execute live.driver (Goal.Controls.gap true false) ∧
      (route ready pause).post = some (.delayed Goal.Controls.seen .pause true {}) ∧
      u.phase = .done ∧ u.mail = none ∧ u.driver.slot = none ∧
      u.driver.book.localState.goal.map (·.status) = some .paused ∧
      u.driver.book.meter.bill = settled.driver.book.meter.bill ∧
      (route (run u [.release,.acquire .current]) pause).post = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

@[coder_level 3] theorem refusals :
    let fail := step unlocked (.acquire .failed)
    let reload := step unlocked (.acquire .reloaded)
    let ready := step unlocked (.acquire .current)
    let lost := step ready (.deliver (some .pause) {persist := false})
    fail.phase = .idle ∧ fail.mail = none ∧ fail.driver = unlocked.driver ∧
      (route (step fail (.acquire .current)) pause).post = none ∧
      reload.mail = some packet ∧ reload.driver.slot = none ∧ (route reload pause).post = none ∧
      (route ready (.deliver (some .clear) {})).post = none ∧
      (route ready (.direct .clear {} none)).post = none ∧
      lost.driver.slot = none ∧ lost.mail = none ∧ lost.driver.book = ready.driver.book ∧
      Goal.dispatch lost.driver packet (some .pause) true {} = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Controls
end Coder.System.ParkedDriver
