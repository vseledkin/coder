import Coder.System.ContinueCut
import Coder.System.RevisionSource

/-! A queued stop must have a source in the actual sequence of composer
frames and keys. The driver need not have seen the packet when it settled
the reply. Use the projected writer history for revision provenance, not
a second execution chosen to have matching text. -/
namespace Coder.System.ScreenSource
open ContinueCut

@[coder_level 3] def writerTrace (s : RunVeto.State) (xs : List PaintGuard.Event) :=
  let us := PaintGuard.stream s.ui (passed s xs)
  let ms := LeasedMail.stream s.ui.driver us
  GoalMailbox.collect GoalMailbox.post s.ui.driver.box ms

@[coder_level 3] theorem writer (i : Nat) (xs : List PaintGuard.Event) :
    (run (RunVeto.start i) xs).ui.driver.box.writer =
      Goal.execute (Goal.initial i) (writerTrace (RunVeto.start i) xs) := by
  rw [project]
  exact (RunVeto.history i _).2.1

@[coder_level 2] theorem added (s : GoalMailbox.State) (a : GoalMailbox.Action) (p : Goal.Packet)
    (old : p ∉ s.mail) (now : p ∈ (GoalMailbox.step s a).mail) : GoalMailbox.put s a = some p := by
  have h : p ∈ s.mail ++ (GoalMailbox.put s a).toList := by
    rw [GoalMailbox.transfer,List.mem_append]; exact .inr now
  simpa [old] using h

@[coder_level 3] theorem pressed (s : RunVeto.State) (e : PaintGuard.Event) (p : Goal.Packet)
    (old : p ∉ s.ui.driver.box.mail) (now : p ∈ (step s e).ui.driver.box.mail) :
    e = .input (.key (some p.intent.verb)) ∧ s.ui.painted = some p.key ∧
    GoalMailbox.put s.ui.driver.box (.key (some p.intent.verb)) = some p := by
  unfold step at now
  split at now
  case isFalse => exact False.elim (old now)
  change p ∈ (PaintGuard.step s.ui e).driver.box.mail at now
  cases e with
  | draw => exact False.elim (old now)
  | input a =>
    simp only [PaintGuard.step] at now
    split at now
    case isTrue => exact False.elim (old now)
    rename_i allowed
    simp only [LeasedMail.step] at now
    cases hit : LeasedMail.offer s.ui.driver a with
    | none => rw [hit] at now; exact False.elim (old now)
    | some m =>
      rw [hit] at now
      have put := added _ m _ old now
      cases m with
      | key v =>
        cases v with
        | none => contradiction
        | some v =>
          have eq : a = .key (some v) := by
            cases a with
            | acquire l => cases l <;> simp [LeasedMail.offer] at hit <;> grind
            | _ => simp [LeasedMail.offer] at hit <;> grind
          subst a
          have same : s.ui.painted = PaintGuard.target s.ui.driver := by
            simpa [PaintGuard.reject] using allowed
          have verb : p.intent.verb = v := by
            cases q : s.ui.driver.box.shown with
            | none => simp [GoalMailbox.put,q] at put
            | some d =>
              have sent : Goal.capture d v = some p := by simpa [GoalMailbox.put,q] using put
              rw [(Goal.enter sent).2.2.1]
          rw [verb]
          exact ⟨rfl,same.trans (PaintGuard.captured _ _ _ put),put⟩
      | _ => contradiction

@[coder_level 3] theorem typed (s : RunVeto.State) (xs : List PaintGuard.Event) (p : Goal.Packet)
    (old : p ∉ s.ui.driver.box.mail) (now : p ∈ (run s xs).ui.driver.box.mail) :
    ∃ pre tail, xs = pre ++ .input (.key (some p.intent.verb)) :: tail ∧
      (run s pre).ui.painted = some p.key ∧
      GoalMailbox.put (run s pre).ui.driver.box (.key (some p.intent.verb)) = some p := by
  induction xs generalizing s with
  | nil => exact False.elim (old now)
  | cons e xs ih =>
    by_cases h : p ∈ (step s e).ui.driver.box.mail
    · obtain ⟨eq,seen,put⟩ := pressed s e p old h
      exact ⟨[],xs,by rw [eq]; rfl,seen,put⟩
    · obtain ⟨pre,tail,eq,seen,put⟩ := ih (step s e) h now
      exact ⟨e :: pre,tail,by rw [eq]; rfl,seen,put⟩

@[coder_level 3] theorem drawn (i : Nat) (xs : List PaintGuard.Event) (p : Goal.Packet)
    (seen : (run (RunVeto.start i) xs).ui.painted = some p.key) :
    ∃ pre gap, xs = pre ++ .draw :: gap ∧ .draw ∉ gap ∧
      PaintGuard.target (run (RunVeto.start i) pre).ui.driver = some p.key := by
  rw [← List.reverse_reverse xs] at seen ⊢
  generalize xs.reverse = ys at seen ⊢
  induction ys with
  | nil => contradiction
  | cons e ys ih =>
    let xs := ys.reverse
    rw [List.reverse_cons] at seen ⊢
    simp only [run,List.foldl_append,List.foldl_cons,List.foldl_nil] at seen
    cases e with
    | draw => exact ⟨xs,[],rfl,by simp,seen⟩
    | input a =>
      have prev : (run (RunVeto.start i) xs).ui.painted = some p.key := by
        simp only [step,RunVeto.step,PaintGuard.step] at seen
        split at seen
        · split at seen <;> exact seen
        · exact seen
      obtain ⟨pre,gap,eq,free,hit⟩ := ih prev
      exact ⟨pre,gap ++ [.input a],by simp [eq],by simp [free],hit⟩

@[coder_level 3] theorem delivery (i : Nat) (xs : List PaintGuard.Event)
    (o : Option BusyGoal.Verb) (x : Lifecycle.Checks) (a : Goal.Input)
    (hit : (ParkedDriver.route (LeasedMail.frame (run (RunVeto.start i) xs).ui.driver)
      (.deliver o x)).post = some a) :
    let s := run (RunVeto.start i) xs
    let u := step s (.input (.deliver o x))
    let trace := writerTrace (RunVeto.start i) xs
    ∃ p rest pre gap tail g,
      xs = pre ++ .draw :: (gap ++ .input (.key (some p.intent.verb)) :: tail) ∧
      .draw ∉ gap ∧ PaintGuard.target (run (RunVeto.start i) pre).ui.driver = some p.key ∧
      GoalMailbox.put (run (RunVeto.start i) (pre ++ .draw :: gap)).ui.driver.box
        (.key (some p.intent.verb)) = some p ∧
      s.ui.driver.phase = .ready ∧ s.ui.driver.reserved ∧
      s.ui.driver.box.mail = p :: rest ∧ u.ui.driver.box.mail = rest ∧
      o = some p.intent.verb ∧ a = .delayed p.key p.intent.verb true x ∧
      p.key.owner = i ∧ p.key = Goal.identity s.ui.driver.box.writer.book.localState ∧
      s.ui.driver.box.writer.book.localState.goal = some g ∧
      RevisionSource.Origin i trace [a] p.key.revision (some (g.objective,g.budget)) ∧
      u.ui.driver.box.writer.slot = none ∧
      u.ui.driver.box.writer.book.meter.bill = s.ui.driver.box.writer.book.meter.bill ∧
      ∀ later v y, Goal.step (Goal.execute u.ui.driver.box.writer later)
        (.delayed p.key v true y) = Goal.execute u.ui.driver.box.writer later := by
  intro s u trace
  change (ParkedDriver.route (LeasedMail.frame s.ui.driver) (.deliver o x)).post = some a at hit
  have ready : s.ui.driver.phase = .ready := by
    apply Classical.byContradiction
    intro bad
    simp [ParkedDriver.route,LeasedMail.frame,bad] at hit
  have held : s.ui.driver.reserved := by
    apply Classical.byContradiction
    intro bad
    simp [ParkedDriver.route,LeasedMail.frame,ready,bad] at hit
  cases q : s.ui.driver.box.mail with
  | nil => simp [ParkedDriver.route,LeasedMail.frame,ready,held,q] at hit
  | cons p rest =>
    have dispatched : Goal.dispatch s.ui.driver.box.writer p o true x = some a := by
      simpa [ParkedDriver.route,LeasedMail.frame,ready,held,q] using hit
    have sent := dispatched
    unfold Goal.dispatch at sent
    split at sent
    case isFalse => contradiction
    rename_i gate
    simp at gate
    have eq : a = Goal.Input.delayed p.key p.intent.verb true x := (Option.some.inj sent).symm
    have prior : p ∈ s.ui.driver.box.mail := by simp [q]
    obtain ⟨before,tail,h,seen,packet⟩ := typed (RunVeto.start i) xs p (by simp [RunVeto.start,PaintGuard.start,LeasedMail.start,GoalMailbox.start]) prior
    obtain ⟨pre,gap,h',free,draw⟩ := drawn i before p seen
    subst before
    have saved : s.ui.driver.box.writer = Goal.execute (Goal.initial i) trace := writer i xs
    have allowed := gate.2
    rw [saved] at allowed
    obtain ⟨g,old,owner,key,src,gone⟩ := RevisionSource.admitted i trace [] p.key p.intent.verb true x allowed
    have cut : u.ui.driver.box = GoalMailbox.step s.ui.driver.box (.take o true x) := by
      simp [u,step,forward,RunVeto.step,PaintGuard.step,PaintGuard.reject,LeasedMail.step,LeasedMail.offer,ready,held]
    have post : GoalMailbox.post s.ui.driver.box (.take o true x) = some a := by
      simp [GoalMailbox.post,q,dispatched]
    have next : u.ui.driver.box.writer = Goal.step s.ui.driver.box.writer a := by
      simp [cut,GoalMailbox.step,post]
    refine ⟨p,rest,pre,gap,tail,g,by simpa using h,free,draw,packet,ready,held,rfl,
      by simp [cut,GoalMailbox.step,q],gate.1,eq,owner,by rw [saved]; exact key,
      by rw [saved]; exact old,by rw [eq]; exact src,by rw [next,saved,eq]; exact gone,?_⟩
    rw [next,eq,saved]
    obtain ⟨_,_,_,_,_,_,_,_,bill⟩ := Goal.accepted (RevisionSource.valid i trace) true allowed p.intent.verb x
    exact ⟨bill,fun later v y =>
      (Goal.once (RevisionSource.valid i trace) true allowed p.intent.verb x later v y).2⟩
end Coder.System.ScreenSource
