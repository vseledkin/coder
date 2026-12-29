import Coder.System.PaintGuard

/-! A bound Enter is also a veto of a later continuation check on that
run. It does not revoke the outstanding request, drop the packet, or make
sampling atomic with sending. The veto survives indicator and flag resets.
This projection observes the live driver's allocation, not a saved label. -/
namespace Coder.System.RunVeto
open Lifecycle AccountedGoal

@[coder_level 2] structure State where
  ui : PaintGuard.State
  veto : Bool := false

@[coder_level 2] def start (i : Nat) : State := ⟨PaintGuard.start i,false⟩

@[coder_level 2] def key (s : PaintGuard.State) := s.driver.box.writer.slot

@[coder_level 2] def fresh (s : PaintGuard.State) : Bool :=
  s.driver.phase == .busy && (key s).isSome

@[coder_level 2] def signal (s : PaintGuard.State) (e : PaintGuard.Event) : Bool :=
  match PaintGuard.allow s e with
  | some (.key (some _)) => fresh s && decide (key s = s.painted)
  | _ => false

@[coder_level 2] def permits (s : State) (other : Bool) : Bool :=
  other && fresh s.ui && active s.ui.driver.box.writer.book.localState && !s.veto

@[coder_level 3] def step (s : State) (e : PaintGuard.Event) : State :=
  let t := PaintGuard.step s.ui e
  ⟨t, decide (key t = key s.ui) && (s.veto || signal s.ui e)⟩

@[coder_level 3] def run (s : State) (xs : List PaintGuard.Event) := xs.foldl step s

@[coder_level 3] theorem project (s : State) (xs : List PaintGuard.Event) :
    (run s xs).ui = PaintGuard.run s.ui xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih => exact ih _

@[coder_level 3] theorem history (i : Nat) (xs : List PaintGuard.Event) :
    let s := start i
    let d := (run s xs).ui.driver
    let as := PaintGuard.stream s.ui xs
    let ms := LeasedMail.stream s.ui.driver as
    let es := GoalMailbox.collect GoalMailbox.post s.ui.driver.box ms
    let rs := Lifecycle.replies decode s.ui.driver.box.writer.book.localState
      (events s.ui.driver.box.writer.book (Goal.script s.ui.driver.box.writer es))
    ParkedDriver.Sound i (LeasedMail.frame d) ∧
    d.box.writer = Goal.execute (Goal.initial i) es ∧
    GoalMailbox.collect GoalMailbox.put s.ui.driver.box ms =
      GoalMailbox.collect GoalMailbox.pop s.ui.driver.box ms ++ d.box.mail ∧
    (rs.map Reply.key).Nodup ∧ (∀ r ∈ rs, r.key.owner = i) ∧
    d.box.writer.book.meter.bill = (rs.map fun r => r.payload.call).foldl
      Accounting.record s.ui.driver.box.writer.book.meter.bill := by
  intro s d as ms es rs
  have eq : d = LeasedMail.run s.ui.driver as := by rw [show d = _ from congrArg PaintGuard.State.driver (project s xs)]; exact PaintGuard.project _ _
  rw [eq]
  exact LeasedMail.history (s := s.ui.driver) (ParkedDriver.reachable i []) as

@[coder_level 3] theorem mismatch (s : State) (v : BusyGoal.Verb)
    (bad : s.ui.painted ≠ PaintGuard.target s.ui.driver) :
    step s (.input (.key (some v))) = s := by
  obtain ⟨_,no,eq⟩ := PaintGuard.changed s.ui v bad
  simp [step,eq,signal,no]

@[coder_level 3] theorem current (s : State) (v : BusyGoal.Verb) (k : Goal.Token)
    (shown : s.ui.painted = some k) (live : PaintGuard.target s.ui.driver = some k)
    (same : key s.ui = some k) (busy : s.ui.driver.phase = .busy) :
    let t := step s (.input (.key (some v)))
    t.ui.driver.box.writer = s.ui.driver.box.writer ∧ t.veto ∧
    (∀ other, permits t other = false) := by
  intro t
  have ok : PaintGuard.reject s.ui (.input (.key (some v))) = false := by
    simp [PaintGuard.reject,shown,live]
  have unchanged : t.ui.driver.box.writer = s.ui.driver.box.writer := by
    simp [t,step,PaintGuard.step,ok,LeasedMail.step,LeasedMail.offer,GoalMailbox.step,GoalMailbox.post]
  have veto : t.veto := by
    have keep : key (PaintGuard.step s.ui (.input (.key (some v)))) = key s.ui :=
      congrArg Goal.Driver.slot unchanged
    simp [t,step,keep,signal,PaintGuard.allow,ok,fresh,same,busy,shown]
  exact ⟨unchanged,veto,by simp [permits,veto]⟩

@[coder_level 3] theorem reset (s : State) (a : PaintGuard.Event)
    (newRun : key (PaintGuard.step s.ui a) ≠ key s.ui) : (step s a).veto = false := by
  simp [step,newRun]

/-- Quantify over every suffix that retains the same token at its cuts,
including publication, pre-busy begin and the intervening payment. -/
@[coder_level 3] theorem retained (s : State) (xs : List PaintGuard.Event) (v : s.veto)
    (kept : ∀ pre tail, xs = pre ++ tail → key (run s pre).ui = key s.ui) :
    (run s xs).veto ∧ ∀ other, permits (run s xs) other = false := by
  induction xs generalizing s with
  | nil => exact ⟨v,by simp [permits,run,v]⟩
  | cons a xs ih =>
    have eq : key (step s a).ui = key s.ui := kept [a] xs rfl
    apply ih (step s a)
    · change key (PaintGuard.step s.ui a) = key s.ui at eq
      simp [step,v,eq]
    · intro pre tail h
      exact (kept (a :: pre) tail (by rw [h]; rfl)).trans eq.symm

end Coder.System.RunVeto
