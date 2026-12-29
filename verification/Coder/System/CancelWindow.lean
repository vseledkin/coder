import Coder.System.GoalMailbox

/-! A delayed stop has two distinct effects. The flag store and retirement
are ordered under the same run-local lock. The retained identity may still
be used for a parked command. The model abstracts a single terminal and
serial driver; it does not guarantee observation of a stored flag. -/
namespace Coder.System.CancelWindow
open Lifecycle AccountedGoal ParkedDriver

@[coder_level 2] structure State where
  frame : Frame
  closed : Bool := true
  flag : Bool := false

@[coder_level 2] inductive Event where
  | drive (a : Action)
  | retire
  | reset
  | signal (p : Goal.Packet) (busySample : Bool)

@[coder_level 2] def permits (s : State) (p : Goal.Packet) (busy : Bool) : Bool :=
  busy && !s.closed && s.frame.phase == .busy && s.frame.driver.slot == some p.key

@[coder_level 3] def step (s : State) : Event → State
  | .drive e =>
    let f := ParkedDriver.step s.frame e
    let launch := s.frame.phase != .busy && f.phase == .busy
    ⟨f, f.phase != .busy || (!launch && s.closed), if launch then false else s.flag⟩
  | .retire => {s with closed := true}
  | .reset => {s with flag := false}
  | .signal p b => {s with flag := s.flag || permits s p b}

@[coder_level 3] def run (s : State) (xs : List Event) := xs.foldl step s

@[coder_level 2] def project : Event → Option Action
  | .drive e => some e
  | _ => none

@[coder_level 3] theorem erase (s : State) (xs : List Event) :
    (run s xs).frame = ParkedDriver.run s.frame (xs.filterMap project) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    change (run (step s a) xs).frame = _
    rw [ih]
    cases a <;> rfl

variable {s : State} {p : Goal.Packet} {i : Nat}

@[coder_level 3] theorem raises (ok : Sound i s.frame) (b : Bool)
    (fresh : s.flag = false) (set : (step s (.signal p b)).flag) :
    b ∧ s.closed = false ∧ s.frame.phase = .busy ∧
    p.key = Goal.identity s.frame.driver.book.localState ∧
    (step s (.signal p b)).frame = s.frame := by
  simp [step,fresh,permits] at set
  exact ⟨set.1.1.1,set.1.1.2,set.1.2,ok.1.2 _ set.2,rfl⟩

-- A closed latch can only reopen on a real new start. A later reset of
-- the shared flag does not reopen the old latch, even after resume.
@[coder_level 3] theorem newer (s : State) (e : Event) (shut : s.closed)
    (opened : (step s e).closed = false) :
    s.frame.driver.book.localState.run < (step s e).frame.driver.book.localState.run ∧
    (step s e).flag = false := by
  cases e with
  | drive a =>
    have h : s.frame.phase ≠ .busy ∧ (ParkedDriver.step s.frame a).phase = .busy := by
      simpa [step,shut,and_comm,and_left_comm,and_assoc] using opened
    refine ⟨?_,by simp [step,h]⟩
    change _ < (ParkedDriver.step s.frame a).driver.book.localState.run
    obtain ⟨free,hit⟩ := h
    cases a with
    | direct c x cap =>
      have rise := (launch _ c x cap free hit).2.2.2.2.2.1
      exact rise ▸ Nat.lt_succ_self _
    | acquire l => cases l <;> simp [ParkedDriver.step,route] at hit <;> split at hit <;> simp_all
    | deliver o x => cases m : s.frame.mail <;> simp [ParkedDriver.step,route,free,m] at hit <;> split at hit <;> simp_all
    | release => simp [ParkedDriver.step,route] at hit; split at hit <;> simp_all
    | _ => simp [ParkedDriver.step,route,free] at hit
  | _ => simp [step,shut] at opened

@[coder_level 3] theorem retired (ok : Sound i s.frame) (shut : s.closed)
    (old : p.key.run ≤ s.frame.driver.book.localState.run) (xs : List Event) (b : Bool) :
    let t := run s xs
    permits t p b = false ∧ step t (.signal p b) = t := by
  have progress (s : State) (ok : Sound i s.frame)
      (h : p.key.run < s.frame.driver.book.localState.run ∨
        p.key.run ≤ s.frame.driver.book.localState.run ∧ s.closed) :
      let t := run s xs
      Sound i t.frame ∧ (p.key.run < t.frame.driver.book.localState.run ∨
        p.key.run ≤ t.frame.driver.book.localState.run ∧ t.closed) := by
    induction xs generalizing s with
    | nil => exact ⟨ok,h⟩
    | cons e xs ih =>
      have safe : Sound i (step s e).frame := by
        cases e with
        | drive a => exact preserve ok a
        | _ => exact ok
      have mono : s.frame.driver.book.localState.run ≤ (step s e).frame.driver.book.localState.run := by
        cases e with
        | drive a => exact (history ok.1 [a]).2.2.2.1.2.2.1
        | _ => exact Nat.le_refl _
      apply ih _ safe
      rcases h with younger | ⟨prior,off⟩
      · exact .inl (Nat.lt_of_lt_of_le younger mono)
      cases state : (step s e).closed with
      | true => exact .inr ⟨Nat.le_trans prior mono,rfl⟩
      | false => exact .inl (Nat.lt_of_le_of_lt prior (newer s e off state).1)
  intro t
  obtain ⟨safe,bound⟩ := progress s ok (.inr ⟨old,shut⟩)
  have no : permits t p b = false := by
    rcases bound with inc | ⟨_,off⟩
    · have lost : t.frame.driver.slot ≠ some p.key := by
        intro eq
        exact (Nat.ne_of_lt inc) (congrArg Goal.Token.run (safe.1.2 _ eq))
      simp [permits,lost]
    · change t.closed = true at off
      simp [permits,off]
  exact ⟨no,by simp [step,no]⟩

-- Exercise both linearizations and a reset on the same shared flag. The
-- first packet remains usable as a command after cancellation has closed.
@[coder_level 3] theorem race :
    let s : State := ⟨Controls.waiting,false,false⟩
    let note := Event.signal Controls.packet true
    let drop := step s .retire
    let u := run drop [.drive (.reply ⟨⟨7,1,1,1⟩,DelayedReplay.receipt true⟩),
      .drive (.park false),.drive .release,.drive (.acquire .current),.drive Controls.pause]
    let fresh := run u [.drive .release,.drive (.acquire .current),.drive (.direct .resume {} none)]
    (step s note).flag ∧ step s (.signal Controls.packet false) = s ∧
    step drop note = drop ∧ (run s [note,.retire,.reset,note]).flag = false ∧
    u.frame.driver.book.localState.goal.map (·.status) = some .paused ∧
    u.frame.driver.slot = none ∧ fresh.frame.phase = .busy ∧ fresh.closed = false ∧
    fresh.frame.driver.book.localState.run = 2 ∧ step fresh note = fresh := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Coder.System.CancelWindow
