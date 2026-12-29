import Coder.System.CancelWindow

/-! Join the asynchronous terminal FIFO to one serialized driver. Admission of
one command is split into reclaim and dispatch. A lock attempt targets the
head already present at reclaim, never a stop typed after reclaim. A queued
packet does not itself stop dispatch: the busy flag can lag the active view.
A writer reload is the parked-driver abstraction (not a second writer). -/
namespace Coder.System.LeasedMail
open Lifecycle AccountedGoal ParkedDriver


@[coder_level 2] structure State where
  box : GoalMailbox.State
  phase : Phase := .idle
  reserved : Bool := false

@[coder_level 2] inductive Action where
  | publish
  | indicator (b : Bool)
  | key (v : Option BusyGoal.Verb)
  | acquire (lease : Lease)
  | direct (c : Command) (x : Checks) (cap : Option Nat)
  | issue (permit : Bool) (cap : Option Nat)
  | reply (r : Reply Session.Receipt)
  | park (b : Bool)
  | release
  | deliver (o : Option BusyGoal.Verb) (x : Checks)

@[coder_level 2] def start (i : Nat) : State := ⟨GoalMailbox.start i,.idle,false⟩

@[coder_level 2] def frame (s : State) : Frame :=
  ⟨s.box.writer,s.phase,if s.reserved then s.box.mail.head? else none⟩

@[coder_level 2] def action : Action → Option ParkedDriver.Action
  | .publish | .indicator .. | .key .. => none
  | .acquire l => some (.acquire l)
  | .direct c x cap => some (.direct c x cap)
  | .issue b cap => some (.issue b cap)
  | .reply r => some (.reply r)
  | .park b => some (.park b)
  | .release => some .release
  | .deliver o x => some (.deliver o x)

@[coder_level 3] def cut (s : State) (a : Action) :=
  match action a with
  | none => frame s
  | some e => ParkedDriver.step (frame s) e

@[coder_level 3] def offer (s : State) : Action → Option GoalMailbox.Action
  | .publish => some .publish
  | .indicator b => some (.indicator b)
  | .key v => some (.key v)
  | .acquire l => if s.phase != .idle then none else match l with
    | .failed => some (.take none false {})
    | .current => none
    | .reloaded => some (.work ⟨none,.reopen⟩)
  | .direct c x cap => if s.phase == .ready && !(frame s).mail.isSome then
      some (.work ⟨cap,.command c x⟩) else none
  | .issue b cap => if s.phase == .busy && (frame s).mail.isNone then
      some (.work ⟨cap,.dispatch b⟩) else none
  | .reply r => if s.phase == .busy then some (.work ⟨none,.reply r⟩) else none
  | .park b => if s.phase == .busy && !s.box.writer.book.localState.pending then
      some (.work ⟨none,.stop b⟩) else none
  | .release => none
  | .deliver o x => if s.phase == .ready && s.reserved then some (.take o true x) else none

@[coder_level 3] def step (s : State) (a : Action) : State :=
  let next := (cut s a).phase
  { box := match offer s a with | none => s.box | some m => GoalMailbox.step s.box m
    phase := next
    reserved := next == .ready && (if s.phase == .idle then !s.box.mail.isEmpty else s.reserved) }

@[coder_level 3] def run (s : State) (xs : List Action) := xs.foldl step s

@[coder_level 3] def stream (s : State) : List Action → List GoalMailbox.Action
  | [] => []
  | a :: xs => (offer s a).toList ++ stream (step s a) xs

@[coder_level 3] theorem project (s : State) (xs : List Action) :
    (run s xs).box = GoalMailbox.run s.box (stream s xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    change (run (step s a) xs).box = _
    rw [ih,stream]
    simp only [GoalMailbox.run,List.foldl_append]
    congr 1
    unfold step
    cases offer s a <;> rfl

@[coder_level 3] theorem same_writer (s : State) (a : Action) :
    (step s a).box.writer = (cut s a).driver := by
  cases a with
  | acquire l =>
    cases l <;> by_cases idle : s.phase = .idle <;>
      simp [step,offer,idle,cut,action,ParkedDriver.step,frame,route,GoalMailbox.step,GoalMailbox.post]
    cases s.box.mail <;> simp [Goal.dispatch]
  | deliver o x =>
    cases p : s.phase <;> cases h : s.reserved <;> cases q : s.box.mail <;>
      simp [step,offer,cut,action,ParkedDriver.step,frame,route,p,h,q,GoalMailbox.step,GoalMailbox.post]
    rfl
  | direct _ _ _ | issue _ _ =>
    cases p : s.phase <;> cases h : s.reserved <;> cases q : s.box.mail <;>
      simp [step,offer,cut,action,ParkedDriver.step,frame,route,p,h,q,GoalMailbox.step,GoalMailbox.post]
  | park b =>
    cases p : s.phase <;> cases debt : s.box.writer.book.localState.pending <;>
      simp [step,offer,cut,action,ParkedDriver.step,frame,route,p,debt,GoalMailbox.step,GoalMailbox.post]
  | _ => cases p : s.phase <;>
      simp [step,offer,cut,action,ParkedDriver.step,frame,route,p,GoalMailbox.step,GoalMailbox.post]


@[coder_level 3] theorem preserve {i : Nat} {s : State} (h : Sound i (frame s)) (a : Action) :
    Sound i (frame (step s a)) := by
  have ok : Sound i (cut s a) := by
    unfold cut
    cases action a with
    | none => exact h
    | some e => exact ParkedDriver.preserve h e
  simp only [Sound,frame,same_writer]
  exact ok

@[coder_level 3] theorem history {i : Nat} {s : State} (h : Sound i (frame s)) (xs : List Action) :
    let t := run s xs
    let ms := stream s xs
    let es := GoalMailbox.collect GoalMailbox.post s.box ms
    let replies := Lifecycle.replies decode s.box.writer.book.localState (events s.box.writer.book
      (Goal.script s.box.writer es))
    Sound i (frame t) ∧ t.box.writer = Goal.execute s.box.writer es ∧
    s.box.mail ++ GoalMailbox.collect GoalMailbox.put s.box ms = GoalMailbox.collect GoalMailbox.pop s.box ms ++ t.box.mail ∧
    (replies.map Reply.key).Nodup ∧ (∀ r ∈ replies, r.key.owner = i) ∧
    t.box.writer.book.meter.bill = (replies.map fun r => r.payload.call).foldl
      Accounting.record s.box.writer.book.meter.bill := by
  intro t ms es replies
  have ok (s : State) (h : Sound i (frame s)) : Sound i (frame (run s xs)) := by
    induction xs generalizing s with
    | nil => exact h
    | cons a xs ih => exact ih _ (preserve h a)
  have endBox : t.box = GoalMailbox.run s.box ms := project _ _
  have writer : t.box.writer = Goal.execute s.box.writer es := by rw [endBox]; exact GoalMailbox.project _ _
  refine ⟨ok s h,writer,by rw [endBox]; exact GoalMailbox.fifo _ _,?_⟩
  rw [writer]
  obtain ⟨_,_,_,nd,own,bill,_⟩ := Goal.history (s := s.box.writer) h.1 es
  exact ⟨nd,own,bill⟩

end Coder.System.LeasedMail
