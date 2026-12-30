import Coder.System.ParkedDriver

/-! The terminal can retain its last published snapshot through further
writer steps. Its busy indicator is a separate update, not authority.
Only the normalized stop channel is tracked. Ordinary drafts and resolved
messages do not become stops; their effects are outside this projection.
A take consumes one delivery even on failure. The driver supplies the
serialized work stream and lock results; see ParkedDriver for lease order. -/
namespace Coder.System.GoalMailbox
open Lifecycle AccountedGoal _root_.Coder.System.Goal

@[coder_level 2] structure State where
  writer : Driver
  shown : Option Driver := none
  busy : Bool := false
  mail : List Packet := []

@[coder_level 2] inductive Action where
  | work (a : Proposal)
  | publish
  | indicator (busy : Bool)
  | key (localStop : Option BusyGoal.Verb)
  | take (operand : Option BusyGoal.Verb) (held : Bool) (checks : Checks)

@[coder_level 2] def start (i : Nat) : State := {writer := Goal.initial i}

-- Capture is the packet projection, not the cancellation bit of Goal.panel.
@[coder_level 2] def put (s : State) : Action → Option Packet
  | .key (some v) => s.shown.bind (fun d => capture d v)
  | _ => none

@[coder_level 2] def cancel (s : State) (a : Action) := s.busy && (put s a).isSome

@[coder_level 2] def pop (s : State) : Action → Option Packet
  | .take .. => s.mail.head?
  | _ => none

@[coder_level 3] def post (s : State) : Action → Option Goal.Input
  | .work a => some (.work a)
  | .take o l x => s.mail.head?.bind (fun p => Goal.dispatch s.writer p o l x)
  | _ => none

@[coder_level 3] def step (s : State) (e : Action) : State :=
  { writer := match post s e with | none => s.writer | some a => Goal.step s.writer a
    shown := match e with | .publish => some s.writer | _ => s.shown
    busy := match e with | .indicator b => b | _ => s.busy
    mail := match e with | .take .. => s.mail.tail | _ => s.mail ++ (put s e).toList }

@[coder_level 3] def run (s : State) (xs : List Action) := xs.foldl step s

@[coder_level 3] def collect {α : Type} (f : State → Action → Option α) (s : State) :
    List Action → List α
  | [] => []
  | e :: es => (f s e).toList ++ collect f (step s e) es

@[coder_level 3] theorem project (s : State) (xs : List Action) :
    (run s xs).writer = execute s.writer (collect post s xs) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    change (run (step s a) xs).writer = _
    rw [ih,collect]
    unfold execute
    rw [List.foldl_append]
    congr 1
    simp only [step]
    cases post s a <;> rfl

@[coder_level 2] theorem transfer (s : State) (a : Action) :
    s.mail ++ (put s a).toList = (pop s a).toList ++ (step s a).mail := by
  cases a <;> cases h : s.mail <;> simp [step,put,pop,h]

@[coder_level 3] theorem fifo (s : State) (xs : List Action) :
    s.mail ++ collect put s xs = collect pop s xs ++ (run s xs).mail := by
  induction xs generalizing s with
  | nil => simp [collect,run]
  | cons a xs ih =>
    rw [collect,collect,← List.append_assoc,transfer,List.append_assoc,ih,List.append_assoc]
    rfl

variable {s : State} {p : Packet} {d : Driver} {v : BusyGoal.Verb}

@[coder_level 2] theorem both (view : s.shown = some d) (tag : capture d v = some p)
    (b : Bool) :
    let t := {s with busy := b}
    put t (.key (some v)) = some p ∧ cancel t (.key (some v)) = b ∧
    step t (.key (some v)) = {t with mail := s.mail ++ [p]} := by
  simp [put,cancel,view,tag,step,post]

@[coder_level 2] theorem published (s : State) (xs : List Action)
    (view : (run s xs).shown = some d) :
    s.shown = some d ∨ ∃ pre gap, xs = pre ++ .publish :: gap ∧ (run s pre).writer = d := by
  induction xs generalizing s with
  | nil => exact .inl view
  | cons a xs ih =>
    rcases ih (step s a) view with old | ⟨pre,gap,eq,src⟩
    · cases a with
      | publish => exact .inr ⟨[],xs,rfl,Option.some.inj old⟩
      | _ => exact .inl old
    · exact .inr ⟨a :: pre,gap,by rw [eq]; rfl,src⟩

@[coder_level 2] theorem typed (s : State) (xs : List Action) (sent : p ∈ collect put s xs) :
    ∃ pre v gap d, xs = pre ++ .key (some v) :: gap ∧
      (run s pre).shown = some d ∧ capture d v = some p := by
  induction xs generalizing s with
  | nil => simp [collect] at sent
  | cons a xs ih =>
    rw [collect,List.mem_append] at sent
    rcases sent with here | later
    · cases a with
      | key k =>
        cases k with
        | none => simp [put] at here
        | some v =>
          cases h : s.shown with
          | none => simp [put,h] at here
          | some d => exact ⟨[],v,xs,d,rfl,h,by simpa [put,h] using here⟩
      | _ => simp [put] at here
    obtain ⟨pre,v,gap,d,eq,src⟩ := ih _ later
    exact ⟨a :: pre,v,gap,d,by rw [eq]; rfl,src⟩

@[coder_level 3] theorem origin (i : Nat) (xs : List Action) (mem : p ∈ (run (start i) xs).mail) :
    ∃ pre wait v gap, xs = pre ++ .publish :: (wait ++ .key (some v) :: gap) ∧
      let d := (run (start i) pre).writer
      (run (start i) (pre ++ .publish :: wait)).shown = some d ∧ capture d v = some p := by
  have sent : p ∈ collect put (start i) xs := by
    have h := fifo (start i) xs
    rw [show (start i).mail = [] from rfl,List.nil_append] at h
    rw [h,List.mem_append]
    exact .inr mem
  obtain ⟨head,v,gap,d,eq,view,tag⟩ := typed _ _ sent
  rcases published _ _ view with bad | ⟨pre,wait,split,src⟩
  · contradiction
  subst head d
  exact ⟨pre,wait,v,gap,by simp [eq],view,tag⟩

@[coder_level 3] theorem authorized (i : Nat) (xs : List Action) (o : Option BusyGoal.Verb)
    (l : Bool) (x : Checks) (a : Goal.Input)
    (hit : post (run (start i) xs) (.take o l x) = some a) :
    let s := run (start i) xs
    let u := step s (.take o l x)
    ∃ pre wait v gap p tail,
      xs = pre ++ .publish :: (wait ++ .key (some v) :: gap) ∧
      s.mail = p :: tail ∧ u.mail = tail ∧
      let d := (run (start i) pre).writer
      (run (start i) (pre ++ .publish :: wait)).shown = some d ∧
      capture d v = some p ∧ p.key.owner = i ∧ o = some v ∧ l ∧ a = .delayed p.key v true x ∧
      GuardedBusy.agrees p.intent s.writer.book.localState ∧
      s.writer.book.localState.pending = false ∧
      u.writer.book = advance s.writer.book (commandFor v x) ∧
      u.writer.book.meter.bill = s.writer.book.meter.bill ∧ Bound i u.writer ∧
      ∀ later other locked y, Goal.dispatch (run u later).writer p other locked y = none := by
  intro s u
  change post s (.take o l x) = some a at hit
  cases q : s.mail with
  | nil => simp [post,q] at hit
  | cons p tail =>
    have sent : Goal.dispatch s.writer p o l x = some a := by simpa [post,q] using hit
    obtain ⟨pre,wait,v,gap,eq,view,tag⟩ := origin (p := p) i xs (by change p ∈ s.mail; simp [q])
    let base := run (start i) pre
    let rest := Action.publish :: (wait ++ .key (some v) :: gap)
    have path : s = run base rest := by simp [s,run,eq,base,rest]
    have same : u.writer = receivePacket s.writer p o l x := by
      simp [u,step,hit,receivePacket,sent]
    refine ⟨pre,wait,v,gap,p,tail,eq,rfl,by simp [u,step,q],view,tag,?_⟩
    have past : execute (Goal.initial i) (collect post (start i) pre) = base.writer :=
      (project (start i) pre).symm
    have now : execute (execute (Goal.initial i) (collect post (start i) pre))
        (collect post base rest) = s.writer := by rw [past,← project,← path]
    have result := crossing (i := i) (collect post (start i) pre) (collect post base rest)
      v p o l x a (by rw [past]; exact tag) (by rw [now]; exact sent)
    dsimp only at result
    rw [now,← same] at result
    obtain ⟨_,operand,held,event,agrees,free,owner,book,bill,safe,gone⟩ := result
    refine ⟨owner,operand,held,event,agrees,free,book,bill,safe,?_⟩
    intro later other locked y
    rw [project]
    exact gone _ _ _ _

@[coder_level 2] theorem drop (s : State) (o : Option BusyGoal.Verb) (x : Checks) :
    step s (.take o false x) = {s with mail := s.mail.tail} := by
  cases q : s.mail <;> simp [step,post,q,Goal.dispatch,admits]

namespace Controls

@[coder_level 2] def showing : State := run (start 7) [
  .work ⟨none,.command (.replace ⟨9,13⟩ (some 100) .plain) {}⟩,.publish]

@[coder_level 2] def first : Action := .key (some .pause)
@[coder_level 2] def second : Action := .key (some .clear)
@[coder_level 2] def stop : Action := .work ⟨none,.stop false⟩

-- The screen lags through parking. The two verbs target the same run.
@[coder_level 2] def two : State := run showing [first,.indicator true,stop,second]

@[coder_level 3] theorem windows :
    let again := step showing (.indicator true)
    let t := step two (.take (some .pause) true {})
    let dropOne := step two (.take (some .pause) false {})
    let reload := step dropOne (.work ⟨none,.reopen⟩)
    let clear := Action.take (some .clear) true {}
    cancel showing first = false ∧ cancel again first ∧ put showing first = put again first ∧
    put showing first = some ParkedDriver.Controls.packet ∧ put again (.key none) = none ∧
    two.mail.length = 2 ∧ t.mail.length = 1 ∧ t.writer.slot = none ∧
    t.writer.book.localState.goal.map (·.status) = some .paused ∧
    post t clear = none ∧ (step t clear).mail = [] ∧ dropOne.writer = two.writer ∧
    (step dropOne clear).writer.book.localState.goal = none ∧
    post reload clear = none ∧ (step reload clear).writer = reload.writer := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Controls
end Coder.System.GoalMailbox
