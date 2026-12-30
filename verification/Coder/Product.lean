import Coder.System.Levels
import Coder.Design
import Coder.Faults
import Coder.Retry
import Coder.Startup

/- One standalone task across process boundaries. Each launch supplies a new
   user message and an HTTP environment, including surplus responses to detect
   requests after a terminal outcome. A retry has zero delay and one credit
   per model call. The work directory and saved history survive every exit. -/
namespace Coder.Product

@[coder_level 0] inductive Event
  | answer | empty | bash | overload | quota | incomplete

@[coder_level 0] def Event.code : Event → Nat
  | .answer => 1
  | .empty => 2
  | .bash => 3
  | .overload => 4
  | .quota => 5
  | .incomplete => 6

@[coder_level 1] structure Launch where
  busy : Bool
  allow : Bool
  limit : Nat
  events : List Event

@[coder_level 1] structure Progress where
  state : Design.State := Design.start false
  requests : Nat := 0
  retries : Nat := 0
  credit : Bool := true

@[coder_level 3] def retrying (p : Progress) (e : Event) : Bool :=
  let retry := fun kind =>
    Faults.retryable [kind] (some 0) &&
    Retry.next .stream false false true p.credit false == .stream
  match e with
    | .overload => retry .capacity
    | .quota => retry .quota
    | _ => false

@[coder_level 3] def advance (l : Launch) (p : Progress) (e : Event) : Progress :=
  if p.state.turn.status ≠ .running ∨ p.state.turn.calls ≥ l.limit then p else
  if retrying p e then
    { p with requests := p.requests + 1, retries := p.retries + 1, credit := false }
  else
    let reply := match e with
      | .answer => some Agent.Reply.answer
      | .empty => some .empty
      | .bash => some .bash
      | .incomplete => some .incomplete
      | .overload | .quota => none
    ⟨Design.step l.limit l.allow p.state ⟨false, reply⟩, p.requests + 1, p.retries, true⟩

def drive (l : Launch) : Progress :=
  if Startup.openTask l.busy true = .accepted then l.events.foldl (advance l) {} else {}

@[coder_level 3] theorem bounded (l : Launch) : Agent.Valid l.limit l.allow (drive l).state.turn := by
  have init : Design.Valid l.limit l.allow (Design.start false) := by
    simpa using Design.valid_history l.limit l.allow false []
  have aux (es : List Event) (p : Progress) (h : Design.Valid l.limit l.allow p.state) :
      Design.Valid l.limit l.allow (es.foldl (advance l) p).state := by
    induction es generalizing p with
    | nil => exact h
    | cons e es ih =>
      apply ih
      unfold advance
      split
      · exact h
      · split
        · exact h
        · exact Design.preserves _ _ _ _ h
  unfold drive
  split
  · exact (aux l.events {} init).2
  · exact init.2

@[coder_level 1] structure Saved where
  prompts : List Nat := []
  status : Agent.Status := .running
  calls : Nat := 0
  tools : Nat := 0
  runs : Nat := 0

@[coder_level 0] abbrev Disk := Startup.Disk Saved

def save (d : Disk) (i : Nat) (l : Launch) : Disk :=
  let t := (drive l).state.turn
  let s := d.data
  Startup.commit d ⟨s.prompts ++ [i], t.status, s.calls + t.calls,
    s.tools + t.tools, s.runs + t.runs⟩ (Startup.openTask l.busy true)

@[coder_level 2] theorem locked (d : Disk) (i : Nat) (l : Launch) (h : l.busy = true) :
    save d i l = d ∧ (drive l).requests = 0 := by
  simp [save, drive, h, Startup.openTask, Startup.commit]

theorem denied (d : Disk) (i : Nat) (l : Launch) (h : l.allow = false) :
    (save d i l).data.runs = d.data.runs := by
  have noRuns := (bounded l).2.2.2.1 h
  cases b : l.busy <;> simp [save, b, noRuns, Startup.openTask, Startup.commit]

@[coder_level 2] theorem history (d : Disk) (xs : List (Nat × Launch)) :
    (xs.foldl (fun s x => save s x.1 x.2) d).data.prompts =
      d.data.prompts ++ (xs.filter (fun x => !x.2.busy)).map Prod.fst := by
  induction xs generalizing d with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    cases b : x.2.busy <;> simp [b, save, Startup.openTask, Startup.commit]

@[coder_level 1] def journey : List Launch := [
  ⟨true, true, 1, [.bash]⟩,
  ⟨false, false, 1, [.answer, .bash]⟩,
  ⟨true, false, 1, [.answer]⟩,
  ⟨false, true, 2, [.overload, .bash, .overload, .answer]⟩,
  ⟨false, false, 2, [.bash, .answer]⟩,
  ⟨false, true, 2, [.quota, .bash]⟩,
  ⟨false, true, 2, [.incomplete, .answer]⟩,
  ⟨false, false, 4, [.empty, .empty, .empty, .answer]⟩,
  ⟨false, true, 1, [.bash, .answer]⟩,
  ⟨false, true, 2, [.overload, .overload, .bash]⟩,
  ⟨false, false, 2, [.empty, .answer]⟩]

-- Every accepted script reaches an observable process exit.
theorem complete : journey.all (fun l => l.busy || (drive l).state.turn.status != .running) =
    true := by decide

@[coder_level 0] def statusCode : Agent.Status → Nat
  | .running => 0
  | .done => 1
  | .error => 2
  | .exhausted => 3

@[coder_level 3] def observe (i : Nat) (l : Launch) (s : Saved) : List Nat :=
  let p := drive l
  let exitCode := if l.busy then 2 else if s.status = .error then 1 else 0
  let result := if l.busy then 2 else statusCode s.status
  let prompts := s.prompts.length :: s.prompts
  [i, exitCode, result, statusCode s.status, p.requests, p.retries, s.calls, s.tools, s.runs,
    s.runs] ++ prompts ++ (List.replicate p.requests (l.allow.toNat :: prompts)).flatten

def runs : List (List Nat) :=
  (journey.zipIdx.foldl (fun (d, rows) (l, i) =>
    let next := save d i l
    (next, rows ++ [observe i l next.data])) ((⟨{}, false⟩ : Disk), [])).2

@[coder_level 0] def inputs := journey.map fun l =>
  [l.busy.toNat, l.allow.toNat, l.limit] ++ l.events.map Event.code

end Coder.Product
