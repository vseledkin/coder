import Coder.System.GoalOnce

/-! Provenance of the current objective revision, separately from the run
that last resumed it. Positions are in the original Goal.Input word, not
in the filtered proposal list. Count committed writes, not changed bytes. -/
namespace Coder.System.RevisionSource
open Lifecycle AccountedGoal _root_.Coder.System.Goal

@[coder_level 0] def view (s : State) : Option (Nat × Option Nat) :=
  s.goal.map fun g => (g.objective,g.budget)

-- Include the exact usage and budget at installation. A completed edit
-- relaunches but does not reset usage. Clearing absence still commits.
@[coder_level 1] def Installs (s : State) (c : Command) (v : Verdict) (t : State) : Prop :=
  match c with
  | .clear => v = .saved ∧ t.goal = none
  | .replace text budget _ => v = .started ∧
      t.goal = some ⟨text.label,.active,budget,0,1⟩
  | .edit (some text) => ∃ g, s.goal = some g ∧
      if g.status = .complete then v = .started ∧
        t.goal = some {g with objective := text.label,status := .active,turn := 1}
      else v = .saved ∧ t.goal = some {g with objective := text.label}
  | _ => False

@[coder_level 1] theorem install (s : State) (c : Command) (x : Checks)
    (revising : revises c) (hit : (command s c x).1 = .started ∨ (command s c x).1 = .saved) :
    s.pending = false ∧ x.persist ∧ Installs s c (command s c x).1 (command s c x).2 := by
  cases c <;> simp [revises] at revising
  case edit t =>
    cases t with
    | none => contradiction
    | some t =>
      cases old : s.goal with
      | none => simp [command,inFlight,old] at hit; grind
      | some g =>
        refine ⟨?_,?_,g,old,?_⟩ <;>
          simp [command,inFlight,old,launch,store] at hit ⊢ <;> grind
  all_goals simp [command,inFlight,launch,store,Installs] at hit ⊢ <;> grind (splits := 16)

-- The contribution is computed from admission and command verdict alone,
-- never from the difference in revision or from comparing objectives.
@[coder_level 1] def contribution (s : State) : Event Session.Receipt → Nat
  | .command c x => if (command s c x).1 = .started ∨ (command s c x).1 = .saved
      then (revises c).toNat else 0
  | _ => 0

@[coder_level 3] def delta (s : Driver) (e : Input) : Nat :=
  match Goal.route s e with
  | none => 0
  | some (a,_) => contribution s.book.localState (authorize s.book.meter a)

@[coder_level 3] def count (s : Driver) : List Input → Nat
  | [] => 0
  | e :: xs => delta s e + count (Goal.step s e) xs

@[coder_level 3] theorem single (s : Driver) (e : Input) :
    (Goal.step s e).book.localState.revision = s.book.localState.revision + delta s e := by
  unfold Goal.step delta
  cases Goal.route s e with
  | none => rfl
  | some pair =>
    obtain ⟨a,b⟩ := pair
    simp only [Goal.commit,advance]
    cases ev : authorize s.book.meter a with
    | command c x => exact (versions s.book.localState c x).2.1
    | _ => simp [contribution,Lifecycle.next,Lifecycle.apply,send,receive,park] <;> grind

@[coder_level 3] theorem tally (s : Driver) (xs : List Input) :
    (Goal.execute s xs).book.localState.revision = s.book.localState.revision + count s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih =>
    change (Goal.execute (Goal.step s e) xs).book.localState.revision = _
    rw [ih,single,count,Nat.add_assoc]

-- Same revision implies the same optional objective AND token budget.
-- The converse fails on identical edits and on repeated tombstones.
@[coder_level 2] theorem fixed (s : State) (a : Event Session.Receipt)
    (same : (next decode s a).revision = s.revision) : view (next decode s a) = view s := by
  cases a with
  | command c x =>
    cases c <;> cases h : s.goal <;>
      simp only [Lifecycle.next,Lifecycle.apply,command,inFlight,h,launch,store] at same ⊢
    all_goals repeat' split at same
    all_goals simp_all [view]
    all_goals split <;> simp [h]
  | dispatch ok =>
    cases h : s.goal <;> simp [view,Lifecycle.next,Lifecycle.apply,send,h] <;> grind
  | reply r =>
    simp only [Lifecycle.next,Lifecycle.apply,receive]
    split
    · cases h : s.goal <;> simp [view,h,Goal.settle] <;> grind
    · rfl
  | stop b | reopen =>
    cases h : s.goal <;> simp [view,Lifecycle.next,Lifecycle.apply,park,h,Goal.reopen] <;> grind

variable {s : Driver} {n : Nat} {e : Input}

@[coder_level 3] theorem stable (s : Driver) (xs : List Input)
    (same : (Goal.execute s xs).book.localState.revision = s.book.localState.revision) :
    view (Goal.execute s xs).book.localState = view s.book.localState := by
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih =>
    change (Goal.execute (Goal.step s e) xs).book.localState.revision = _ at same
    have eq : (Goal.step s e).book.localState.revision = s.book.localState.revision := by
      have one := single s e
      have more := tally (Goal.step s e) xs
      omega
    refine (ih (Goal.step s e) (same.trans eq.symm)).trans ?_
    unfold Goal.step at eq ⊢
    cases h : Goal.route s e with
    | none => rfl
    | some pair =>
      rw [h] at eq
      exact fixed _ (authorize s.book.meter pair.1) eq

-- A candidate only has to commit this revision. It need not be the
-- latest command, have distinct text, or satisfy any suffix condition.
@[coder_level 3] def Writes (s : Driver) (e : Input) (n : Nat) : Prop :=
  delta s e ≠ 0 ∧ (Goal.step s e).book.localState.revision = n

@[coder_level 3] theorem committed (h : Writes s e n) :
    n = s.book.localState.revision + 1 ∧
    ∃ a consume c x, Goal.route s e = some (a,consume) ∧
      authorize s.book.meter a = .command c x ∧ revises c ∧
      s.book.localState.pending = false ∧ x.persist ∧
      (result s.book a = .started ∨ result s.book a = .saved) ∧
      Installs s.book.localState c (result s.book a) (Goal.step s e).book.localState := by
  obtain ⟨yes,rfl⟩ := h
  rw [single]
  unfold delta at yes ⊢
  cases r : Goal.route s e with
  | none => simp [r] at yes
  | some pair =>
    obtain ⟨a,b⟩ := pair
    cases ev : authorize s.book.meter a with
    | command c x =>
      simp only [r,ev,contribution] at yes ⊢
      split at yes
      · rename_i hit
        have rev : revises c := by cases h : revises c <;> simp_all
        obtain ⟨free,saved,put⟩ := install _ _ _ rev hit
        refine ⟨by simp [hit,rev],a,b,c,x,rfl,ev,rev,free,saved,?_⟩
        simp only [result,Goal.step,r,Goal.commit,advance,Lifecycle.next,ev,Lifecycle.apply]
        exact ⟨hit,put⟩
      · contradiction
    | _ => simp [r,ev,contribution] at yes

@[coder_level 3] theorem locate (s : Driver) (xs : List Input)
    (low : s.book.localState.revision < n)
    (high : n ≤ (Goal.execute s xs).book.localState.revision) :
    ∃ pre a post, xs = pre ++ a :: post ∧ Writes (Goal.execute s pre) a n := by
  induction xs generalizing s with
  | nil => exact (Nat.not_le_of_lt low high).elim
  | cons a xs ih =>
    by_cases before : (Goal.step s a).book.localState.revision < n
    · obtain ⟨pre,e,post,pos,hit⟩ := ih _ before high
      exact ⟨a :: pre,e,post,by rw [pos]; rfl,hit⟩
    have change : delta s a ≠ 0 := by have := single s a; omega
    have bump := (committed (s := s) (e := a) ⟨change,rfl⟩).1
    exact ⟨[],a,xs,rfl,change,show (Goal.step s a).book.localState.revision = n by omega⟩

@[coder_level 3] theorem later (h : Writes s e n) (gap : List Input) (other : Input) :
    ¬ Writes (Goal.execute (Goal.step s e) gap) other n := by
  intro next
  have endRev := h.2
  have up := tally (Goal.step s e) gap
  have bump := (committed next).1
  omega

@[coder_level 3] theorem unique {a b : Input} {left right head rest : List Input}
    (eq : left ++ a :: right = head ++ b :: rest)
    (first : Writes (Goal.execute s left) a n) (second : Writes (Goal.execute s head) b n) :
    left = head ∧ a = b ∧ right = rest := by
  rcases List.append_eq_append_iff.mp eq with ⟨gap,rfl,tail⟩ | ⟨gap,rfl,tail⟩
  · cases gap with
    | nil => simp at tail; exact ⟨by simp,tail⟩
    | cons x xs =>
      obtain ⟨rfl,_⟩ := List.cons.inj tail
      unfold Goal.execute at second
      rw [List.foldl_append,List.foldl_cons] at second
      exact (later first xs b second).elim
  · cases gap with
    | nil => simp at tail; exact ⟨by simp,tail.1.symm,tail.2.symm⟩
    | cons x xs =>
      obtain ⟨rfl,_⟩ := List.cons.inj tail
      unfold Goal.execute at first
      rw [List.foldl_append,List.foldl_cons] at first
      exact (later second xs a first).elim

@[coder_level 3] theorem interval (s : Driver) (xs : List Input)
    (same : (Goal.execute s xs).book.localState.revision = s.book.localState.revision)
    (left right : List Input) (eq : xs = left ++ right) :
    let u := Goal.execute s left
    u.book.localState.revision = s.book.localState.revision ∧
    view u.book.localState = view s.book.localState ∧ count s left = 0 := by
  subst xs
  unfold Goal.execute at same
  rw [List.foldl_append] at same
  change (Goal.execute (Goal.execute s left) right).book.localState.revision = _ at same
  have a := tally s left
  have b := tally (Goal.execute s left) right
  have here : (Goal.execute s left).book.localState.revision = s.book.localState.revision := by omega
  exact ⟨here,stable s left here,by omega⟩

-- The revision is specified by the PRE-state, verb and observed result.
-- In particular a resume that starts a new run is never a candidate.
@[coder_level 3] theorem writes_iff : Writes s e n ↔
    n = s.book.localState.revision + 1 ∧
    ∃ a consume c x, Goal.route s e = some (a,consume) ∧ a.event = .command c x ∧
      revises c ∧ (result s.book a = .started ∨ result s.book a = .saved) := by
  constructor
  · intro h
    obtain ⟨rev,a,b,c,x,route,ev,revise,_,_,hit,_⟩ := committed h
    refine ⟨rev,a,b,c,?_⟩
    unfold authorize at ev
    cases raw : a.event <;> rw [raw] at ev <;> try contradiction
    rename_i y
    cases ev
    exact ⟨y,route,rfl,revise,hit⟩
  · rintro ⟨rfl,a,b,c,x,route,ev,revise,hit⟩
    have one : delta s e = 1 := by
      simp only [result,authorize,ev,Lifecycle.apply] at hit
      simp only [delta,route,authorize,ev,contribution,ite_eq_left hit,revise]
      rfl
    exact ⟨by rw [one]; decide,by rw [single,one]⟩

-- A positive revision identifies one raw occurrence in the ENTIRE word,
-- and the same objective and budget at all cuts from that write to now.
-- This also covers a committed clear, whose resulting view is none.
@[coder_invariant, coder_level 3] def Origin (i : Nat) (pre tail : List Input) (n : Nat)
    (target : Option (Nat × Option Nat)) : Prop :=
  let seed := Goal.initial i
  ∃ before a gap, pre = before ++ a :: gap ∧
    let prior := Goal.execute seed before
    let installed := Goal.step prior a
    Writes prior a n ∧ view installed.book.localState = target ∧
    (∀ left right, gap = left ++ right →
      let t := Goal.execute seed (before ++ a :: left)
      t.book.localState.owner = i ∧ t.book.localState.revision = n ∧
      view t.book.localState = target ∧ count installed left = 0) ∧
    ∀ other e rest, pre ++ tail = other ++ e :: rest →
      Writes (Goal.execute seed other) e n →
      before = other ∧ a = e ∧ gap ++ tail = rest

@[coder_level 3] theorem valid (i : Nat) (xs : List Input) :
    Bound i (Goal.execute (Goal.initial i) xs) :=
  (Goal.history (s := Goal.initial i) ⟨AccountedGoal.initial i,by simp [Goal.initial]⟩ xs).1

@[coder_level 3] theorem origin (i : Nat) (pre tail : List Input)
    (pos : 0 < (Goal.execute (Goal.initial i) pre).book.localState.revision) :
    let t := (Goal.execute (Goal.initial i) pre).book.localState
    Origin i pre tail t.revision (view t) := by
  let seed := Goal.initial i
  let t := (Goal.execute seed pre).book.localState
  obtain ⟨before,a,gap,split,write⟩ := locate seed pre (n := t.revision) pos (Nat.le_refl _)
  let prior := Goal.execute seed before
  let installed := Goal.step prior a
  have endEq : (Goal.execute installed gap).book.localState = t := by
    unfold t
    rw [split]
    simp only [Goal.execute,List.foldl_append,List.foldl_cons]
    rfl
  have same : (Goal.execute installed gap).book.localState.revision = installed.book.localState.revision := by
    rw [endEq]; exact write.2.symm
  have target : view installed.book.localState = view t := by
    rw [← endEq]; exact (stable installed gap same).symm
  refine ⟨before,a,gap,split,write,target,?_,?_⟩
  · intro left right eq
    have owner := (valid i (before ++ a :: left)).1.1.1
    refine ⟨owner,?_⟩
    obtain ⟨rev,kept,no⟩ := interval installed gap same left right eq
    simp only [Goal.execute,List.foldl_append,List.foldl_cons]
    exact ⟨rev.trans write.2,kept.trans target,no⟩
  · intro other e rest eq hit
    rw [split,List.append_assoc,List.cons_append] at eq
    exact unique eq write hit

-- The certificate cannot be reused to justify a different observation,
-- a superseded revision, or initial absence without a committed clear.
@[coder_level 3] theorem origin_iff (i : Nat) (pre tail : List Input) (n : Nat)
    (target : Option (Nat × Option Nat)) :
    let t := (Goal.execute (Goal.initial i) pre).book.localState
    Origin i pre tail n target ↔ 0 < n ∧ t.revision = n ∧ view t = target := by
  intro t
  constructor
  · rintro ⟨before,a,gap,pos,write,_,cuts,_⟩
    have positive : 0 < n := by rw [(committed write).1]; omega
    obtain ⟨_,rev,kept,_⟩ := cuts gap [] (List.append_nil _).symm
    unfold t
    rw [pos]
    exact ⟨positive,rev,kept⟩
  · rintro ⟨positive,rfl,rfl⟩
    exact origin i pre tail positive

@[coder_level 3] theorem history (i : Nat) (pre tail : List Input) :
    let s := Goal.initial i
    let t := (Goal.execute s pre).book.localState
    t.owner = i ∧ t.revision = count s pre ∧
    ((t.revision = 0 ∧ t.goal = none ∧
      ∀ before a gap, pre = before ++ a :: gap → delta (Goal.execute s before) a = 0) ∨
     (0 < t.revision ∧ Origin i pre tail t.revision (view t))) := by
  intro s t
  refine ⟨(valid i pre).1.1.1,by simpa [t,s,Goal.initial,AccountedGoal.start] using tally s pre,?_⟩
  by_cases zero : t.revision = 0
  · left
    refine ⟨zero,?_,?_⟩
    · cases old : t.goal with
      | none => rfl
      | some g => exact (Nat.ne_of_gt ((valid i pre).1.1.2.2 g old).1 zero).elim
    · intro before a gap eq
      have z : (Goal.execute s pre).book.localState.revision = 0 := zero
      rw [eq] at z
      unfold Goal.execute at z
      rw [List.foldl_append,List.foldl_cons] at z
      change (Goal.execute (Goal.step (Goal.execute s before) a) gap).book.localState.revision = 0 at z
      rw [tally,single] at z
      omega
  · have pos := Nat.pos_of_ne_zero zero
    exact .inr ⟨pos,origin i pre tail pos⟩

-- Read sites refer to the prefix BEFORE the observed operation. The
-- history distinguishes initial absence from a clear even if both show none.
@[coder_level 3] theorem inspection (i : Nat) (pre tail : List Input) (cap : Option Nat) (x : Checks) :
    let s := Goal.execute (Goal.initial i) pre
    let a : Proposal := ⟨cap,.command .inspect x⟩
    let l := s.book.localState
    result s.book a = .shown l.goal ∧
      ((l.revision = 0 ∧ l.goal = none) ∨ Origin i pre (.work a :: tail) l.revision (view l)) := by
  intro s a l
  constructor
  · change (command l .inspect {x with admission := x.admission && allowed s.book.meter cap}).1 = _
    cases p : l.pending <;> simp [command,inFlight,p]
  · rcases (history i pre (.work a :: tail)).2.2 with ⟨zero,empty,_⟩ | ⟨_,h⟩
    · exact .inl ⟨zero,empty⟩
    · exact .inr h

@[coder_level 3] theorem settlement (i : Nat) (pre tail : List Input) (cap : Option Nat)
    (r : Reply Session.Receipt)
    (hit : result (Goal.execute (Goal.initial i) pre).book ⟨cap,.reply r⟩ = .settled) :
    let s := Goal.execute (Goal.initial i) pre
    let e := Input.work ⟨cap,.reply r⟩
    ∃ g, s.book.localState.goal = some g ∧ r.key.owner = i ∧
      r.key.revision = s.book.localState.revision ∧
      Origin i pre (e :: tail) r.key.revision (some (g.objective,g.budget)) ∧
      view (Goal.step s e).book.localState = some (g.objective,g.budget) := by
  intro s e
  have ok := (valid i pre).1.1
  obtain ⟨g,old,_,_,key,_,_⟩ := match_key decode ok r hit
  have src := origin i pre (e :: tail) (ok.2.2 g old).1
  have eq : view s.book.localState = some (g.objective,g.budget) := by simp [view,s,old]
  change Origin i pre (e :: tail) s.book.localState.revision (view s.book.localState) at src
  rw [eq] at src
  refine ⟨g,old,by rw [key],by rw [key],by rw [key]; exact src,?_⟩
  refine (fixed s.book.localState (.reply r) ?_).trans eq
  simp [Lifecycle.next,Lifecycle.apply,receive] <;> grind

-- A restart consumes the old text and budget; it cannot define them.
@[coder_level 3] theorem resumed (i : Nat) (pre tail : List Input) (cap : Option Nat) (x : Checks)
    (hit : result (Goal.execute (Goal.initial i) pre).book ⟨cap,.command .resume x⟩ = .started) :
    let s := Goal.execute (Goal.initial i) pre
    let e := Input.work ⟨cap,.command .resume x⟩
    let t := (Goal.step s e).book.localState
    ∃ g, s.book.localState.goal = some g ∧
      t.run = s.book.localState.run + 1 ∧ t.revision = s.book.localState.revision ∧
      t.goal = some {g with turn := 1,status := .active} ∧ delta s e = 0 ∧
      Origin i pre (e :: tail) t.revision (some (g.objective,g.budget)) := by
  intro s e t
  let y := {x with admission := x.admission && allowed s.book.meter cap}
  have raw : (command s.book.localState .resume y).1 = .started := hit
  obtain ⟨free,_,_,g,old,_⟩ := start_authority _ _ _ raw
  have done : t = _ := (restart free old y).2 raw
  have src := origin i pre (e :: tail) ((valid i pre).1.1.2.2 g old).1
  have eq : view s.book.localState = some (g.objective,g.budget) := by simp [view,old]
  change Origin i pre (e :: tail) s.book.localState.revision (view s.book.localState) at src
  rw [eq] at src
  refine ⟨g,old,by rw [done],by rw [done],by rw [done],?_,by rw [done]; exact src⟩
  simp [e,delta,Goal.route,authorize,contribution,revises]

-- Bound alone does not require a slot to designate a present goal.
-- Use its actual launch and exclude any revision change since then.
@[coder_level 3] theorem slot_goal (i : Nat) (pre : List Input) {k : Token}
    (slot : (Goal.execute (Goal.initial i) pre).slot = some k) :
    ∃ g, (Goal.execute (Goal.initial i) pre).book.localState.goal = some g := by
  have now := (valid i pre).2 _ slot
  rcases Goal.source (Goal.initial i) pre slot with bad | ⟨left,a,right,eq,hit,_,_,birth⟩
  · contradiction
  let s := Goal.execute (Goal.initial i) left
  let u := Goal.step s (.work a)
  have live : active u.book.localState := (Goal.started _ _ hit).2.2.2
  have endEq : Goal.execute (Goal.initial i) pre = Goal.execute u right := by
    rw [eq]; simp only [Goal.execute,List.foldl_append,List.foldl_cons]; rfl
  rw [endEq] at now ⊢
  have same : (Goal.execute u right).book.localState.revision = u.book.localState.revision :=
    congrArg Token.revision (now.symm.trans birth)
  have kept := stable u right same
  cases old : u.book.localState.goal with
  | none => simp [active,old] at live
  | some g =>
    cases after : (Goal.execute u right).book.localState.goal with
    | none => simp [view,old,after] at kept
    | some t => exact ⟨t,rfl⟩

-- This is admission, not necessarily a successful mutation. The old
-- source is selected before consuming the slot, even for a clear.
@[coder_level 3] theorem admitted (i : Nat) (pre tail : List Input) (k : Token)
    (v : BusyGoal.Verb) (lock : Bool) (x : Checks)
    (hit : admits (Goal.execute (Goal.initial i) pre) k lock) :
    let s := Goal.execute (Goal.initial i) pre
    let e := Input.delayed k v lock x
    ∃ g, s.book.localState.goal = some g ∧ k.owner = i ∧ k = identity s.book.localState ∧
      Origin i pre (e :: tail) k.revision (some (g.objective,g.budget)) ∧
      (Goal.step s e).slot = none := by
  intro s e
  have ok := valid i pre
  obtain ⟨_,_,_,owner,id,_,gone,_⟩ := Goal.accepted ok lock hit v x
  have slot : s.slot = some k := by simp [admits] at hit; exact hit.2
  obtain ⟨g,old⟩ := slot_goal i pre slot
  have src := origin i pre (e :: tail) (ok.1.1.2.2 g old).1
  refine ⟨g,old,owner,id,?_,gone⟩
  rw [id]
  simpa only [view,old,Option.map_some,identity] using src

namespace Witness

@[coder_level 1] def create (budget : Nat) : Input :=
  .work ⟨none,.command (.replace ⟨9,1⟩ (some budget) .plain) {}⟩

@[coder_level 1] def edit (label : Nat) (save : Bool) : Input :=
  .work ⟨none,.command (.edit (some ⟨label,1⟩)) {persist := save}⟩

-- Include a lock refusal, an edit away and back, and two identical saves.
@[coder_level 1] def lead : List Input :=
  [create 100,.work ⟨none,.stop false⟩,.delayed ⟨7,1,1⟩ .clear false {},
   edit 8 true,edit 9 true,edit 9 true]

@[coder_level 1] def gap : List Input :=
  [edit 8 false,.work ⟨none,.command .resume {}⟩,.work ⟨none,.dispatch true⟩,
   .work ⟨none,.command .clear {}⟩,.work ⟨none,.command .inspect {}⟩]

@[coder_level 1] def paid : Input :=
  .work ⟨none,.reply ⟨⟨7,5,2,1⟩,⟨some ⟨12,3,0,0⟩,some 1,none,.complete,none,true⟩⟩⟩

@[coder_level 1] def parked (n : Nat) : Driver :=
  {book := {localState := ⟨7,some ⟨9,.paused,some 100,0,1⟩,n,1,0,false⟩}}

@[coder_level 1] def issued : Driver :=
  ⟨{localState := ⟨7,some ⟨9,.active,some 100,0,1⟩,5,2,1,true⟩},some ⟨7,5,2⟩⟩

@[coder_level 3] theorem base : Goal.execute (Goal.initial 7) lead = parked 4 := by
  let first : List Input := [create 100,.work ⟨none,.stop false⟩,.delayed ⟨7,1,1⟩ .clear false {}]
  let u := {parked 1 with slot := some ⟨7,1,1⟩}
  have h : Goal.execute (Goal.initial 7) first = u := rfl
  change Goal.execute (Goal.execute (Goal.initial 7) first) [edit 8 true,edit 9 true,edit 9 true] = _
  rw [h]; rfl

@[coder_level 3] theorem waiting :
    Goal.execute (Goal.initial 7) (lead ++ edit 9 true :: gap) = issued := by
  have h : Goal.execute (Goal.initial 7) (lead ++ edit 9 true :: gap) =
      Goal.execute (Goal.step (Goal.execute (Goal.initial 7) lead) (edit 9 true)) gap := by
    simp only [Goal.execute,List.foldl_append,List.foldl_cons]
  rw [h,base]; rfl

-- The identical edit is the writer of 5. Neither the later failed edit,
-- fresh run, busy clear, nor the reply can take that position.
@[coder_level 3] theorem equal_text (tail : List Input) :
    let s := Goal.initial 7
    let left := Goal.execute s lead
    let a := edit 9 true
    let right := Goal.step left a
    let pre := lead ++ a :: gap
    let held := Goal.execute s pre
    left.book.localState.goal = right.book.localState.goal ∧
    left.book.localState.revision = 4 ∧ Writes left a 5 ∧
    held.book.localState.run = 2 ∧ held.book.localState.pending ∧
    count s pre = 5 ∧ count right gap = 0 ∧
    Origin 7 pre (paid :: tail) 5 (some (9,some 100)) ∧
    ¬ Origin 7 pre (paid :: tail) 4 (some (9,some 100)) ∧
    ¬ Origin 7 pre (paid :: tail) 5 (some (9,some 101)) ∧
    (∀ other e rest, pre ++ paid :: tail = other ++ e :: rest →
      Writes (Goal.execute s other) e 5 → lead = other ∧ a = e ∧ gap ++ paid :: tail = rest) := by
  intro s left a right pre held
  have l : left = parked 4 := base
  have r : right = parked 5 := by unfold right; rw [l]; rfl
  have w : held = issued := waiting
  have same : Writes left a 5 := by rw [l]; exact ⟨by change (1 : Nat) ≠ 0; decide,rfl⟩
  have source : ∀ n target, Origin 7 pre (paid :: tail) n target ↔
      0 < n ∧ 5 = n ∧ some (9,some 100) = target := by
    intro n target
    refine Iff.trans (origin_iff 7 pre (paid :: tail) n target) ?_
    change (_ ∧ held.book.localState.revision = n ∧ view held.book.localState = target) ↔ _
    rw [w]; rfl
  refine ⟨by rw [l,r]; rfl,by rw [l]; rfl,same,by rw [w]; rfl,by rw [w]; rfl,?_,?_,?_,?_,?_,?_⟩
  · have h : held.book.localState.revision = count s pre := (history 7 pre []).2.1
    rw [← h,w]; rfl
  · have eq : Goal.execute right gap = issued := by rw [r]; rfl
    have h := tally right gap
    rw [eq,r] at h
    change 5 = 5 + count (parked 5) gap at h
    rw [r]; omega
  · rw [source]; decide
  · rw [source]; decide
  · rw [source]; decide
  · intro other e rest pos hit
    unfold pre at pos
    rw [List.append_assoc,List.cons_append] at pos
    exact unique pos same hit

-- A completed equal-text edit starts a run AND revises, unlike resume.
@[coder_level 3] theorem completed_edit :
    let pre := lead ++ edit 9 true :: gap
    let t := Goal.step (Goal.execute (Goal.initial 7) pre) paid
    let e := edit 9 true
    let u := Goal.step t e
    t.book.localState.goal = some ⟨9,.complete,some 100,10,1⟩ ∧
    Writes t e 6 ∧ u.book.localState.goal = some ⟨9,.active,some 100,10,1⟩ ∧
    u.book.localState.run = 3 ∧ u.slot = some ⟨7,6,3⟩ := by
  intro pre t e u
  have h : t = Goal.step issued paid := congrArg (fun x => Goal.step x paid) waiting
  unfold u
  rw [h]
  exact ⟨rfl,⟨by change (1 : Nat) ≠ 0; decide,rfl⟩,rfl,rfl,rfl⟩

-- A delayed clear can itself be the defining input. A second, direct
-- clear of absence commits again, although neither visible field changes.
@[coder_level 3] theorem tombstones :
    let s := Goal.initial 7
    let pre := [create 100,Input.work ⟨none,.stop false⟩]
    let first := Input.delayed ⟨7,1,1⟩ .clear true {}
    let second := Input.work ⟨none,.command .clear {}⟩
    let t := Goal.execute s pre
    let u := Goal.step t first
    let z := Goal.step u second
    Writes t first 2 ∧ u.book.localState.goal = none ∧ u.slot = none ∧
    delta u first = 0 ∧ Writes u second 3 ∧ z.book.localState.goal = none ∧
    Origin 7 (pre ++ [first]) [second,create 101] 2 none ∧
    Origin 7 (pre ++ [first,second]) [create 101] 3 none ∧
    Origin 7 (pre ++ [first,second,create 101]) [] 4 (some (9,some 101)) ∧
    ¬ Origin 7 [] (pre ++ [first,second]) 0 none := by
  intro s pre first second t u z
  refine ⟨⟨by change (1 : Nat) ≠ 0; decide,rfl⟩,rfl,rfl,rfl,
    ⟨by change (1 : Nat) ≠ 0; decide,rfl⟩,rfl,?_,?_,?_,?_⟩
  · exact (origin_iff ..).mpr ⟨by decide,rfl,rfl⟩
  · exact (origin_iff ..).mpr ⟨by decide,rfl,rfl⟩
  · exact (origin_iff ..).mpr ⟨by decide,rfl,rfl⟩
  · intro bad
    exact Nat.lt_irrefl 0 ((origin_iff ..).mp bad).1

end Witness
end Coder.System.RevisionSource
