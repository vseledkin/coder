import Coder.System.AccountedGoal

/-! One serialized record; normalized local screen input, one delayed command.
Acquisition and refresh success are supplied together. A pending request must
settle before release; no no-receipt exit, storage repair or packet provenance.
The sampled revision is a ghost observation, NOT a Rust command guard. -/
namespace Coder.System.BusyGoal
open Lifecycle AccountedGoal

@[coder_level 0] inductive Verb | pause | clear deriving DecidableEq

@[coder_level 0] def Verb.cmd : Verb → Command
  | .pause => .pause
  | .clear => .clear

-- Only canonical, unexpanded local forms are classified as interrupt.
@[coder_level 1] inductive Input
  | inspect | interrupt (verb : Verb) | other | escape

@[coder_level 1] structure Sample where
  goal : Option Goal.State
  revision : Nat
  deriving DecidableEq

@[coder_level 1] structure Intent where
  verb : Verb
  seen : Sample
  deriving DecidableEq

@[coder_level 1] structure Panel where
  busy : Bool := false
  sample : Sample := ⟨none,0⟩
  cancel : Bool := false
  delayed : Option Intent := none
  deriving DecidableEq

@[coder_level 2] structure Frame where
  book : Joint
  ui : Panel := {}

@[coder_level 1] inductive Notice
  | display (sample : Sample) | rejected | queued (i : Intent) | cancelling
  | published | unavailable | outside | owner (verdict : Verdict)
  deriving DecidableEq

-- outside = outside this profile/schedule, not an asserted UI diagnostic.
@[coder_level 1] def screen (p : Panel) (i : Input) : Notice × Panel :=
  if !p.busy then (.outside,p) else
  match i with
  | .inspect => (.display p.sample,p)
  | .other => (.rejected,p)
  | .escape => (.cancelling,{p with cancel := true})
  | .interrupt v =>
    if !p.sample.goal.any (·.status == .active) then (.rejected,p)
    else if p.delayed.isSome then (.outside,p)
    else
      let d : Intent := ⟨v,p.sample⟩
      (.queued d,{p with cancel := true,delayed := some d})

@[coder_level 2] inductive Action
  | input (i : Input)
  | publish
  | locked (fresh : Bool) (c : Command) (x : Checks) (cap : Option Nat)
  | deliver (fresh : Bool) (x : Checks)
  | peerEdit (fresh : Bool) (text : Text) (x : Checks)
  | issue (permit : Bool) (cap : Option Nat)
  | reply (r : Reply Session.Receipt)
  | stop (limited : Bool)

-- Every routed proposal carries its computed verdict, never a guessed verdict.
@[coder_level 2] structure Cut where
  notice : Notice
  panel : Panel
  proposal : Option Proposal := none

@[coder_level 3] def post (s : Frame) (p : Panel) (a : Proposal) : Cut :=
  ⟨.owner (result s.book a),p,some a⟩

@[coder_level 3] def submit (s : Frame) (p : Panel) (c : Command) (x : Checks)
    (cap : Option Nat) : Cut :=
  let a : Proposal := ⟨cap,.command c x⟩
  post s {p with busy := decide (result s.book a = .started)} a

-- A successful peer edit is an intervening serialized command on the same
-- parked record, not a replacement of our ledger by an arbitrary snapshot.
@[coder_level 3] def route (s : Frame) (e : Action) : Cut :=
  let p := s.ui
  let l := s.book.localState
  let skip : Cut := ⟨.outside,p,none⟩
  match e with
  | .input i => ⟨(screen p i).1,(screen p i).2,none⟩
  | .publish => ⟨.published,{p with sample := ⟨l.goal,l.revision⟩},none⟩
  | .locked fresh c x cap =>
    if p.busy || p.delayed.isSome then skip
    else if fresh then submit s p c x cap else ⟨.unavailable,p,none⟩
  | .deliver fresh x =>
    if p.busy then skip else match p.delayed with
    | none => skip
    | some d =>
      let u := {p with delayed := none}
      if fresh then submit s u d.verb.cmd x none else ⟨.unavailable,u,none⟩
  | .peerEdit fresh t x =>
    if p.busy || !p.delayed.isSome || !l.goal.any (·.status == .paused) then skip
    else if fresh then submit s p (.edit (some t)) x none else ⟨.unavailable,p,none⟩
  | .issue ok cap =>
    if p.busy && !p.cancel then post s p ⟨cap,.dispatch ok⟩ else skip
  | .reply r => if p.busy then post s p ⟨none,.reply r⟩ else skip
  | .stop limited =>
    if p.busy && !l.pending then
      post s {p with busy := false,cancel := false} ⟨none,.stop limited⟩
    else skip

@[coder_level 3] def step (s : Frame) (e : Action) : Frame :=
  let z := route s e
  ⟨match z.proposal with | some a => advance s.book a | none => s.book,z.panel⟩

@[coder_level 2] def start (i : Nat) : Frame := ⟨AccountedGoal.start i,{}⟩
@[coder_level 2] def run (s : Frame) (xs : List Action) := xs.foldl step s

@[coder_level 3] def proposals (s : Frame) : List Action → List Proposal
  | [] => []
  | a :: xs => (route s a).proposal.toList ++ proposals (step s a) xs

@[coder_level 3] theorem project (s : Frame) (xs : List Action) :
    (run s xs).book = (proposals s xs).foldl advance s.book := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    change (run (step s a) xs).book = _
    rw [ih,proposals,List.foldl_append]
    congr 1
    simp only [step]
    cases (route s a).proposal <;> rfl

@[coder_level 3] theorem history (i : Nat) (xs : List Action) :
    let s := start i
    let t := (run s xs).book
    let es := events s.book (proposals s xs)
    let rs := replies decode s.book.localState es
    AccountedGoal.Valid i t ∧ t.localState = Lifecycle.run decode s.book.localState es ∧
      (rs.map Reply.key).Nodup ∧ (∀ r ∈ rs, r.key.owner = i) ∧
      t.meter.bill = (rs.map fun r => r.payload.call).foldl Accounting.record s.book.meter.bill := by
  intro s t es rs
  have init : AccountedGoal.Valid i s.book := AccountedGoal.initial i
  have h := AccountedGoal.history init (proposals s xs)
  unfold t
  rw [project]
  exact ⟨h.1,(AccountedGoal.project init _).1,h.2.2.1,h.2.2.2.1,h.2.2.2.2.1⟩

-- Busy controls never post, including in the post-debit / pre-idle gap.
@[coder_level 3] theorem local_frame (s : Frame) (i : Input) :
    (step s (.input i)).book = s.book ∧ (route s (.input i)).proposal = none ∧
    (step s (.input i)).ui = (screen s.ui i).2 := ⟨rfl,rfl,rfl⟩

@[coder_level 3] theorem no_command (s : Frame) (busy : s.ui.busy = true)
    (e : Action) (c : Command) (x : Checks) (cap : Option Nat) :
    (route s e).proposal ≠ some ⟨cap,.command c x⟩ := by
  cases e <;> simp [route,post,busy] <;> split <;> simp

@[coder_level 3] theorem hold (s : Frame) (busy : s.ui.busy = true)
    (e : Action) (ends : (step s e).ui.busy = false) :
    ∃ b, e = .stop b ∧ s.book.localState.pending = false ∧
      (route s e).notice = .owner .parked ∧ active (step s e).book.localState = false ∧
      (step s e).ui.delayed = s.ui.delayed := by
  cases e with
  | input i =>
    cases i <;> simp [step,route,screen,busy] at ends
    split at ends <;> simp_all
    split at ends <;> simp_all
  | stop b =>
    cases h : s.book.localState.pending with
    | true => simp [step,route,busy,h] at ends
    | false =>
      refine ⟨b,rfl,rfl,?_,?_,?_⟩
      · simp [route,busy,h,post,result,authorize,Lifecycle.apply,park]
      · simpa [step,route,busy,h,post,advance,authorize,Lifecycle.next,Lifecycle.apply] using
          Lifecycle.parked h b
      · simp [step,route,busy,h,post]
  | _ => simp [step,route,busy,post] at ends <;> split at ends <;> simp_all

@[coder_level 1] theorem observe (p : Panel) (h : p.busy = true) :
    screen p .inspect = (.display p.sample,p) ∧ screen p .other = (.rejected,p) ∧
    screen p .escape = (.cancelling,{p with cancel := true}) := by simp [screen,h]

@[coder_level 1] theorem defer (p : Panel) (v : Verb) (h : p.busy = true)
    (empty : p.delayed = none) :
    screen p (.interrupt v) =
      if p.sample.goal.any (·.status == .active) then
        (.queued ⟨v,p.sample⟩,{p with cancel := true,delayed := some ⟨v,p.sample⟩})
      else (.rejected,p) := by
  cases k : p.sample.goal.any (·.status == .active) <;> simp [screen,h,empty,k]

@[coder_level 3] theorem fresh (s : Frame) (d : Intent) (x : Checks) (idle : s.ui.busy = false)
    (mail : s.ui.delayed = some d) :
    let a : Proposal := ⟨none,.command d.verb.cmd x⟩
    (route s (.deliver true x)).notice = .owner (result s.book a) ∧
    (step s (.deliver true x)).book = advance s.book a ∧
    (step s (.deliver true x)).ui.delayed = none ∧
    (route s (.deliver false x)).notice = .unavailable ∧
    (step s (.deliver false x)).book = s.book ∧
    (step s (.deliver false x)).ui.delayed = none := by
  simp [step,route,submit,post,idle,mail]

-- Busy is a foreground interval, not synonymous with pending or active.
@[coder_invariant, coder_level 3] def Sound (i : Nat) (s : Frame) : Prop :=
  AccountedGoal.Valid i s.book ∧ (active s.book.localState → s.ui.busy)

@[coder_level 1] theorem screen_busy (p : Panel) (i : Input) :
    (screen p i).2.busy = p.busy := by
  cases h : p.busy <;> cases i <;> simp [screen,h]
  repeat' split
  all_goals simp [h]

@[coder_level 3] theorem launching (s : Frame) (i : Nat) (ok : Sound i s)
    (idle : s.ui.busy = false) (a : Proposal) (on : active (advance s.book a).localState) :
    result s.book a = .started := by
  have g := Lifecycle.preserve decode ok.1.1 (authorize s.book.meter a)
  rcases g.2.2.2 on with prev | inc
  · exact False.elim (by have := ok.2 prev; simp [idle] at this)
  exact (g.2.2.1 (by omega)).2

@[coder_level 3] theorem preserve (s : Frame) (i : Nat) (ok : Sound i s) (e : Action) :
    Sound i (step s e) := by
  constructor
  · simp only [step]
    cases (route s e).proposal with
    | none => exact ok.1
    | some a => exact AccountedGoal.preserve ok.1 a
  intro on
  cases was : s.ui.busy with
  | true =>
    cases now : (step s e).ui.busy with
    | true => rfl
    | false =>
      obtain ⟨_,_,_,_,off,_⟩ := hold s was e now
      exact False.elim (by simp [off] at on)
  | false =>
    have off : ¬active s.book.localState := fun a => by have := ok.2 a; simp [was] at this
    have frame (p : Panel) (c : Command) (x : Checks) (cap : Option Nat) :
        active (advance s.book ⟨cap,.command c x⟩).localState →
          (submit s p c x cap).panel.busy := by
      intro live
      exact decide_eq_true (launching s i ok was _ live)
    cases e with
    | locked f c x cap =>
      cases h : s.ui.delayed.isSome <;> cases f <;> simp [step,route,was,h,off] at on ⊢
      exact frame _ _ _ _ on
    | deliver f x =>
      cases h : s.ui.delayed <;> cases f <;> simp [step,route,was,h,off] at on ⊢
      exact frame _ _ _ _ on
    | peerEdit f t x =>
      cases h : s.ui.delayed.isSome <;> cases f <;>
        cases g : s.book.localState.goal.any (·.status == .paused) <;>
          simp [step,route,was,h,g,off] at on ⊢
      exact frame _ _ _ _ on
    | _ => simp [step,route,was,off] at on

@[coder_level 3] theorem reachable (i : Nat) (xs : List Action) :
    let t := run (start i) xs
    Sound i t ∧ (t.ui.busy = false → t.book.localState.pending = false) := by
  intro t
  have all : ∀ (ys : List Action) (s : Frame), Sound i s → Sound i (run s ys) := by
    intro ys
    induction ys with
    | nil => exact fun _ ok => ok
    | cons e ys ih => exact fun s ok => ih _ (preserve s i ok e)
  have h : Sound i t := all xs (start i) ⟨AccountedGoal.initial i,by intro a; contradiction⟩
  refine ⟨h,fun idle => ?_⟩
  cases p : t.book.localState.pending with
  | false => rfl
  | true => have := h.2 (h.1.1.2.1 p).1; simp [idle] at this

-- A run of screen actions never posts and never releases the writer.
@[coder_level 3] theorem screen_only (s : Frame) (xs : List Input) :
    let t := run s (xs.map Action.input)
    t.book = s.book ∧ t.ui.busy = s.ui.busy ∧ proposals s (xs.map Action.input) = [] := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons i xs ih =>
    obtain ⟨b,h,es⟩ := ih (step s (.input i))
    exact ⟨b,h.trans (screen_busy s.ui i),es⟩

@[coder_level 3] theorem cancel_gate (s : Frame) (h : s.ui.cancel = true) (ok : Bool)
    (cap : Option Nat) : (route s (.issue ok cap)).proposal = none ∧
    (step s (.issue ok cap)) = s := by simp [step,route,h]

@[coder_level 3] theorem busy_delivery (s : Frame) (h : s.ui.busy = true) (f : Bool)
    (x : Checks) (c : Command) (cap : Option Nat) :
    step s (.deliver f x) = s ∧ step s (.locked f c x cap) = s := by simp [step,route,h]

@[coder_level 3] theorem reply_window (s : Frame) (h : s.ui.busy = true)
    (r : Reply Session.Receipt) :
    (step s (.reply r)).book = advance s.book ⟨none,.reply r⟩ ∧
    (step s (.reply r)).ui = s.ui := by simp [step,route,h,post]

-- The sampled record is the initial one or from an actual publication cut.
@[coder_level 2] def snapshot (s : Frame) : Sample :=
  ⟨s.book.localState.goal,s.book.localState.revision⟩

@[coder_level 1] theorem screen_sample (p : Panel) (i : Input) :
    (screen p i).2.sample = p.sample := by
  cases h : p.busy <;> cases i <;> simp [screen,h]
  repeat' split
  all_goals rfl

@[coder_level 3] theorem publication (s : Frame) (e : Action) :
    (step s e).ui.sample = s.ui.sample ∨
      e = .publish ∧ (step s e).ui.sample = snapshot s := by
  cases e <;> simp [step,route,submit,post,snapshot,screen_sample]
  all_goals repeat' split
  all_goals rfl

@[coder_level 3] theorem provenance (s : Frame) (xs : List Action) :
    (run s xs).ui.sample = s.ui.sample ∨ ∃ before after,
      xs = before ++ .publish :: after ∧ (run s xs).ui.sample = snapshot (run s before) := by
  induction xs generalizing s with
  | nil => exact .inl rfl
  | cons e xs ih =>
    rcases ih (step s e) with same | ⟨ys,zs,rfl,h⟩
    · rcases publication s e with old | ⟨rfl,new⟩
      · exact .inl (same.trans old)
      · exact .inr ⟨[],xs,rfl,same.trans new⟩
    · exact .inr ⟨e :: ys,zs,rfl,h⟩

@[coder_level 3] theorem pending_stop (s : Frame) (h : s.book.localState.pending = true)
    (b : Bool) : (route s (.stop b)).proposal = none ∧ step s (.stop b) = s := by
  simp [step,route,h]

-- Locked delivery uses the refreshed book; the observed revision is not compared.
@[coder_level 3] theorem clear_target (s : Frame) (i : Nat) (ok : Sound i s)
    (idle : s.ui.busy = false) (seen : Sample) (mail : s.ui.delayed = some ⟨.clear,seen⟩) :
    let t := step s (.deliver true {})
    (route s (.deliver true {})).notice = .owner .saved ∧
      t.book.localState.goal = none ∧ t.book.localState.revision = s.book.localState.revision + 1 ∧
      t.book.meter.bill = s.book.meter.bill ∧
      t.book.meter.retired = s.book.meter.retired + used s.book.localState := by
  have free : s.book.localState.pending = false := by
    cases h : s.book.localState.pending with
    | false => rfl
    | true => have := ok.2 (ok.1.1.2.1 h).1; simp [idle] at this
  intro t
  have h := fresh s ⟨.clear,seen⟩ {} idle mail
  unfold t
  rw [h.1,h.2.1]
  simp [advance,result,authorize,Verb.cmd,Lifecycle.next,Lifecycle.apply,command,free,store,
    impact,Lifetime.step]

-- The one-item bound excludes another enqueue while occupied; no automatic
-- replay after a failed reclaim. Delivery itself occurs only after release.
@[coder_level 1] theorem retained (p : Panel) (i : Input) (d : Intent)
    (h : p.delayed = some d) : (screen p i).2.delayed = some d := by
  cases w : p.busy <;> cases i <;> simp [screen,w,h]
  split <;> simp [h]

@[coder_level 3] theorem carried (s : Frame) (d : Intent) (e : Action)
    (busy : s.ui.busy = true) (h : s.ui.delayed = some d) :
    (step s e).ui.delayed = some d := by
  cases e with
  | input i => exact retained _ _ _ h
  | _ => simp [step,route,busy,post,h] <;> split <;> simp [h]

-- Every actual command projection has one of three checked sources, with
-- application against the current book. Peer edits are idle cuts too.
@[coder_level 3] theorem origin (s : Frame) (e : Action) (c : Command) (x : Checks)
    (cap : Option Nat) (emitted : (route s e).proposal = some ⟨cap,.command c x⟩) :
    s.ui.busy = false ∧
    ((e = .locked true c x cap ∧ s.ui.delayed = none) ∨
     (∃ d, e = .deliver true x ∧ s.ui.delayed = some d ∧ c = d.verb.cmd ∧ cap = none) ∨
     (∃ t, e = .peerEdit true t x ∧ c = .edit (some t) ∧ cap = none)) := by
  have idle : s.ui.busy = false := by
    cases h : s.ui.busy with
    | false => rfl
    | true => exact False.elim (no_command s h e c x cap emitted)
  refine ⟨idle,?_⟩
  cases e with
  | locked f a b k =>
    cases h : s.ui.delayed <;> cases f <;> simp [route,idle,h,submit,post] at emitted
    obtain ⟨rfl,rfl,rfl⟩ := emitted
    exact .inl ⟨rfl,rfl⟩
  | deliver f y =>
    cases h : s.ui.delayed <;> cases f <;> simp [route,idle,h,submit,post] at emitted
    obtain ⟨rfl,rfl,rfl⟩ := emitted
    exact .inr (.inl ⟨_,rfl,rfl,rfl,rfl⟩)
  | peerEdit f t y =>
    cases h : s.ui.delayed <;> cases f <;>
      cases g : s.book.localState.goal.any (·.status == .paused) <;>
      simp [route,idle,h,g,submit,post] at emitted
    obtain ⟨rfl,rfl,rfl⟩ := emitted
    exact .inr (.inr ⟨_,rfl,rfl,rfl⟩)
  | _ => simp [route,idle] at emitted

@[coder_level 3] theorem versions (s : Frame) (e : Action) (c : Command) (x : Checks)
    (cap : Option Nat) (emitted : (route s e).proposal = some ⟨cap,.command c x⟩) :
    let a : Proposal := ⟨cap,.command c x⟩
    let v := result s.book a
    let t := (step s e).book.localState
    t.run = s.book.localState.run + (decide (v = .started)).toNat ∧
    t.revision = s.book.localState.revision +
      (if (v = .started ∨ v = .saved) then (revises c).toNat else 0) := by
  simp only [step,emitted]
  have h := Lifecycle.versions s.book.localState c
    {x with admission := x.admission && allowed s.book.meter cap}
  exact ⟨h.1,h.2.1⟩

-- Check the verdict as well as the successor; a hidden action stutters.
@[coder_level 3] theorem simulate (i : Nat) (s : Frame) (e : Action) :
    match (route s e).proposal with
    | none => (step s e).book = s.book
    | some a => ∃ v, (route s e).notice = .owner v ∧
        (AccountedGoal.system i).step s.book (a,v) (step s e).book := by
  cases hit : (route s e).proposal with
  | none => simp [step,hit]
  | some a =>
    refine ⟨result s.book a,?_,rfl,?_⟩
    · cases e with
      | deliver f x =>
        cases h : s.ui.delayed <;> cases f <;> cases b : s.ui.busy <;>
          simp [route,h,b,submit,post] at hit ⊢
        subst a; rfl
      | _ =>
        simp only [route] at hit ⊢
        all_goals repeat' split
        all_goals simp_all [submit,post]
    · simp [step,hit]

namespace Controls
-- Measured cached partition; charge supplied, not calculated.
@[coder_level 0] def receipt (u : Goal.Update) : Session.Receipt :=
  {counts := some ⟨100,80,5,0⟩,output := some 7,charge := some 3,update := u}

@[coder_level 2] def waiting : List Action :=
  [.locked true (.replace ⟨9,1⟩ none .plain) {} none,.publish,.issue true none]

@[coder_level 1] def paid (u : Goal.Update) : Action := .reply ⟨⟨7,1,1,1⟩,receipt u⟩

@[coder_level 1] def early : Sample := ⟨some {objective := 9},1⟩

-- Post-debit state is closed but the displayed sample still authorizes
-- deferral. Neither a direct command nor early delivery may bypass the driver.
@[coder_level 3] theorem after_debit :
    let s := run (start 7) (waiting ++ [paid .complete])
    let q := step s (.input (.interrupt .pause))
    let t := step q (.stop false)
    s.ui.busy = true ∧ s.book.localState.pending = false ∧
    s.book.localState.goal = some {objective := 9,status := .complete,used := 27} ∧
    (route s (.input .inspect)).notice = .display early ∧
    (route s (.input .other)).notice = .rejected ∧
    (route (step s .publish) (.input (.interrupt .pause))).notice = .rejected ∧
    (route s (.input (.interrupt .pause))).notice = .queued ⟨.pause,early⟩ ∧
    q.ui.cancel = true ∧ (route q (.deliver true {})).proposal.isNone = true ∧
    (route q (.locked true .clear {} none)).proposal.isNone = true ∧
    t.ui.busy = false ∧ (route t (.deliver true {})).notice = .owner .ended ∧
    (step t (.deliver true {})).book.localState.goal = s.book.localState.goal := by decide

-- A payment remains admissible after cancellation. No fabricated zero response.
@[coder_level 3] theorem cancellation :
    let w := run (start 7) waiting
    let q := step w (.input (.interrupt .pause))
    let p := step q (paid .progress)
    let t := step p (.stop false)
    w.book.localState.pending = true ∧ q.ui.cancel = true ∧
    (route q (.stop false)).proposal.isNone = true ∧
    (route q (paid .progress)).notice = .owner .settled ∧
    p.book.localState.pending = false ∧ active p.book.localState = true ∧
    (route p (.issue true none)).proposal.isNone = true ∧
    (route t (.deliver true {})).notice = .owner .saved ∧
    (step t (.deliver true {})).book.localState.goal =
      some {objective := 9,status := .paused,used := 27} ∧
    (step w (.input .escape)).ui.cancel = true ∧
    (step w (.input .escape)).ui.delayed = none := by decide

@[coder_level 2] def delayed : List Action := waiting ++
  [paid .progress,.input (.interrupt .clear),.stop false,.publish]

-- Both writers are serialized on the same record. Compare failed acquisition,
-- failed persistence and actual successful application after a peer edit.
@[coder_level 3] theorem retarget :
    let s := run (start 7) delayed
    let edit := Action.peerEdit true ⟨10,2⟩ {}
    let t := step s edit
    let u := step t (.deliver true {})
    s.ui.busy = false ∧ (route s edit).notice = .owner .saved ∧
    t.ui.delayed = some ⟨.clear,early⟩ ∧ t.book.localState.revision = 2 ∧
    t.book.localState.goal = some {objective := 10,status := .paused,used := 27} ∧
    (route t (.deliver false {})).notice = .unavailable ∧
    (step t (.deliver false {})).book.localState.goal = t.book.localState.goal ∧
    (route t (.deliver true {persist := false})).notice = .owner .saveFailed ∧
    (step t (.deliver true {persist := false})).book.localState.goal = t.book.localState.goal ∧
    (route t (.deliver true {})).notice = .owner .saved ∧
    u.book.localState.goal = none ∧ u.book.localState.revision = 3 ∧
    u.book.meter.retired = 27 ∧ u.book.meter.bill.input = 100 ∧
    u.book.meter.bill.output = 7 ∧ u.book.meter.bill.cached = 80 := by decide

-- Removing the busy/idle distinction really does enable a destructive
-- active-gap command which the accounted command kernel would accept.
@[coder_level 3] theorem gap :
    let s := run (start 7) (waiting ++ [paid .progress])
    let a : Proposal := ⟨none,.command .clear {}⟩
    let b := step s (.stop true)
    active s.book.localState = true ∧ s.book.localState.pending = false ∧
    result s.book a = .saved ∧ (advance s.book a).localState.goal = none ∧
    (route s (.locked true .clear {} none)).proposal.isNone = true ∧
    (step s (.locked true .clear {} none)).book.localState.goal =
      some {objective := 9,used := 27} ∧
    b.book.localState.goal = some {objective := 9,status := .usageLimited,used := 27} ∧
    (route b (.locked true .clear {} none)).notice = .owner .saved := by decide

end Controls
end Coder.System.BusyGoal
