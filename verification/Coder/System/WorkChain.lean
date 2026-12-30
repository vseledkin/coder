import Coder.System.ConsentTrail
import Coder.System.OwnerTrail

/-! A local suffix from an arbitrary valid joint. No initializer, empty
journal, fresh selection or external source-matching hypothesis. The
success bits are for the actual writer attempts, each at its own cut. -/
namespace Coder.System.Authority.WorkChain
open Ownership

@[coder_level 2] def move (u : Joint) (a : Action) : Joint :=
  {u with writer := Ownership.next u.writer a}

variable (c : Context) (s : Joint) (g : Grant) (i : Intent) (q : Question)
  (x : Exchange) (ans : Answer)

@[coder_level 0] def s0 := s
@[coder_level 2] def s1 := move (s0 s) (.edit i)
@[coder_level 2] def s2 := move (s1 s i) (.reserve none q)
@[coder_level 2] def s3 := move (s2 s i q) (.send x)
@[coder_level 2] def s4 := move (s3 s i q x) (.response x (.paid ans))
@[coder_level 2] def s5 := move (s4 s i q x ans) .settle

@[coder_level 2] def events : List Event :=
  [.inspect g true,.work (.edit i) true,.work (.reserve none q) true,.work (.send x) true,
   .work (.response x (.paid ans)) true,.work .settle true]

@[coder_level 2] structure Success : Prop where
  edit : (attempt (s0 s).writer (.edit i)).isSome = true
  reserve : (attempt (s1 s i).writer (.reserve none q)).isSome = true
  send : (attempt (s2 s i q).writer (.send x)).isSome = true
  response : (attempt (s3 s i q x).writer (.response x (.paid ans))).isSome = true
  settle : (attempt (s4 s i q x ans).writer .settle).isSome = true

@[coder_invariant, coder_level 3] structure Cut (t : Joint) : Prop where
  valid : Valid c t
  current : Authority.Current c t g
  env : t.env = s.env
  selection : t.writer.selection = s.writer.selection

@[coder_level 3] structure Chain : Prop where
  inspect : Step c s (.inspect g true) (s0 s)
  edit : Step c (s0 s) (.work (.edit i) true) (s1 s i)
  reserve : Step c (s1 s i) (.work (.reserve none q) true) (s2 s i q)
  send : Step c (s2 s i q) (.work (.send x) true) (s3 s i q x)
  response : Step c (s3 s i q x) (.work (.response x (.paid ans)) true) (s4 s i q x ans)
  settle : Step c (s4 s i q x ans) (.work .settle true) (s5 s i q x ans)
  cut0 : Cut c s g (s0 s)
  cut1 : Cut c s g (s1 s i)
  cut2 : Cut c s g (s2 s i q)
  cut3 : Cut c s g (s3 s i q x)
  cut4 : Cut c s g (s4 s i q x ans)
  cut5 : Cut c s g (s5 s i q x ans)

variable {c s g i q x ans} {u t : Joint} {a : Action}

@[coder_level 3] theorem work (c : Context) (ord : ordinary a)
    (yes : (attempt u.writer a).isSome = true) : Step c u (.work a true) (move u a) :=
  ⟨ord,yes.symm,rfl⟩

@[coder_level 3] theorem writer (step : Step c u (.work a true) t) :
    (machine (selection c)).step u.writer (a,true) t.writer :=
  ⟨step.2.1,congrArg Joint.writer step.2.2⟩

@[coder_level 3] theorem hit (step : Step c u (.work a true) t) :
    attempt u.writer a = some t.writer := OwnerFrames.processed (writer step)

@[coder_level 3] theorem carry (before : Cut c s g u) (step : Step c u (.work a true) t) :
    Cut c s g t := by
  have frame : t.writer.selection = u.writer.selection := by
    rw [(OwnerFrames.components (writer step)).1]
    have ord := step.1
    cases a <;> first | rfl | contradiction
  have env : t.env = u.env := by rw [step.2.2]
  have valid : Valid c t := by
    refine ⟨(accepted before.valid.1 (hit step)).2,?_,(bridge before.valid step).2⟩
    rw [env]; exact before.valid.2.1
  refine ⟨valid,(current_iff valid).mp ?_,env.trans before.env,frame.trans before.selection⟩
  rw [frame]; exact (current_iff before.valid).mpr before.current

-- Reserve exposes the authority sample even at the preceding inspect:
-- the edit changes neither selection nor environment.
@[coder_level 3] theorem chain (ok : Valid c s) (same : q.grant = g)
    (h : Success s i q x ans) : Chain c s g i q x ans := by
  have e := work c (by trivial) h.edit
  have r := work c (by trivial) h.reserve
  have d := work c (by trivial) h.send
  have p := work c (by trivial) h.response
  have z := work c (by trivial) h.settle
  have live : authority s.writer.selection = some g := by
    rw [← same]
    exact (issued (edited ok.1 i).1 (hit r)).2.2.1
  have b : Cut c s g (s0 s) := ⟨ok,(current_iff ok).mp live,rfl,rfl⟩
  have b1 := carry b e
  have b2 := carry b1 r
  have b3 := carry b2 d
  have b4 := carry b3 p
  exact ⟨⟨(beq_iff_eq.mpr live).symm,rfl⟩,e,r,d,p,z,b,b1,b2,b3,b4,carry b4 z⟩

@[coder_level 3] theorem trace (seed : GoalResume.Saved) (H : Chain c s g i q x ans) :
    Trace c seed s (events g i q x ans) (s5 s i q x ans) :=
  .cons H.inspect (.cons H.edit (.cons H.reserve (.cons H.send (.cons H.response
    (.cons H.settle .nil)))))

-- Outstanding states before and after each effect. The preexisting
-- journal is unrestricted, not even assumed to lack this stamp.
@[coder_level 3] structure Posting (s : Joint) (g : Grant) (i : Intent) (q : Question)
    (x : Exchange) (ans : Answer) : Prop where
  idle : s.writer.outstanding = none
  free : (s1 s i).writer.outstanding = none
  ready : (s2 s i q).writer.outstanding = some {question := q}
  waiting : (s3 s i q x).writer.outstanding = some {question := q,channel := .waiting x}
  due : (s4 s i q x ans).writer.outstanding = some {question := q,channel := .due ans}
  cleared : (s5 s i q x ans).writer.outstanding = none
  grant : q.grant = g
  request : x.request = q
  ordinal : x.ordinal = 0
  source : ans.source = x
  bound : Bound (s2 s i q).writer q
  occurrence : q.occurrence = s.writer.journal.length
  turn : q.turn = ⟨(s1 s i).writer.goal.localState.owner,(s1 s i).writer.goal.localState.revision,
    (s1 s i).writer.goal.localState.run,(s1 s i).writer.goal.localState.issued + 1⟩
  fresh : ans.stamp ∉ s.writer.journal.map Answer.stamp
  before : (s4 s i q x ans).writer.journal = s.writer.journal
  debt : OwnerTrail.debt (s4 s i q x ans).writer = [ans]
  journal : (s5 s i q x ans).writer.journal = s.writer.journal ++ [ans]
  count : ((s5 s i q x ans).writer.journal.map Answer.stamp).count ans.stamp = 1
  unique : ∀ a ∈ (s5 s i q x ans).writer.journal, a.stamp = ans.stamp → a = ans
  bill : (s5 s i q x ans).writer.goal.meter.bill =
    Accounting.record s.writer.goal.meter.bill ans.payload.call
  used : Lifecycle.used (s5 s i q x ans).writer.goal.localState =
    Lifecycle.used (s4 s i q x ans).writer.goal.localState + ans.payload.amount.getD 0
  noRepeat : post (s5 s i q x ans).writer = none

@[coder_level 3] theorem posting (H : Chain c s g i q x ans) : Posting s g i q x ans := by
  obtain ⟨_,free,live,_,ready,j2,turn⟩ := issued H.cut1.valid.1 (hit H.reserve)
  have prior : (s2 s i q).writer.journal = s.writer.journal := j2
  have link := linked H.cut2.valid.1 ready
  have occurrence : q.occurrence = s.writer.journal.length :=
    link.2.2.1.trans (congrArg List.length prior)
  have grant : q.grant = g := Option.some.inj
    (live.symm.trans ((current_iff H.cut1.valid).mpr H.cut1.current))
  obtain ⟨p,slot,_,_,now,_⟩ := launched (hit H.send)
  have peq := Option.some.inj (slot.symm.trans ready)
  subst p
  have wait : (s3 s i q x).writer.outstanding = some {question := q,channel := .waiting x} := by
    rw [(OwnerFrames.components (writer H.send)).2.1]
    simp [OwnerFrames.slotAfter,ready]
  have j3 := (waiting H.cut2.valid.1 (hit H.send)).2.2.1.trans prior
  have j4 := (recorded H.cut3.valid.1 (hit H.response)).2.2.1.trans j3
  obtain ⟨src,new⟩ := (OwnerFrames.paidGate H.cut3.valid.1 wait rfl ans).2.1.mp H.response.2.1.symm
  have due : (s4 s i q x ans).writer.outstanding = some {question := q,channel := .due ans} := by
    rw [(OwnerFrames.components (writer H.response)).2.1]
    simp [OwnerFrames.slotAfter,wait,update,src,new]
  rw [j3] at new
  obtain ⟨_,clear,noMore,p,r,e,ch,_,_,log,bill,used⟩ := posted H.cut4.valid.1 (hit H.settle)
  have peq := Option.some.inj (e.symm.trans due)
  subst p
  have req : ans = r := Channel.due.inj ch
  subst r
  rw [j4] at log
  have old : (s4 s i q x ans).writer.goal.meter.bill = s.writer.goal.meter.bill :=
    H.cut4.valid.1.2.1.trans ((congrArg bills j4).trans H.cut0.valid.1.2.1.symm)
  rw [old] at bill
  refine ⟨free,free,ready,wait,due,clear,grant,now.1,now.2,src,link.1,occurrence,turn,new,j4,
    ?_,log,?_,?_,bill,used,noMore⟩
  · simp [OwnerTrail.debt,due]
  · simp [log,List.count_append,List.count_eq_zero_of_not_mem new]
  · intro a mem eq
    rw [log,List.mem_append,List.mem_singleton] at mem
    exact mem.resolve_left fun ha => new (List.mem_map.mpr ⟨a,ha,eq⟩)

-- The inspected grant can instead be selected by the exchange. First
-- recover the question without assuming any request-exchange alignment.
@[coder_level 3] theorem from_exchange (ok : Valid c s) (same : x.request.grant = g)
    (h : Success s i q x ans) : Chain c s g i q x ans := by
  have H := chain ok rfl h
  rw [(posting H).request] at same
  exact chain ok same h

-- Only one tool position on this reply, even if another reply has the
-- same external command ID. Existence requires actual singleton content.
@[coder_level 3] theorem single (H : Chain c s g i q x ans) {cmd : Nat}
    (one : ans.tools = [cmd]) :
    ans ∈ (s5 s i q x ans).writer.journal ∧
    ∃ k : Fin ans.tools.length, ans.tools.get k = cmd ∧
      slot ans k = ⟨x,ans.stamp,0⟩ ∧ (∀ j, j = k) ∧
      ∀ a ∈ (s5 s i q x ans).writer.journal, ∀ j : Fin a.tools.length,
        slot a j = slot ans k → a = ans ∧ j.val = 0 ∧ a.tools.get j = cmd := by
  have P := posting H
  have len : ans.tools.length = 1 := by rw [one]; rfl
  let k : Fin ans.tools.length := ⟨0,by omega⟩
  have get : ans.tools.get k = cmd := by
    apply List.mem_singleton.mp
    rw [← one]
    exact List.get_mem ans.tools k
  have addr : slot ans k = ⟨x,ans.stamp,0⟩ := by simp [slot,P.source,k]
  have only : ∀ j : Fin ans.tools.length, j = k := by
    intro j; apply Fin.ext; change j.val = 0; omega
  refine ⟨by simp [P.journal],k,get,addr,only,?_⟩
  intro a mem j eq
  have same := P.unique a mem (congrArg Slot.stamp eq)
  subst a
  rw [only j]; exact ⟨rfl,rfl,get⟩

-- Distinguish processing a command from its lifecycle verdict. A single
-- edit does not by itself imply that it started a new goal.
@[coder_level 1] def editLabel : Event → Option Intent
  | .work (.edit cmd) true => some cmd
  | _ => none

@[coder_level 3] theorem activity (H : Chain c s g i q x ans) :
    (events g i q x ans).filterMap editLabel = [i] ∧
    AccountedGoal.result s.writer.goal (intent i) =
      (Lifecycle.command s.writer.goal.localState i.cmd (OwnerFrames.checks s.writer i)).1 ∧
    (s1 s i).writer.goal.localState =
      (Lifecycle.command s.writer.goal.localState i.cmd (OwnerFrames.checks s.writer i)).2 ∧
    (AccountedGoal.system c.owner.root.record).step (s1 s i).writer.goal (propose none,.sent)
      (s2 s i q).writer.goal ∧
    (s3 s i q x).writer.goal = (s2 s i q).writer.goal ∧
    (s4 s i q x ans).writer.goal = (s3 s i q x).writer.goal ∧
    (AccountedGoal.system c.owner.root.record).step (s4 s i q x ans).writer.goal (entry ans,.settled)
      (s5 s i q x ans).writer.goal ∧
    AccountedGoal.impact (s4 s i q x ans).writer.goal.localState
      (AccountedGoal.authorize (s4 s i q x ans).writer.goal.meter (entry ans)) =
      .goal ans.payload := by
  have dispatch := OwnerFrames.dispatched (writer H.reserve)
  obtain ⟨r,due,_,settled,impact⟩ := OwnerFrames.settled H.cut4.valid.1 (writer H.settle)
  have e := (posting H).due
  have debit : OwnerFrames.debit (s4 s i q x ans).writer (.settle,true) = some ans := by
    simp [OwnerFrames.debit,OwnerFrames.due,e]
  have eq := Option.some.inj (due.symm.trans debit)
  subst r
  rw [H.cut1.valid.2.2.1] at dispatch
  rw [H.cut4.valid.2.2.1] at settled
  exact ⟨rfl,rfl,rfl,dispatch,(waiting H.cut2.valid.1 (hit H.send)).2.1,
    (recorded H.cut3.valid.1 (hit H.response)).2.1,settled,impact⟩

-- All possible settlement points along this suffix, including the
-- initial and final cut. No counting by journal length alone.
@[coder_level 3] theorem exclusive (H : Chain c s g i q x ans) :
    post s.writer = none ∧ post (s1 s i).writer = none ∧ post (s2 s i q).writer = none ∧
    post (s3 s i q x).writer = none ∧ post (s4 s i q x ans).writer = some (s5 s i q x ans).writer ∧
    post (s5 s i q x ans).writer = none ∧
    (∀ y, launch (s4 s i q x ans).writer y = none) ∧
    (∀ y a, observe (s5 s i q x ans).writer y a = none) := by
  have P := posting H
  refine ⟨?_,?_,?_,?_,hit H.settle,P.noRepeat,?_,?_⟩
  · simp [post,P.idle]
  · simp [post,P.free]
  · simp [post,P.ready]
  · simp [post,P.waiting]
  · intro y; simp [launch,P.due]
  · intro y a; simp [observe,P.cleared]

-- Use the existing pre-state collectors on the actual writer projection.
-- In particular inspection contributes no artificial writer action.
@[coder_level 3] theorem collected (H : Chain c s g i q x ans) :
    let xs := ((events g i q x ans).filterMap writerLabel).map Prod.fst
    xs.foldl Ownership.next s.writer = (s5 s i q x ans).writer ∧
    OwnerTrail.collect (fun _ => OwnerTrail.paid) s.writer xs = [ans] ∧
    OwnerTrail.collect OwnerTrail.booked s.writer xs = [ans] := by
  intro xs
  have P := posting H
  have last : xs.foldl Ownership.next s.writer = (s5 s i q x ans).writer := rfl
  obtain ⟨_,log,flow⟩ := OwnerTrail.history H.cut0.valid.1 xs
  change (xs.foldl Ownership.next s.writer).journal = s.writer.journal ++
    OwnerTrail.collect OwnerTrail.booked s.writer xs at log
  rw [last,P.journal] at log
  have booked : OwnerTrail.collect OwnerTrail.booked s.writer xs = [ans] :=
    List.append_cancel_left log.symm
  change OwnerTrail.debt s.writer ++ OwnerTrail.collect (fun _ => OwnerTrail.paid) s.writer xs =
    OwnerTrail.collect OwnerTrail.booked s.writer xs ++
      OwnerTrail.debt (xs.foldl Ownership.next s.writer) at flow
  rw [last,booked] at flow
  exact ⟨last,by simpa [OwnerTrail.debt,P.idle,P.cleared] using flow,booked⟩

-- The local hypothesis list is exact. No independently assumed Current,
-- matching exchange, source, empty journal or successful command verdict.
@[coder_level 3] theorem chain_iff : Chain c s g i q x ans ↔
    Valid c s ∧ q.grant = g ∧ Success s i q x ans := by
  constructor
  · intro H
    exact ⟨H.cut0.valid,(posting H).grant,H.edit.2.1.symm,H.reserve.2.1.symm,H.send.2.1.symm,
      H.response.2.1.symm,H.settle.2.1.symm⟩
  · rintro ⟨ok,same,yes⟩; exact chain ok same yes

-- At the true waiting cut, paying a different exchange or reusing
-- any historical stamp fails even though response permission holds.
@[coder_level 3] theorem reject (H : Chain c s g i q x ans) (other : Answer)
    (bad : other.source ≠ x ∨ other.stamp ∈ s.writer.journal.map Answer.stamp) :
    let t := s3 s i q x
    let a := Action.response x (.paid other)
    Permit t.writer a ∧ attempt t.writer a = none ∧ Step c t (.work a false) t ∧
      ¬ ∃ u, Step c t (.work a true) u := by
  intro t a
  have P := posting H
  have journal : t.writer.journal = s.writer.journal :=
    (recorded H.cut3.valid.1 (hit H.response)).2.2.1.symm.trans P.before
  obtain ⟨permit,gate,_⟩ := OwnerFrames.paidGate H.cut3.valid.1 P.waiting rfl other
  have miss : attempt t.writer a = none := by
    cases e : attempt t.writer a with
    | none => rfl
    | some w =>
      have yes : (attempt t.writer a).isSome = true := by rw [e]; rfl
      obtain ⟨src,new⟩ := gate.mp yes
      rw [journal] at new
      exact False.elim (bad.elim (fun h => h src) new)
  refine ⟨permit,miss,⟨trivial,?_,?_⟩,?_⟩
  · rw [miss]; rfl
  · simp [Ownership.next,miss]
  · rintro ⟨u,step⟩
    have contra := hit step
    rw [miss] at contra; cases contra

end Coder.System.Authority.WorkChain
