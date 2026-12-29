import Coder.System.SettledTurns
import Coder.System.GoalProtocol

/-! A physical post is not necessarily a logical settlement. Start from
actual model attempts, including refused callbacks. Invert the observed
post to recover its incoming stamp BEFORE projecting the measured case
into GoalProtocol. No new driver or change to either transition relation. -/
namespace Coder.System.PhysicalClose
open Physical Exchanges SettledTurns
open AccountedGoal (Joint)

variable {cap : Option Nat} {a w u : State} {e : Event} {k : Stamp} {p : Packet}
  {log tail : List (Event × Effect)}

@[coder_level 2] theorem cut (path : Posting.Attempts cap a (log ++ tail) u) :
    ∃ w, Posting.Attempts cap a log w ∧ Posting.Attempts cap w tail u := by
  induction log generalizing a with
  | nil => exact ⟨a,.nil,path⟩
  | cons x log ih =>
    cases path with
    | cons h rest =>
      obtain ⟨m,pre,post⟩ := ih rest
      exact ⟨m,.cons (e := x) h pre,post⟩

-- Neither the input event, its stamp, nor the waiting state is supplied
-- by a normalized reply. All three are recovered from the attempt log.
@[coder_level 2] theorem post_cut
    (path : Posting.Attempts cap a (log ++ [(e,.post k p)]) u) :
    ∃ w, Posting.Attempts cap a log w ∧ e = .callback k p ∧ w.phase = .owed ∧
      k = stamp w ∧ u = record w p := by
  obtain ⟨w,pre,last⟩ := cut path
  cases last with
  | cons step done =>
    cases done
    change perform cap w e = (.post k p,u) at step
    cases e with
    | ask _ | stop => simp [perform] at step; grind
    | callback tag q =>
      simp only [perform] at step
      split at step
      · rename_i yes
        obtain ⟨eq,rfl⟩ := Prod.mk.inj step
        cases eq
        exact ⟨w,pre,rfl,yes.1,yes.2,rfl⟩
      · simp at step

@[coder_level 2] theorem final_iff (w : State) (p : Packet) :
    (record w p).phase = .closed ↔ p.tools = [] ∨ (pay w.data p).goal.status ≠ .active := by
  cases h : p.tools <;> simp [record,h]

@[coder_level 1] theorem wrong_stamp (cap : Option Nat) (w : State) (k : Stamp) (p : Packet)
    (wrong : k ≠ stamp w) : perform cap w (.callback k p) = (.refuse,w) := by
  simp [perform,wrong]

-- A park can close without posting. Neither a later refusal nor a park
-- turns the preceding tool response into a closing post.
@[coder_level 2] theorem sealed (closed : a.phase = .closed)
    (path : Posting.Attempts cap a log u) : u = a ∧ ∀ x ∈ log, x.2 = .refuse := by
  induction path with
  | nil => simp
  | @cons s x t xs z step _ ih =>
    obtain ⟨event,out⟩ := x
    change perform cap s event = (out,t) at step
    have eq : perform cap s event = (.refuse,s) := by
      cases event <;> simp [perform,Physical.admit,closed]
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (step.symm.trans eq)
    obtain ⟨last,all⟩ := ih closed
    exact ⟨last,by simpa using all⟩

-- Every strictly earlier post in a segment with a later post is an
-- intermediate, paid, active tool response, even with arbitrary refusals.
@[coder_level 2] theorem intermediate {mid : List (Event × Effect)}
    {other : Event} {tag : Stamp} {q : Packet}
    (path : Posting.Attempts cap a ((log ++ [(e,.post k p)]) ++
      (mid ++ [(other,.post tag q)])) u) :
    ∃ t, Posting.Attempts cap a (log ++ [(e,.post k p)]) t ∧
      t.phase = .ready ∧ p.tools ≠ [] ∧ t.data.goal.status = .active := by
  obtain ⟨t,pre,rest⟩ := cut path
  have openNow : t.phase ≠ .closed := by
    intro shut
    have no := (sealed shut rest).2 (other,.post tag q) (by simp)
    contradiction
  refine ⟨t,pre,?_⟩
  obtain ⟨w,_,_,_,_,rfl⟩ := post_cut pre
  have live := mt (final_iff w p).mpr openNow
  simp at live
  exact ⟨by simp [record,live],live⟩

variable {s : Joint} {i : Nat} {b : Segment} {g : Goal.State} {permit seen : Bool}

-- The launch is independently checked by AccountedGoal. The physical
-- prefix is not taken from Segment.events, which constructs a matching
-- last callback. Retain the actual event and every refusal in the equality.
@[coder_level 3] def held (s : Joint) (cap : Option Nat) (permit : Bool) : Joint :=
  AccountedGoal.advance s ⟨cap,.dispatch permit⟩

@[coder_level 3] theorem classify (ok : MultiWindow.Ready i s)
    (sent : AccountedGoal.result s ⟨cap,.dispatch permit⟩ = .sent)
    (goal : (held s cap permit).localState.goal = some g)
    (path : Posting.Attempts cap (Posting.beginTurn (held s cap permit) g seen)
      (log ++ [(e,.post k p)]) u) :
    ∃ w, let b : Segment := ⟨cap,permit,log,w,p⟩
      Posting.Attempts cap (Posting.beginTurn (held s cap permit) g seen) log w ∧
      e = .callback k p ∧ w.phase = .owed ∧ k = stamp w ∧
      k.turn = Lifecycle.key (held s cap permit).localState ∧
      u = record w p ∧ b.events = log ++ [(e,.post k p)] ∧
      (Delivered s b g ↔ u.phase = .closed) ∧
      (u.phase = .closed ↔ p.tools = [] ∨ u.data.goal.status ≠ .active) := by
  obtain ⟨w,pre,event,owed,key,done⟩ := post_cut path
  have valid : AccountedGoal.Valid i (held s cap permit) := AccountedGoal.preserve ok.1 _
  have init : Valid cap (Posting.beginTurn (held s cap permit) g seen) := Posting.initial valid goal
  have same := (Physical.history init (Posting.effects pre)).2.2.2.1
  refine ⟨w,pre,event,owed,key,by rw [key]; exact same,done,?_,?_,?_⟩
  · rw [event,key]; rfl
  · rw [done]
    exact ⟨fun h => h.2.2.2.2,fun shut => ⟨sent,goal,⟨seen,pre⟩,owed,shut⟩⟩
  · rw [done]; exact final_iff _ _

-- The measured aggregate and the staged physical prefix must agree on
-- the entire joint successor, not merely on status or total call count.
@[coder_level 3] theorem joint (ok : MultiWindow.Ready i s) {j : MultiWindow.Job}
    (hit : MultiWindow.admit s j = some g) (known : complete j.packets) :
    let h := MultiWindow.hold s j
    (GoalProtocol.close h g j.prior j.last).2 = MultiWindow.step s (.turn j) := by
  intro h
  let t := MultiWindow.step s (.turn j)
  let r := logical h.localState g j.prior j.last
  let w := j.packets.foldl pay ⟨g,h.meter⟩
  have debt : h.localState.pending := (MultiWindow.dispatch hit).2.2.2.1
  have valid : AccountedGoal.Valid i h := AccountedGoal.preserve ok.1 j.ask
  obtain ⟨_,_,goal,law⟩ := (MultiWindow.admitted s j g).mp hit
  have phys := MultiWindow.paid ok hit
  have modeled := refine_turn j.cap h i valid debt g goal j.prior j.last known law
  have m : t.meter = w.meter := phys.2.2.2.2.1
  have eq : (Lifecycle.receive decode h.localState r).2.goal = t.localState.goal :=
    modeled.2.2.1.trans phys.2.2.2.1.symm
  have shape : t.localState = {h.localState with goal := t.localState.goal, pending := false} := by
    have done : t = MultiWindow.close h g j := by simp [t,MultiWindow.step,hit,h]
    rw [done]
    simp [MultiWindow.close,AccountedGoal.advance,AccountedGoal.authorize,Lifecycle.next,
      Lifecycle.apply,Lifecycle.receive,UnknownWindow.stage,UnknownWindow.terminal,debt,Lifecycle.key]
  change Joint.mk (Lifecycle.receive decode h.localState r).2 w.meter = t
  suffices same : (Lifecycle.receive decode h.localState r).2 = t.localState by rw [same,← m]
  refine Eq.trans ?_ shape.symm
  rw [← eq]
  simp [Lifecycle.receive,r,logical,debt]

-- A reply built from the recovered physical turn, not the receiver's
-- current key. List order and multiplicity of all charges are retained.
@[coder_level 2] def label (k : Lifecycle.Key) (g : Goal.State) (ps : List Packet) (p : Packet) :
    GoalProtocol.Label :=
  ⟨.reply ⟨k,((ps ++ [p]).map units).sum,update g p⟩,.settled,((ps ++ [p]).map charge)⟩

@[coder_level 3] theorem project (ok : MultiWindow.Ready i s) (delivery : Delivered s b g)
    (known : complete b.job.packets) :
    let h := MultiWindow.hold s b.job
    let t := MultiWindow.step s (.turn b.job)
    GoalProtocol.Step b.cap s ⟨.dispatch true,.sent,[]⟩ h ∧
    GoalProtocol.Step b.cap h (label b.waiting.turn g b.job.prior b.last) t ∧
    MultiWindow.Ready i t ∧ Lifecycle.Retired t.localState b.waiting.turn := by
  intro h t
  have hit := (project_turn ok delivery).1
  obtain ⟨sent,key,goal,law⟩ := (MultiWindow.admitted s b.job g).mp hit
  obtain ⟨allow,yes,_,pend,_⟩ := MultiWindow.dispatch hit
  have openGate : (b.permit && AccountedGoal.allowed s.meter b.cap) = true :=
    Bool.and_eq_true_iff.mpr ⟨yes,allow⟩
  have first := GoalProtocol.Step.localInput (cap := b.cap) s (.dispatch b.permit)
  have firstEq : GoalProtocol.control s b.cap (.dispatch b.permit) =
      (⟨.dispatch true,.sent,[]⟩,h) := by
    change (GoalProtocol.Label.mk (.dispatch (b.permit && AccountedGoal.allowed s.meter b.cap))
      (AccountedGoal.result s b.job.ask) [],h) = _
    rw [sent,openGate]
  rw [firstEq] at first
  have last := GoalProtocol.Step.settle (cap := b.cap) h g b.job.prior b.last pend goal known law
  have finish : (GoalProtocol.close h g b.job.prior b.last).2 = t := joint ok hit known
  rw [finish] at last
  have turn : b.waiting.turn = Lifecycle.key h.localState := key
  have effect := MultiWindow.paid ok hit
  exact ⟨first,by rw [turn]; exact last,effect.1,effect.2.2.1⟩

-- No alternative segment (even with a different log of refusals) can
-- certify the same paid packet list ending in an active tool response.
@[coder_level 3] theorem premature (ok : MultiWindow.Ready i s)
    (goal : (held s cap permit).localState.goal = some g)
    (path : Posting.Attempts cap (Posting.beginTurn (held s cap permit) g seen)
      (log ++ [(e,.post k p)]) u)
    (tools : p.tools ≠ []) (live : u.data.goal.status = .active)
    (prior : b.job.prior = (log.map Prod.snd).filterMap packet) (last : b.last = p) :
    ¬ Delivered s b g := by
  intro delivery
  have valid : AccountedGoal.Valid i (held s cap permit) := AccountedGoal.preserve ok.1 _
  have init : Valid cap (Posting.beginTurn (held s cap permit) g seen) := Posting.initial valid goal
  have data : u.data = b.job.packets.foldl pay ⟨g,s.meter⟩ := by
    have paid := (Physical.history init (Posting.effects path)).2.2.1
    rw [MultiWindow.Job.packets,prior]
    change u.data = (_ ++ [b.last]).foldl pay _
    rw [last]
    simp only [List.map_append,List.map_cons,List.map_nil,List.filterMap_append,
      List.filterMap_cons,List.filterMap_nil,packet] at paid
    exact paid
  obtain ⟨hit,same,_,_⟩ := project_turn ok delivery
  have eq : some (record b.waiting b.last).data.goal = some u.data.goal := by
    rw [← same,data]
    exact (MultiWindow.paid ok hit).2.2.2.1
  have off := no_short delivery (by rw [last]; exact tools)
  exact off ((congrArg Goal.State.status (Option.some.inj eq)).trans live)

-- A later payment in this same physical turn is enough to rule out
-- closure at any earlier payment. No assumed active or measured status.
@[coder_level 3] theorem no_earlier (ok : MultiWindow.Ready i s)
    {mid : List (Event × Effect)} {other : Event} {tag : Stamp} {q : Packet}
    (goal : (held s cap permit).localState.goal = some g)
    (path : Posting.Attempts cap (Posting.beginTurn (held s cap permit) g seen)
      ((log ++ [(e,.post k p)]) ++ (mid ++ [(other,.post tag q)])) u)
    (prior : b.job.prior = (log.map Prod.snd).filterMap packet) (last : b.last = p) :
    ¬ Delivered s b g := by
  obtain ⟨_,early,_,tools,live⟩ := intermediate path
  exact premature ok goal early tools live prior last

-- Compose a raw closing post with one successful logical send. The output
-- label uses the ACTUAL posted stamp's turn and the entire paid prefix.
@[coder_level 3] theorem bridge (ok : MultiWindow.Ready i s)
    (sent : AccountedGoal.result s ⟨cap,.dispatch permit⟩ = .sent)
    (goal : (held s cap permit).localState.goal = some g)
    (path : Posting.Attempts cap (Posting.beginTurn (held s cap permit) g seen)
      (log ++ [(e,.post k p)]) u)
    (terminal : p.tools = [] ∨ u.data.goal.status ≠ .active)
    (known : complete ((log.map Prod.snd).filterMap packet ++ [p])) :
    let ps := (log.map Prod.snd).filterMap packet
    e = .callback k p ∧ k.turn = Lifecycle.key (held s cap permit).localState ∧
    k.serial = u.data.meter.bill.calls ∧ u.phase = .closed ∧
    ∃ b : Segment, b.events = log ++ [(e,.post k p)] ∧ Delivered s b g ∧
      b.job.token = k.turn ∧ b.job.packets = ps ++ [p] ∧
      (b.events.map Prod.snd).filterMap launched = (b.events.map Prod.snd).filterMap paid ∧
      ((b.events.map Prod.snd).filterMap paid).Nodup ∧
      let t := MultiWindow.step s (.turn b.job)
      GoalProtocol.Steps cap s [⟨.dispatch true,.sent,[]⟩,label k.turn g ps p] t ∧
      MultiWindow.Ready i t ∧ Lifecycle.Retired t.localState k.turn ∧
      t.localState.goal = some u.data.goal ∧ t.meter = u.data.meter ∧
      t.meter.bill = ((ps ++ [p]).map charge).foldl Accounting.record s.meter.bill := by
  intro ps
  obtain ⟨w,_,event,_,tag,key,done,raw,iff,ends⟩ := classify ok sent goal path
  have closed := ends.mpr terminal
  let seg : Segment := ⟨cap,permit,log,w,p⟩
  have delivered : Delivered s seg g := iff.mpr closed
  obtain ⟨first,last,ready,gone⟩ := project ok delivered known
  obtain ⟨hit,localEq,meter,_,_,_,order,unique⟩ := project_turn ok delivered
  refine ⟨event,key,?_,closed,seg,raw,delivered,?_,rfl,order,unique,?_⟩
  · rw [tag,done]; rfl
  · rw [tag]; rfl
  · rw [tag,done]
    exact ⟨.cons first (.cons last (.nil _)),ready,gone,localEq,meter,
      (MultiWindow.paid ok hit).2.2.2.2.2.1⟩

-- No command interpreter here. Compose consecutive delivered segments of
-- an existing schedule; the next send starts from the exact previous book.
@[coder_level 1] def posted (l : GoalProtocol.Label) : Option Lifecycle.Key :=
  match l.event,l.verdict with
  | .reply r,.settled => some r.key
  | _,_ => none

@[coder_level 3] theorem series (ok : MultiWindow.Ready i s) (xs : List Segment)
    (path : Schedule s (xs.map Cut.delivered))
    (measured : ∀ b ∈ xs, b.cap = cap ∧ complete b.job.packets) :
    ∃ labels, GoalProtocol.Steps cap s labels
        (MultiWindow.execute s ((xs.map Cut.delivered).flatMap Cut.actions)) ∧
      labels.length = 2 * xs.length ∧
      labels.filterMap posted = (xs.map Cut.delivered).flatMap Cut.turns ∧
      labels.flatMap GoalProtocol.Label.debits =
        ((xs.map Cut.delivered).flatMap Cut.billed).map Session.Receipt.call := by
  induction xs generalizing s with
  | nil => exact ⟨[],.nil _,rfl,rfl,rfl⟩
  | cons b xs ih =>
    obtain ⟨⟨g,delivery⟩,rest⟩ := path
    obtain ⟨same,known⟩ := measured b (by simp)
    obtain ⟨first,last,ready,_⟩ := project ok delivery known
    obtain ⟨ls,run,len,turns,bill⟩ := ih ready rest
      (fun c mem => measured c (List.mem_cons_of_mem _ mem))
    rw [same] at first last
    refine ⟨⟨.dispatch true,.sent,[]⟩ :: label b.waiting.turn g b.job.prior b.last :: ls,
      .cons first (.cons last run),?_,?_,?_⟩
    · simp only [List.length_cons,len]; omega
    · exact congrArg (List.cons b.waiting.turn) turns
    · simp [label,Cut.billed,bill,Segment.events,Segment.job,packet,charge,Function.comp_def]

namespace Witness
open BlockReplay (attempt text)

-- Same launch and first paid attempt as GoalProtocol.Demo. The rejected
-- block request is charged; it is not a finished first turn.
@[coder_level 3] def start := GoalProtocol.Demo.a.2
@[coder_level 1] def goal := GoalProtocol.Demo.g 1 0
@[coder_level 1] def initial := Posting.beginTurn GoalProtocol.Demo.held goal false
@[coder_level 0] def one := stamp initial
@[coder_level 0] def first := {initial with phase := Phase.owed}
@[coder_level 2] def mid := record first attempt
@[coder_level 0] def two := stamp mid
@[coder_level 0] def second := {mid with phase := Phase.owed}
@[coder_level 0] def other := {two with turn := {two.turn with owner := 18}}
@[coder_level 2] def done := record second text

@[coder_level 3] theorem ready : MultiWindow.Ready 17 start := by
  exact ⟨AccountedGoal.preserve (AccountedGoal.initial 17) ⟨none,GoalProtocol.Demo.launch.event⟩,rfl⟩

@[coder_level 1] def short : List (Event × Effect) :=
  [(Event.ask true,Effect.send one),(Event.callback one attempt,Effect.post one attempt)]

@[coder_level 2] theorem prefix_path : Posting.Attempts none initial short mid := by
  refine .cons (e := (Event.ask true,Effect.send one)) (t := first) rfl ?_
  exact .cons (e := (Event.callback one attempt,Effect.post one attempt)) rfl .nil

-- Bare measured settlement accepts the singleton. The physical execution
-- has a paid response but no delivered segment with this packet list.
@[coder_level 3] theorem contrast :
    let h := GoalProtocol.Demo.held
    let shortClose := GoalProtocol.close h goal [] attempt
    GoalProtocol.Step none h shortClose.1 shortClose.2 ∧
    shortClose.2.localState.pending = false ∧ shortClose.2.meter.bill.calls = 1 ∧
    mid.phase = .ready ∧ mid.data.goal.status = .active ∧ mid.data.goal.used = 27 ∧
    mid.data.meter.bill.calls = 1 ∧
    (∀ b : Segment, b.job.prior = [] → b.last = attempt → ¬ Delivered start b goal) ∧
    perform none mid .stop = (.park,{mid with phase := .closed}) := by
  intro h shortClose
  have simple : GoalProtocol.Step none h shortClose.1 shortClose.2 :=
    .settle h goal [] attempt rfl rfl (by intro p hp; simp at hp; subst p; rfl)
      ⟨⟨rfl,rfl⟩,by simp,trivial⟩
  refine ⟨simple,rfl,rfl,rfl,rfl,rfl,rfl,?_,rfl⟩
  intro b prior last
  exact premature (cap := none) (permit := true) (seen := false) (u := mid)
    (log := [(Event.ask true,Effect.send one)]) (e := .callback one attempt) (k := one)
    ready rfl prefix_path (by simp [BlockReplay.attempt]) rfl prior last

@[coder_level 1] def prior := short ++
  [(Event.ask true,Effect.send two),(Event.callback one attempt,Effect.refuse),(Event.callback other text,Effect.refuse)]

@[coder_level 2] theorem full : Posting.Attempts none initial
    (prior ++ [(Event.callback two text,Effect.post two text)]) done := by
  refine .cons (e := (Event.ask true,Effect.send one)) (t := first) rfl ?_
  refine .cons (e := (Event.callback one attempt,Effect.post one attempt)) (t := mid) rfl ?_
  refine .cons (e := (Event.ask true,Effect.send two)) (t := second) rfl ?_
  refine .cons (e := (Event.callback one attempt,Effect.refuse)) (t := second) rfl ?_
  refine .cons (e := (Event.callback other text,Effect.refuse)) (t := second) rfl ?_
  exact .cons (e := (Event.callback two text,Effect.post two text)) rfl .nil

-- The second payment closes the SAME logical turn. The rejected duplicate
-- and same-serial foreign callback are part of the certified attempt list.
@[coder_level 3] theorem positive :
    one.turn = two.turn ∧ one.serial ≠ two.serial ∧ other.serial = two.serial ∧
    other.turn.owner ≠ two.turn.owner ∧ done.phase = .closed ∧
    ∃ b : Segment, b.events = prior ++ [(.callback two text,.post two text)] ∧
      Delivered start b goal ∧ b.job.packets = [attempt,text] ∧
      let t := MultiWindow.step start (.turn b.job)
      GoalProtocol.Steps none start [⟨.dispatch true,.sent,[]⟩,label two.turn goal [attempt] text] t ∧
      Lifecycle.Retired t.localState two.turn ∧
      t.localState.goal = some ⟨1,.active,some 271,54,1⟩ ∧ t.meter.bill.calls = 2 := by
  have known : complete [attempt,text] := by
    intro p hp; simp at hp; rcases hp with rfl | rfl <;> rfl
  obtain ⟨_,_,_,closed,b,raw,delivery,_,ps,_,_,path,_,gone,localEq,meter,_⟩ :=
    bridge (cap := none) (permit := true) (seen := false) (g := goal) (log := prior)
      (e := .callback two text) (k := two) (p := text) (u := done)
      ready rfl rfl full (.inl rfl) known
  exact ⟨rfl,by decide,rfl,by decide,closed,b,raw,delivery,ps,path,gone,localEq,by rw [meter]; rfl⟩

end Witness
end Coder.System.PhysicalClose
