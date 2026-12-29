import Coder.System.OwnerMachine

/-! One fresh writer and one submitted Session goal. The writer reserves
before send. Its matching paid reply becomes a debt before settlement.
No tool execution, VM visit production, price computation or disk claim. -/
namespace Coder.System.Authority.WriterTurn
open Ownership

@[coder_level 1] def begin (t : Lifecycle.Text) (b : Nat) : Action :=
  .edit ⟨none,.replace t (some b) .plain,{}⟩

-- The first local revision, run and issued turn are all 1. The external
-- invocation label is separate and supplies Session.Config.run instead.
@[coder_level 1] def question (g : Grant) (inv : Nat) : Question :=
  ⟨g,⟨g.binding.root.record,1,1,1⟩,inv,none,0⟩

@[coder_level 0] def exchange (q : Question) (channel : Nat) : Exchange := ⟨q,0,channel⟩

@[coder_level 1] def answer (x : Exchange) (r : Session.Receipt) (stamp id : Nat) : Answer :=
  ⟨x,0,stamp,0,r,[id]⟩

@[coder_level 2] def cfg (s : Selection) (t : Lifecycle.Text) (b limit inv : Nat) : Session.Config :=
  ⟨s.binding.root.record,inv,t.label,some b,limit,none⟩

@[coder_level 2] def pending (c : Session.Config) : Session.State :=
  Session.dispatched (Session.initial c) ⟨c.limit - 1,[Session.fresh c (Session.initial c)]⟩

-- Explicit endpoints are useful to a parent synchronizing these cuts.
-- In particular a processed edit with an invalid verdict is NOT ready.
@[coder_level 2] def ready (s : Selection) (t : Lifecycle.Text) (b : Nat) : State :=
  let goal : Goal.State := {objective := t.label,budget := some b}
  let localState : Lifecycle.State := ⟨s.binding.root.record,some goal,1,1,0,false⟩
  ⟨s,⟨localState,{}⟩,[],none⟩

@[coder_level 2] def reserved (s : Selection) (t : Lifecycle.Text) (b : Nat) (q : Question) : State :=
  let u := ready s t b
  {u with
    goal := {u.goal with localState := {u.goal.localState with issued := 1,pending := true}},
    outstanding := some {question := q}}

@[coder_level 2] def flight (s : Selection) (t : Lifecycle.Text) (b : Nat) (x : Exchange) : State :=
  {reserved s t b x.request with outstanding := some ⟨x.request,[],.waiting x⟩}

@[coder_level 2] def due (s : Selection) (t : Lifecycle.Text) (b : Nat) (a : Answer) : State :=
  {reserved s t b a.source.request with outstanding := some ⟨a.source.request,[],.due a⟩}

@[coder_level 3] def done (s : Selection) (t : Lifecycle.Text) (b : Nat) (a : Answer) : State :=
  let u := due s t b a
  {u with goal := AccountedGoal.advance u.goal (entry a),journal := [a],outstanding := none}

variable {s : Selection} {g : Grant} {t : Lifecycle.Text} {b limit : Nat}

@[coder_level 3] theorem started (s : Selection) (text : t.ok = true) (pos : 0 < b)
    (small : b < 2^64) :
    let i : Intent := ⟨none,.replace t (some b) .plain,{}⟩
    AccountedGoal.result (initial s).goal (intent i) = .started ∧
    attempt (initial s) (begin t b) = some (ready s t b) := by
  intro i
  have hit : Lifecycle.apply AccountedGoal.decode (initial s).goal.localState
      (AccountedGoal.authorize (initial s).goal.meter (intent i)) =
      (.started,(ready s t b).goal.localState) := by
    change Lifecycle.command {owner := s.binding.root.record} (.replace t (some b) .plain) {} = _
    simp [Lifecycle.command,text,Nat.ne_of_gt pos,Nat.not_le_of_gt small,Lifecycle.launch,
      Lifecycle.Checks.pass,ready]
  refine ⟨congrArg Prod.fst hit,?_⟩
  change some (command (initial s) i) = _
  have impact : AccountedGoal.impact (initial s).goal.localState
      (AccountedGoal.authorize (initial s).goal.meter (intent i)) = .retire := by
    change (if (Lifecycle.apply AccountedGoal.decode (initial s).goal.localState
      (AccountedGoal.authorize (initial s).goal.meter (intent i))).1 = .started then
      Lifetime.Change.retire else .keep) = _
    rw [hit]; rfl
  simp only [command,AccountedGoal.advance,Lifecycle.next,hit,impact]
  rfl

@[coder_level 3] theorem reserve (auth : authority s = some g) (t : Lifecycle.Text) (b inv : Nat) :
    let q := question g inv
    attempt (ready s t b) (.reserve none q) = some (reserved s t b q) := by
  intro q
  have key : q.turn = Lifecycle.key (AccountedGoal.advance (ready s t b).goal (propose none)).localState := by
    change Lifecycle.Key.mk g.binding.root.record 1 1 1 = ⟨s.binding.root.record,1,1,1⟩
    rw [(authorized auth).1]
  have eq : authority (ready s t b).selection = some q.grant := auth
  simp only [attempt,issue,eq,beq_self_eq_true,key]
  rfl

@[coder_level 3] theorem send (auth : authority s = some g) (t : Lifecycle.Text) (b inv channel : Nat) :
    let q := question g inv
    let x := exchange q channel
    attempt (reserved s t b q) (.send x) = some (flight s t b x) := by
  intro q x
  simp [attempt,launch,reserved,ready,auth,x,exchange,q,question,flight]

@[coder_level 2] theorem receive (s : Selection) (t : Lifecycle.Text) (b : Nat) (x : Exchange)
    (r : Session.Receipt) (stamp id : Nat) :
    let a := answer x r stamp id
    attempt (flight s t b x) (.response x (.paid a)) = some (due s t b a) := by
  simp [attempt,observe,flight,update,answer,reserved,ready,due]

@[coder_level 3] theorem steps (auth : authority s = some g) (text : t.ok = true)
    (pos : 0 < b) (small : b < 2^64) (inv channel : Nat) (r : Session.Receipt) (stamp id : Nat) :
    let q := question g inv
    let x := exchange q channel
    let a := answer x r stamp id
    attempt (initial s) (begin t b) = some (ready s t b) ∧
    attempt (ready s t b) (.reserve none q) = some (reserved s t b q) ∧
    attempt (reserved s t b q) (.send x) = some (flight s t b x) ∧
    attempt (flight s t b x) (.response x (.paid a)) = some (due s t b a) ∧
    attempt (due s t b a) .settle = some (done s t b a) := by
  intro q x a
  exact ⟨(started s text pos small).2,reserve auth t b inv,send auth t b inv channel,
    receive s t b x r stamp id,rfl⟩

@[coder_level 3] theorem session (s : Selection) (t : Lifecycle.Text) (pos : 0 < b)
    (room : 0 < limit) (inv : Nat) :
    let c := cfg s t b limit inv
    Session.Admissible c ∧
    Session.step c (Session.initial c) (.send (Session.fresh c (Session.initial c))) = some (pending c) ∧
    Reachable (Session.machine c) (pending c) ∧ (pending c).pending = true ∧
    (pending c).goal.status = .active := by
  intro c
  have ok : Session.Admissible c := by simpa [c,cfg,Session.Admissible,Option.mem_def] using pos
  have hit : Session.step c (Session.initial c) (.send (Session.fresh c (Session.initial c))) =
      some (pending c) := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt room)
    simp [c,cfg,Session.step,Session.ticket,Session.initial,Session.gate,SigilGoal.allowed,
      Spending.policy,Spending.rules,Spending.Pattern.test,Sigil.claim,Sigil.ready,pending]
  exact ⟨ok,hit,.next (e := Session.Event.send (Session.fresh c (Session.initial c))) (.start ⟨rfl,ok⟩) hit,rfl,rfl⟩

-- The Session ticket is a logical issue. It is unchanged by the physical
-- send and by retaining the reply. The two posts are synchronized below.
@[coder_invariant, coder_level 3] def Agrees (c : Session.Config) (w : State) (u : Session.State) : Prop :=
  w.goal.localState.owner = c.owner ∧ w.goal.localState.goal = some u.goal ∧
  w.goal.localState.pending = u.pending ∧ w.goal.localState.issued = u.goal.turn ∧
  w.goal.meter = {bill := u.bill} ∧ w.journal.length = u.bill.calls

@[coder_level 3] theorem waiting (s : Selection) (t : Lifecycle.Text) (b limit inv : Nat) (a : Answer) :
    let c := cfg s t b limit inv
    let u := pending c
    Agrees c (reserved s t b a.source.request) u ∧ Agrees c (flight s t b a.source) u ∧
    Agrees c (due s t b a) u ∧ u.tickets.used = [Session.key c 1] ∧ u.bill.calls = 0 := by
  intro c u
  exact ⟨⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

@[coder_level 3] theorem finalGoal (s : Selection) (t : Lifecycle.Text) (b limit inv : Nat) (a : Answer)
    (key : a.source.request.turn = ⟨s.binding.root.record,1,1,1⟩) :
    let c := cfg s t b limit inv
    let u := Session.posted c (pending c) a.payload
    Agrees c (done s t b a) u := by
  intro c u
  have same : a.source.request.turn = Lifecycle.key (due s t b a).goal.localState := key
  have busy : (due s t b a).goal.localState.pending = true := rfl
  unfold Agrees done
  simp only [AccountedGoal.advance,entry,AccountedGoal.authorize,Lifecycle.next,Lifecycle.apply,
    Lifecycle.receive,AccountedGoal.impact,same,busy,and_self,ite_true]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

@[coder_level 3] theorem returns (c : Session.Config) (r : Session.Receipt)
    (reach : Reachable (Session.machine c) (pending c)) :
    let p := pending c
    let u := Session.posted c p r
    let id := Session.fresh c (Session.initial c)
    Session.step c p (.post id r) = some u ∧ Reachable (Session.machine c) u ∧
    u.pending = false ∧ u.bill.calls = 1 ∧ u.goal.used = r.amount.getD 0 ∧
    Lifetime.Balanced {bill := u.bill} u.goal.used ∧
    (∀ v r', Session.step c u (.post v r') = none) := by
  intro p u id
  have hit : Session.step c p (.post id r) = some u := by
    have same : id = Session.fresh c p := rfl
    simp [Session.step,same,show p.pending = true from rfl,u]
  have meter := Lifetime.posted c p r (Session.balanced c reach) rfl
  have amount : u.goal.used = 0 + r.amount.getD 0 := meter.2.1
  exact ⟨hit,.next (e := Session.Event.post id r) reach hit,rfl,rfl,
    amount.trans (Nat.zero_add _),meter.2.2,fun _ _ => rfl⟩

@[coder_level 2] theorem reached {w v : State} {a : Action} (live : Reachable (machine s) w)
    (hit : attempt w a = some v) : Reachable (machine s) v := by
  apply Reachable.next (e := (a,true)) live
  change true = (attempt w a).isSome ∧ v = next w a
  simp [next,hit]

@[coder_level 3] theorem writer (auth : authority s = some g) (text : t.ok = true)
    (pos : 0 < b) (small : b < 2^64) (inv channel : Nat) (r : Session.Receipt) (stamp id : Nat) :
    let q := question g inv
    let x := exchange q channel
    let a := answer x r stamp id
    Reachable (machine s) (ready s t b) ∧ Reachable (machine s) (reserved s t b q) ∧
    Reachable (machine s) (flight s t b x) ∧ Reachable (machine s) (due s t b a) ∧
    Reachable (machine s) (done s t b a) := by
  intro q x a
  obtain ⟨edit,book,fire,got,pay⟩ := steps auth text pos small inv channel r stamp id
  have first := reached (s := s) (.start rfl) edit
  have second := reached first book
  have third := reached second fire
  have fourth := reached third got
  exact ⟨first,second,third,fourth,reached fourth pay⟩

@[coder_level 3] theorem joined (auth : authority s = some g) (text : t.ok = true)
    (pos : 0 < b) (small : b < 2^64) (room : 0 < limit) (inv channel : Nat)
    (r : Session.Receipt) (stamp id : Nat) :
    let c := cfg s t b limit inv
    let q := question g inv
    let x := exchange q channel
    let a := answer x r stamp id
    let p := pending c
    let u := Session.posted c p r
    let w := done s t b a
    Reachable (Session.machine c) p ∧ Reachable (Session.machine c) u ∧
    Reachable (machine s) (flight s t b x) ∧ Reachable (machine s) (due s t b a) ∧
    Reachable (machine s) w ∧ Agrees c (reserved s t b q) p ∧ Agrees c (flight s t b x) p ∧
    Agrees c (due s t b a) p ∧ Agrees c w u ∧ w.journal = [a] ∧ w.outstanding = none ∧
    w.goal.meter.bill = u.bill ∧ Lifetime.Balanced w.goal.meter u.goal.used ∧
    Lifecycle.used w.goal.localState = u.goal.used ∧ u.goal.used = r.amount.getD 0 ∧
    w.goal.localState.goal = some u.goal ∧ u.bill.calls = 1 ∧ post w = none ∧
    (∀ v r', Session.step c u (.post v r') = none) := by
  intro c q x a p u w
  obtain ⟨_,_,start,_,_⟩ := session s t pos room inv
  obtain ⟨_,finish,_,calls,amount,balanced,no⟩ := returns c r start
  obtain ⟨_,_,live,held,closed⟩ := writer auth text pos small inv channel r stamp id
  obtain ⟨reservedEq,flightEq,dueEq,_⟩ := waiting s t b limit inv a
  have key : a.source.request.turn = ⟨s.binding.root.record,1,1,1⟩ := by
    change Lifecycle.Key.mk g.binding.root.record 1 1 1 = _
    rw [(authorized auth).1]
  have eq : Agrees c w u := finalGoal s t b limit inv a key
  have goal := eq.2.1
  have meter := eq.2.2.2.2.1
  exact ⟨start,finish,live,held,closed,reservedEq,flightEq,dueEq,eq,rfl,rfl,
    congrArg Lifetime.Meter.bill meter,meter.symm ▸ balanced,by rw [Lifecycle.used,goal]; rfl,
    amount,goal,calls,rfl,no⟩

-- The modeled visit belongs to Session, not to the optional writer VM
-- field. This ties the first ticket and writer turn to the same record.
@[coder_level 3] theorem address (auth : authority s = some g) (t : Lifecycle.Text)
    (b limit inv channel : Nat) (r : Session.Receipt) (stamp id : Nat) :
    let c := cfg s t b limit inv
    let q := question g inv
    let x := exchange q channel
    let a := answer x r stamp id
    q.grant = g ∧ q.turn = Lifecycle.key (flight s t b x).goal.localState ∧
    q.turn = ⟨c.owner,1,1,1⟩ ∧ q.visit = none ∧ q.occurrence = 0 ∧ x.ordinal = 0 ∧
    (pending c).tickets.used = [⟨q.invocation,q.turn.owner,0,q.turn.turn⟩] ∧
    a.source = x ∧ a.payload = r ∧ a.tools = [id] ∧ slot a ⟨0,Nat.zero_lt_succ 0⟩ = ⟨x,stamp,0⟩ := by
  intro c q x a
  have key : q.turn = ⟨c.owner,1,1,1⟩ := by
    change Lifecycle.Key.mk g.binding.root.record 1 1 1 = _
    rw [(authorized auth).1]; rfl
  exact ⟨rfl,key,key,rfl,rfl,rfl,by rw [key]; rfl,rfl,rfl,rfl,rfl⟩

-- Project status as well as units. Zero contribution from missing data
-- cannot be interpreted as a known zero or permission to continue.
@[coder_level 3] theorem limits (auth : authority s = some g) (text : t.ok = true)
    (pos : 0 < b) (small : b < 2^64) (room : 0 < limit) (inv channel : Nat)
    (r : Session.Receipt) (stamp id : Nat) :
    let c := cfg s t b limit inv
    let a := answer (exchange (question g inv) channel) r stamp id
    let w := done s t b a
    let u := Session.posted c (pending c) r
    w.goal.localState.goal.map Goal.State.status = some u.goal.status ∧
    (r.amount = none → u.goal.status = .usageLimited ∧ u.estimated = true) ∧
    (∀ n, r.amount = some n → b ≤ n → u.goal.status = .budgetLimited) := by
  intro c a w u
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,goal,_⟩ := joined auth text pos small room inv channel r stamp id
  refine ⟨by rw [show w.goal.localState.goal = some u.goal from goal]; rfl,?_,?_⟩
  · intro missing
    change (Goal.settle (pending c).goal r.amount r.update).status = .usageLimited ∧ _
    rw [missing]
    exact ⟨by simp [pending,c,cfg,Session.dispatched,Session.initial,Goal.settle,Nat.ne_of_gt pos],
      by simp [u,Session.posted,missing,show (pending c).goal.status = .active from rfl]⟩
  · intro n someN high
    change (Goal.settle (pending c).goal r.amount r.update).status = .budgetLimited
    rw [someN]
    exact Goal.budget_first _ n b r.update rfl rfl (by change b ≤ 0+n; omega)

namespace Controls

-- Identical visible flags do not revive this already reserved question.
@[coder_level 3] theorem rotated (auth : authority s = some g) (text : t.ok = true)
    (pos : 0 < b) (small : b < 2^64) (inv channel : Nat) :
    let q := question g inv
    let v := reserved s t b q
    let stale := change v s.policy
    let x := exchange q channel
    Reachable (machine s) v ∧ Reachable (machine s) stale ∧
    stale.selection.policy = v.selection.policy ∧ stale.outstanding = v.outstanding ∧
    attempt v (.send x) = some (flight s t b x) ∧ (∀ y, attempt stale (.send y) = none) := by
  intro q v stale x
  have first := reached (s := s) (.start rfl) (started s text pos small).2
  have live := reached first (reserve auth t b inv)
  have turn : attempt v (.rotate s.policy) = some stale := rfl
  exact ⟨live,reached live turn,rfl,rfl,send auth t b inv channel,revoked ((safe s).reachable live) s.policy⟩

-- A syntactically identical request at the same ordinal cannot answer for
-- the waiting channel, even if only the paid answer's source is changed.
@[coder_level 2] theorem wrongChannel (s : Selection) (t : Lifecycle.Text) (b : Nat) (x : Exchange)
    (r : Session.Receipt) (stamp id : Nat) :
    let y := {x with channel := x.channel + 1}
    let w := flight s t b x
    let a := answer y r stamp id
    attempt w (.response y (.paid a)) = none ∧ attempt w (.response x (.paid a)) = none ∧
    attempt w (.response x (.paid (answer x r stamp id))) = some (due s t b (answer x r stamp id)) := by
  intro y w a
  have diff : y ≠ x := fun eq => Nat.succ_ne_self _ (congrArg Exchange.channel eq)
  refine ⟨channel_mismatch (p := ⟨x.request,[],.waiting x⟩) (x := x) (s := w) rfl rfl
    (Nat.succ_ne_self _) _,?_,receive s t b x r stamp id⟩
  simp [w,attempt,observe,flight,update,a,answer,diff]

end Controls
end Coder.System.Authority.WriterTurn
