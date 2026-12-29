import Coder.System.PublishPair
import Coder.System.AccountedGoal

/-! A new goal, not a resume. The FreshPair and Bridge histories agree
from the first send on their session projection; the prehistories differ.
The first local run and goal revision do not name a provider conversation. -/
namespace Coder.System.FreshPair
open SecondWriter AccountedGoal
variable (p : Bridge.Profile) (q : Plan)

@[coder_level 1] def joint (s : Session.State) : Joint :=
  ⟨{owner := p.cfg.owner,goal := some s.goal,revision := 1,run := 1,
    issued := s.goal.turn,pending := s.pending},{bill := s.bill}⟩

@[coder_level 1] def create (n : Nat) : Proposal :=
  ⟨p.cfg.cap,.command (.replace ⟨p.cfg.objective,n⟩ p.cfg.budget .plain) {}⟩
@[coder_level 0] def ask : Proposal := ⟨p.cfg.cap,.dispatch true⟩
@[coder_level 0] def id (n : Nat) : Lifecycle.Key := ⟨p.cfg.owner,1,1,n⟩
@[coder_level 1] def post (n : Nat) (r : Session.Receipt) : Proposal :=
  ⟨p.cfg.cap,.reply ⟨id p n,r⟩⟩

@[coder_level 3] theorem begin_run {d} (launch : Launch p q d) {n : Nat}
    (text : 0 < n ∧ n ≤ 4000) (size : ∀ b ∈ p.cfg.budget, b < 2^64) :
    let seed := start p.cfg.owner
    let submitted := advance seed (create p n)
    result seed (create p n) = .started ∧ result submitted (ask p) = .sent ∧
    advance submitted (ask p) = joint p (waiting p q) := by
  intro seed submitted
  have price := (enter p q launch).2.2.2.2.2.2.2.2.2.2.2.2.2
  have free : allowed seed.meter p.cfg.cap = true := decide_eq_true price
  have fit : p.cfg.budget.any (fun b => b == 0 || decide (2^64 ≤ b)) = false ∧
      p.cfg.budget.any (· = 0) = false := by
    cases b : p.cfg.budget with
    | none => simp
    | some cap =>
      have pos := p.admissible cap b
      have small := size cap b
      simp [Nat.ne_of_gt pos,Nat.not_le_of_gt small]
  have created : Lifecycle.command seed.localState
      (.replace ⟨p.cfg.objective,n⟩ p.cfg.budget .plain) {} =
      (.started,{owner := p.cfg.owner,goal := some {objective := p.cfg.objective,budget := p.cfg.budget},run := 1,revision := 1}) := by
    simp [seed,start,Lifecycle.command,Lifecycle.Text.ok,text,fit.1,Lifecycle.launch,
      Lifecycle.Checks.pass,fit.2]
  have auth : authorize seed.meter (create p n) =
      .command (.replace ⟨p.cfg.objective,n⟩ p.cfg.budget .plain) {} := by
    simp [authorize,create,free]
  have paid : submitted.meter = seed.meter := by
    simp only [submitted,advance,auth,impact,Lifecycle.apply,created,↓reduceIte]
    rfl
  have state : submitted.localState =
      {owner := p.cfg.owner,goal := some {objective := p.cfg.objective,budget := p.cfg.budget},run := 1,revision := 1} := by simp [submitted,advance,auth,Lifecycle.next,Lifecycle.apply,created]
  refine ⟨by simp [result,auth,Lifecycle.apply,created],?_,?_⟩
  · simp [result,ask,authorize,paid,free,state,Lifecycle.apply,Lifecycle.send]
  · simp only [advance,ask,authorize,paid,free,state]; rfl

@[coder_level 3] theorem continue_run {d l} (held : Reachable (SecondWriter.system p q) (d,.held l)) :
    let first := joint p (waiting p q)
    let progress := joint p (middle p q)
    let second := joint p (pending p q l)
    result first (post p 1 q.text) = .settled ∧
    advance first (post p 1 q.text) = progress ∧ result progress (ask p) = .sent ∧
    advance progress (ask p) = second ∧ result second (post p 2 q.turn.receipt) = .settled ∧
    advance second (post p 2 q.turn.receipt) = joint p (final p q l) := by
  intro first progress second
  have auth := (bound p q held).launch
  have live : (middle p q).goal.status = .active := auth.2.2.2.2.1
  have paid : allowed progress.meter p.cfg.cap = true := decide_eq_true auth.2.2.2.2.2.2.2.2
  have turn : (middle p q).goal.turn = 1 := by
    simp [middle,waiting,Session.posted,Session.dispatched,Session.initial,Goal.settle]
  have send : authorize progress.meter (ask p) = .dispatch true := by simp [authorize,ask,paid]
  have w : (waiting p q).pending = true := rfl
  have w1 : (waiting p q).goal.turn = 1 := rfl
  have idle : (middle p q).pending = false := rfl
  have outstanding : (pending p q l).pending = true := rfl
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · simp [result,first,joint,post,authorize,Lifecycle.apply,Lifecycle.receive,Lifecycle.key,id,
      waiting,Session.dispatched,Session.initial]
  · simp [advance,first,progress,joint,post,authorize,impact,Lifecycle.next,Lifecycle.apply,
      Lifecycle.receive,Lifecycle.key,id,Lifetime.step,decode,turn,w,w1]
    exact ⟨⟨rfl,rfl⟩,rfl⟩
  · rw [result,send]
    simp [Lifecycle.apply,Lifecycle.send,progress,joint,live,idle]
  · rw [advance,send]
    simp [progress,joint,Lifecycle.next,Lifecycle.apply,Lifecycle.send,idle,live,impact,Lifetime.step,
      second,pending,Session.dispatched]
    <;> rfl
  · have eq : (pending p q l).goal.turn = 2 := by simp [pending,Session.dispatched,turn]
    simp [result,second,joint,post,authorize,Lifecycle.apply,Lifecycle.receive,Lifecycle.key,id,eq]
    <;> rfl
  · have eq : (pending p q l).goal.turn = 2 := by simp [pending,Session.dispatched,turn]
    have last : (final p q l).goal.turn = 2 := by
      simp [final,Session.posted,Goal.settle,eq]; split <;> rfl
    simp [advance,second,joint,post,authorize,impact,Lifecycle.next,Lifecycle.apply,
      Lifecycle.receive,Lifecycle.key,id,Lifetime.step,decode,eq,last,outstanding]
    exact ⟨⟨rfl,rfl⟩,rfl⟩

@[coder_level 3] theorem joined {d l} (held : Reachable (SecondWriter.system p q) (d,.held l))
    {n : Nat} (text : 0 < n ∧ n ≤ 4000) (size : ∀ b ∈ p.cfg.budget, b < 2^64)
    {k i t} (hit : PublishPair.Submit p q (d,.done l) k i true t) :
    let u := joint p (final p q l)
    [create p n,ask p,post p 1 q.text,ask p,post p 2 q.turn.receipt].foldl advance (start p.cfg.owner) = u ∧
    Reachable (AccountedGoal.system p.cfg.owner) u ∧ Valid p.cfg.owner u ∧
    u.localState.goal = some t.lock.core.disk.state.goal ∧ u.meter.bill = t.lock.core.disk.state.bill ∧
    ∀ j ∈ [1,2], ∀ (xs : List Proposal) r,
      let later := xs.foldl advance u
      result later (post p j r) = .stale ∧ advance later (post p j r) = later := by
  intro u
  have launch := ((SecondWriter.safe p q).reachable held).1
  obtain ⟨_,_,one⟩ := begin_run p q launch text size
  obtain ⟨_,paid,_,sent,_,done⟩ := continue_run p q held
  let xs := [create p n,ask p,post p 1 q.text,ask p,post p 2 q.turn.receipt]
  have hist : xs.foldl advance (start p.cfg.owner) = u := by
    simp only [xs,List.foldl_cons,List.foldl_nil]; rw [one,paid,sent,done]
  have reach := AccountedGoal.reachable p.cfg.owner xs
  rw [hist] at reach
  have ok := (AccountedGoal.safe p.cfg.owner).reachable reach
  have disk : t.lock.core.disk = snapshot p q l := by
    cases hit with
    | saved auth =>
      obtain ⟨_,_,r,stage,eq⟩ := auth
      change Point.done l = .done r at stage
      cases stage; rw [eq]; rfl
  refine ⟨hist,reach,ok,by rw [disk]; rfl,by rw [disk]; rfl,?_⟩
  intro j mem ys r
  have turn : (final p q l).goal.turn = 2 := by
    have prev : (middle p q).goal.turn = 1 := by
      simp [middle,waiting,Session.posted,Session.dispatched,Session.initial,Goal.settle]
    simp [final,pending,Session.posted,Session.dispatched,prev,Goal.settle]; split <;> rfl
  have dead : Lifecycle.Retired u.localState (id p j) := by
    have idle : (final p q l).pending = false := rfl
    simp [Lifecycle.Retired,u,joint,id,turn,idle]; simp at mem; omega
  exact AccountedGoal.stale ok ⟨id p j,r⟩ dead ys p.cfg.cap

end Coder.System.FreshPair
