import Coder.System.HandlePath

/-! Reachable text-answer windows of borrowed Full. A single open, one
logical call per turn, stable authority, fits and no repairs. Both the
private frame and pending session are carried by the previous path. The
per-window inputs are occurrences, never precomputed gate bits. -/
namespace Coder.System.Route
open Session Handles HandlePath PendingInputs Sample

@[coder_level 1] structure Reply where
  signals : List Input := []
  receipt : Receipt
  inbox : Inbox
  changes : List Change := []

@[coder_level 2] def observe (c : Config) (p : State) (r : Reply) :=
  sampled (r.changes.foldl Sample.apply r.inbox) (posted c (latched p r.signals) r.receipt)

-- Index by the pre-send and pending states, response, and actual private
-- frame. In particular the next step cannot supply a new initial host.
@[coder_level 3] inductive Window (c : Config) : Nat → State → State → Reply → Frame → Prop where
  | first {p f} (r) : Admissible c →
      step c (initial c) (.send (fresh c (initial c))) = some p →
      start c.limit = some f → Window c 0 (initial c) p r f
  | next {i s p r f es h a u g} (q) : Window c i s p r f →
      Run c (observe c p r) (.final f.host) es (.sent h a (some u)) →
      resume c (observe c p r) f = some g → Window c (i+1) (observe c p r) u q g

variable {c : Config} {i : Nat} {s p : State} {r : Reply} {f : Frame}

@[coder_level 3] theorem align (w : Window c i s p r f) :
    Reachable (machine c) s ∧ step c s (.send (fresh c s)) = some p ∧
    s.bill.calls = i ∧ Aligned c (observe c p r) i f := by
  have post {i s p r f} (live : Reachable (machine c) s)
      (hit : step c s (.send (fresh c s)) = some p) (num : s.bill.calls = i)
      (eq : f = expected c.limit i) : Aligned c (observe c p r) i f := by
    obtain ⟨_,out⟩ := settlement c live hit r.signals r.receipt
    obtain ⟨ready,_,bill,_⟩ := Sample.settled c (out.settled i) (r.changes.foldl Sample.apply r.inbox)
    exact ⟨ready,(congrArg Accounting.Ledger.calls bill).trans (out.calls.trans (by rw [num])),eq⟩
  induction w with
  | first r ok hit openedFrame =>
    have live : Reachable (machine c) (initial c) := .start ⟨rfl,ok⟩
    obtain ⟨_,l,ticketed,_⟩ := Session.sent c hit
    have room : 0 < c.limit := (ticket_spec c _ l ticketed).1.2.2.2.2.2.1
    exact ⟨live,hit,rfl,post live hit rfl (Option.some.inj (openedFrame.symm.trans (opened _ room)))⟩
  | @next i s p r f es h a u g q _ run resumed ih =>
    obtain ⟨_,_,_,ready,num,rfl⟩ := ih
    let t := observe c p r
    have a0 : Aligned c t i (expected c.limit i) := ⟨ready,num,rfl⟩
    have init : Fits c t i (.final (expected c.limit i).host) [] := ⟨rfl,rfl⟩
    obtain ⟨_,_,_,l,grant,eq⟩ := HandlePath.history a0 init run
    have hit : step c t (.send (fresh c t)) = some u := by
      simp only [step,ite_true,grant,Option.map_some]; exact eq.symm
    have go := (Handles.decision a0).2.2.2.2.1.mpr (Option.isSome_iff_exists.mpr ⟨l,grant⟩)
    have eqFrame := next_frame ready num ((gate_iff ready num).mp go)
    exact ⟨ready.1,hit,num,post ready.1 hit num (Option.some.inj (resumed.symm.trans eqFrame))⟩

-- Only the borrowed slot of this open maps to this owner. FinishView
-- unlocks it; a still-pending view never projects a ready queue token.
@[coder_level 1] def token (c : Config) (h : Host) : Option Nat :=
  if h.pendingView.isNone && h.delivery == some 0 then some c.owner else none

@[coder_level 1] def sealed (f : Frame) := {f.host with pendingView := none}

@[coder_level 1] def inboxLines (r : Reply) :=
  r.changes.foldl (update (visible r.inbox)) (contents r.inbox)

@[coder_level 3] def readGate (c : Config) (s : State) (r : Reply) (h : Host) : SigilGoal.Gate :=
  let bill := Accounting.record s.bill r.receipt.call
  ⟨c.owner,token c h,h.turns,h.bound,decide (.enqueue ∈ r.signals) || !(inboxLines r).isEmpty,
   decide (.cancel ∈ r.signals),c.cap,Accounting.publish bill.priced (bill.cost + bill.extra)⟩

@[coder_level 3] theorem source (w : Window c i s p r f) :
    let t := observe c p r
    let h := sealed f
    let q := queue c t h f.obj.value
    let k := readGate c s r h
    token c f.host = none ∧ finishView f.host f.turn.value f.context.value = some h ∧
    k = gate c t ∧ t.goal = Goal.settle p.goal r.receipt.amount r.receipt.update ∧
    (∀ n, SigilQueue.delivery (k.finalized,n) (.deliver c.owner) = (token c q.1,n+1)) ∧
    Reentry.Spent q.1 ∧
    (q.2 = .delivered ↔ Sigil.route SigilGoal.edges (SigilGoal.signal t.goal k) = some .turn) ∧
    (q.2 = .delivered ↔ t.goal.status = .active ∧ 0 < p.tickets.left ∧
      r.signals = [] ∧ inboxLines r = [] ∧ Spending.policy c.cap k.spent = .allow) := by
  intro t h q k
  obtain ⟨live,hit,_,a⟩ := align w
  obtain ⟨_,out,_,bill,_,iffGo⟩ := after_reply c live hit r.signals r.receipt r.inbox r.changes i
  let box := r.changes.foldl Sample.apply r.inbox
  obtain ⟨_,_,_,goal,cancel,_⟩ := Sample.settled c (out.settled i) box
  have waiting := (Sample.history r.inbox r.changes).2.2.2
  have queueEq : t.queued = (decide (.enqueue ∈ r.signals) || !(inboxLines r).isEmpty) := by
    simp only [t,observe,sampled,waiting,inboxLines]
    split <;> simp_all only [out.queued,Bool.or_true,Bool.or_false,Bool.not_eq_true]
  have eq : k = gate c t := by
    have owner : t.view = some c.owner := by
      have view := ((Session.safe c).reachable a.settled.1).2.2.2.2.1
      have idle : t.pending = false := a.settled.2.1
      have calls : t.bill.calls = i+1 := a.calls
      change t.view = (if t.pending || t.bill.calls == 0 then none else some c.owner) at view
      simpa [idle,calls] using view
    have cost : spent t = k.spent := by unfold spent; rw [show t.bill = _ from bill]; rfl
    have stopped : t.cancelled = decide (.cancel ∈ r.signals) := cancel.trans out.cancelled
    unfold gate
    rw [owner,show t.bill.calls = i+1 from a.calls,queueEq,stopped,cost]
    unfold k h; rw [a.frame]; rfl
  obtain ⟨finishHit,_,_,signal,grant,_,_,go,_⟩ := Handles.decision a
  have used : Reentry.Spent q.1 := (slot a []).2.1
  have yes : q.2 = .delivered ↔ SigilGoal.signal t.goal k = true := by
    rw [eq]; exact go.trans signal
  have active : t.goal = Goal.settle p.goal r.receipt.amount r.receipt.update := goal
  refine ⟨by rw [a.frame]; rfl,finishHit,eq,active,?_,used,?_,?_⟩
  · intro n
    have own : k.finalized = some c.owner := by unfold k h; rw [a.frame]; rfl
    simp [SigilQueue.delivery,own,token,used.2.2]
  · rw [yes]; cases SigilGoal.signal t.goal k <;> decide
  · rw [active]
    exact (go.trans grant).trans ((Sample.callback c (out.settled i) box).1.symm.trans iffGo)

end Coder.System.Route
