import Coder.System.MixedReplay

/-! Admission and receipt ownership for MixedReplay. The opening state is
reached from initialization by a legal command plus physical dispatch. -/
namespace Coder.System.MixedReplay
open SummaryIntent SummarySignal EstimatedTrail
open ActiveReplay.Witness (launch segment)

@[coder_level 3] def before (n : Nat) : List Input :=
  [.span [launch n,.delivered (segment n)]]

@[coder_level 3] theorem opening {n : Nat} (hn : n = 277 ∨ n = 278) :
    let seed := Witness.seed
    Valid 17 seed ∧ Legal seed (before n) ∧ execute seed (before n) = start n ∧
    select (start n) (.submit intent) = .reserve intent ∧
    scan seed.joint false (trail seed (before n)) = false := by
  intro seed
  have path : SettledTurns.Delivered (ActiveReplay.Witness.start n) (segment n)
      ⟨9,.active,some n,0,1⟩ := by
    refine ⟨?_,?_,⟨false,?_⟩,rfl,rfl⟩
    · rcases hn with rfl|rfl <;> rfl
    · rcases hn with rfl|rfl <;> rfl
    · exact .cons (e := (Physical.Event.ask true,Physical.Effect.send (Physical.stamp (segment n).waiting))) rfl .nil
  refine ⟨SummaryIntent.initial (MultiWindow.initial 17) rfl rfl,
    ⟨fun _ => ⟨trivial,⟨_,path⟩,trivial⟩,trivial⟩,?_,?_,?_⟩ <;>
    rcases hn with rfl|rfl <;> rfl

@[coder_level 3] theorem bound {n : Nat} (hn : n = 277 ∨ n = 278) (mode : Nat) :
    let s := Witness.seed
    let full := before n ++ actions mode n
    let u := settled mode n
    Legal s full ∧ execute s full = u ∧
    (flight intent.stamp 1 (script mode)).visits = [(intent.stamp,0),(intent.stamp,1)] ∧
    Posted 17 (start n) intent (actions mode n) (part mode) true ∧
    charges u.closed = [(2,part mode)] ∧
    Thread s.joint false (trail s full) ∧
    scan s.joint false (trail s full) = gap (part mode) := by
  intro s full u
  obtain ⟨ok,legal,eq,hit,bit⟩ := opening hn
  have pass : ∀ y ∈ [Packet.mk (.bare 429) true], Pass y := by
    intro y mem; obtain rfl := List.mem_singleton.mp mem; exact (bare 429).mpr rfl
  rw [← eq] at hit
  have h := joined ok legal hit pass (fuel := 1) (by decide) 200 (part mode) true false [] false
  dsimp only at h
  rw [eq,bit,Bool.false_or] at h
  obtain ⟨vis,post,run,endEq,path,_,est⟩ := h
  exact ⟨run,endEq,vis,post,post.2.1,path,est⟩

@[coder_level 3] def close (mode n : Nat) : SettledTurns.Segment :=
  let s := (settled mode n).joint
  let h := AccountedGoal.advance s ⟨none,.dispatch true⟩
  let u := Posting.beginTurn h ⟨9,.active,some n,243,2⟩ (gap (part mode))
  ⟨none,true,[(.ask true,.send (Physical.stamp u))],{u with phase := .owed},
    ⟨ActiveReplay.last,[.update .complete]⟩⟩

-- Reduce the concrete pricing and lifecycle projections through three posts.
set_option maxRecDepth 2048 in
@[coder_level 3] theorem delivery {mode n : Nat} (hn : n = 277 ∨ n = 278)
    (hm : mode = 0 ∨ mode = 1) :
    let s := (settled mode n).joint
    let b := close mode n
    let t := MultiWindow.step s (.turn b.job)
    SettledTurns.Delivered s b ⟨9,.active,some n,243,2⟩ ∧
    b.job = ActiveReplay.main s ⟨ActiveReplay.last,[.update .complete]⟩ ∧
    t.localState.goal = some ⟨9,if n = 277 then .budgetLimited else .complete,some n,277,2⟩ ∧
    t.meter.bill.calls = 3 ∧ t.meter.bill.cost + t.meter.bill.extra = 90000000 := by
  intro s b t
  refine ⟨⟨?_,?_,⟨gap (part mode),?_⟩,rfl,?_⟩,?_,?_,?_,?_⟩
  case refine_3 =>
    exact .cons (e := (Physical.Event.ask true,Physical.Effect.send (Physical.stamp b.waiting))) rfl .nil
  case refine_8 => rcases hn with rfl|rfl <;> rcases hm with rfl|rfl <;> decide +kernel
  all_goals rcases hn with rfl|rfl <;> rcases hm with rfl|rfl <;> rfl

@[coder_level 3] theorem completion {mode n : Nat} (hn : n = 277 ∨ n = 278)
    (hm : mode = 0 ∨ mode = 1) :
    let s := Witness.seed
    let b := close mode n
    let full := before n ++ actions mode n ++ [.span [.delivered b]]
    let endState := execute s full
    Legal s full ∧
    Linked (settled mode n).joint b (mode == 1) (mode == 1) ∧
    scan s.joint false (trail s full) = (mode == 1) ∧
    endState.joint = MultiWindow.step (settled mode n).joint (.turn b.job) ∧
    endState.joint.localState.goal = some ⟨9,if n = 277 then .budgetLimited else .complete,some n,277,2⟩ := by
  intro s b full endState
  obtain ⟨legal,eq,_,post,_,_,bit⟩ := bound hn mode
  obtain ⟨path,_,goal,_⟩ := delivery hn hm
  let tail : List Input := [.span [.delivered b]]
  let u := settled mode n
  have free : u.pending = none := post.1.2.2.1
  have hit : select u (.span [.delivered b]) = .span [.delivered b] := by
    simp [SummaryIntent.select,free]
  have run : Legal s full := by
    apply (SummaryIntent.split ..).mpr
    refine ⟨legal,?_⟩
    rw [eq]; exact ⟨fun _ => ⟨⟨_,path⟩,trivial⟩,trivial⟩
  have tr : trail u tail = [.owner (.delivered b)] := by
    unfold trail tail; rw [SummaryIntent.trace,hit]; rfl
  have last : endState.joint = MultiWindow.step u.joint (.turn b.job) := by
    change (execute s ((before n ++ actions mode n) ++ tail)).joint = _
    rw [show execute s ((before n ++ actions mode n) ++ tail) = execute u tail by
      simp only [execute,List.foldl_append]; exact congrArg (fun v => execute v tail) eq]
    change (step u (.span [.delivered b])).joint = _
    rw [step,hit]; rfl
  have read : gap (part mode) = (mode == 1) := by rcases hm with rfl|rfl <;> rfl
  obtain ⟨est,th⟩ := EstimatedTrail.resume (opening hn).1 run false
  rw [eq,bit,read,tr] at est th
  have link := EstimatedTrail.opening (xs := []) (ys := []) (b := b) th
  have known : (SettledTurns.Cut.delivered b).billed.any gap = false := by
    change [ActiveReplay.last].any gap = false
    rfl
  simp only [scan,List.foldl_nil,known,Bool.or_false] at link est
  exact ⟨run,link,est.trans (by simp [carry,known]),last,by rw [last]; exact goal⟩

-- A malformed split can still have a known charge. Unlike an omitted
-- read count, it must not unlock a physical completion attempt.
@[coder_level 3] theorem refusal (j : MultiWindow.Job) :
    let s := Witness.seed
    let full := before 278 ++ actions 2 278
    let t := (execute s full).joint
    Legal s full ∧ scan s.joint false (trail s full) = true ∧
    t.localState.goal = some ⟨9,.usageLimited,some 278,27,1⟩ ∧
    t.meter.bill = Accounting.record (start 278).joint.meter.bill (part 2).call ∧
    (part 2).charge = some 30000000 ∧
    SummaryGuard.check false (start 278).joint t j = ⟨false,false,false⟩ ∧
    SummaryGuard.check true (start 278).joint t j = ⟨true,true,false⟩ ∧
    MultiWindow.step t (.turn j) = t ∧ MultiWindow.receipts t (.turn j) = [] ∧
    MultiWindow.keys t (.turn j) = [] := by
  intro s full t
  obtain ⟨legal,eq,_,post,_,_,bit⟩ := bound (n := 278) (.inr rfl) 2
  have charge : t = SummaryCut.post (start 278).joint (part 2) :=
    (congrArg State.joint eq).trans post.2.2.2.1
  have active : (start 278).joint.localState.goal = some ⟨9,.active,some 278,27,1⟩ := rfl
  obtain ⟨price,_,_,stop,bill,deny⟩ := QuotedPart.invalid (q := sample 2) 30000 rfl active rfl
    (cap := 278) rfl (by decide) j
  rw [charge]; exact ⟨legal,bit,stop,bill,price,deny⟩

end Coder.System.MixedReplay
