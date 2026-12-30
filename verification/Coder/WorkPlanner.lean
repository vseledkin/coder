import Coder.System.Levels
import Coder.ProviderCache

/-! One bounded decision at a time. Plans describe comparable ways to reach
one externally specified checkpoint, never a license to weaken its tests.
Forecasts are inputs, not guarantees about a provider or its outputs. -/
namespace Coder.WorkPlanner
open ProviderCache

@[coder_level 0] structure Call where
  request : Request
  ms : Nat

@[coder_level 1] inductive Work where
  | localCheck
  | solo (a : Call)
  | advised (advisor worker : Call)
  | parallel (workers : List Call) (merge : Option Call)

@[coder_level 0] def Work.requests : Work → List Request
  | .localCheck => []
  | .solo a => [a.request]
  | .advised a b => [a.request,b.request]
  | .parallel workers merge => (workers ++ merge.toList).map Call.request

@[coder_level 0] def Work.time : Work → Nat
  | .localCheck => 0
  | .solo a => a.ms
  | .advised a b => a.ms + b.ms
  | .parallel workers merge => (workers.map Call.ms).foldr max 0 + (merge.map Call.ms).getD 0

-- A single fan-out wave. A paid merge runs only after all workers finish.
@[coder_level 1] def Work.fits (slots : Nat) : Work → Bool
  | .localCheck => true
  | .solo _ | .advised _ _ => decide (0 < slots)
  | .parallel workers _ => decide (2 ≤ workers.length ∧ workers.length ≤ slots)

@[coder_level 1] structure Limits where
  money : Nat
  ms : Nat
  minQuality : Nat -- basis points, not an LLM's self-assessment
  slots : Nat := 2
  costWeight : Nat := 1
  timeWeight : Nat := 1
  riskWeight : Nat := 1

@[coder_level 1] structure Plan where
  work : Work
  authorized : Bool
  -- Elapsed overhead (dispatch, tools, join, verification) and calibrated
  -- success floor. None means either forecast is unavailable.
  forecast : Option (Nat × Nat)

@[coder_level 1] structure Bid where
  work : Work
  cost : Nat
  ms : Nat
  risk : Nat

@[coder_level 3] def quotePlan (l : Limits) (p : Plan) : Option Bid := do
  guard (p.authorized && p.work.fits l.slots)
  let (overhead, quality) ← p.forecast
  let cost ← total p.work.requests
  let ms := overhead + p.work.time
  guard (cost ≤ l.money && ms ≤ l.ms && 0 < quality && l.minQuality ≤ quality && quality ≤ 10000)
  return ⟨p.work, cost, ms, 10000-quality⟩

@[coder_level 3] theorem admitted (l : Limits) (p : Plan) (b : Bid) (h : quotePlan l p = some b) :
    p.authorized ∧ p.work.fits l.slots ∧ total p.work.requests = some b.cost ∧ b.cost ≤ l.money ∧ b.ms ≤ l.ms ∧
    b.risk + l.minQuality ≤ 10000 := by
  cases ha : p.authorized <;> cases hw : p.work.fits l.slots <;> cases hf : p.forecast <;> cases hc : total p.work.requests <;>
    simp [quotePlan, ha, hw, hf, hc, guard, failure] at h
  split at h <;> simp at h
  subst b; simp; omega

@[coder_level 3] theorem parallel_billed (a b : Call) (x y : Nat)
    (ha : charge a.request = some x) (hb : charge b.request = some y) :
    total (Work.parallel [a,b] none).requests = some (x+y) ∧
    (Work.parallel [a,b] none).time ≤ (Work.advised a b).time := by
  simp [Work.requests, Work.time, total, List.mapM_cons, ha, hb]
  omega

-- Positive scaling preserves strict Pareto dominance. Score is preference,
-- not dollars. Components below operate on already quoted ledger values.
@[coder_level 0] def loss (l : Limits) (b : Bid) :=
  (l.costWeight+1)*b.cost + (l.timeWeight+1)*b.ms + (l.riskWeight+1)*b.risk

@[coder_level 1] def winner (l : Limits) : List Bid → Option Bid
  | [] => none
  | a :: rest => match winner l rest with
    | none => some a
    | some b => if loss l a ≤ loss l b then some a else some b

@[coder_level 1] theorem empty (l : Limits) (xs : List Bid) : winner l xs = none ↔ xs = [] := by
  cases xs with
  | nil => simp [winner]
  | cons a xs => simp only [winner]; split <;> simp <;> split <;> simp

@[coder_level 1] theorem minimum (l : Limits) (xs : List Bid) (w : Bid) (h : winner l xs = some w) :
    w ∈ xs ∧ ∀ b ∈ xs, loss l w ≤ loss l b := by
  induction xs generalizing w with
  | nil => simp [winner] at h
  | cons a xs ih =>
    cases hw : winner l xs with
    | none =>
      have := (empty l xs).mp hw
      subst xs; simp [winner] at h; subst w; simp
    | some u =>
      obtain ⟨mem, low⟩ := ih u hw
      by_cases le : loss l a ≤ loss l u
      · simp [winner, hw, le] at h; subst w
        exact ⟨by simp, by simpa using fun b hb => Nat.le_trans le (low b hb)⟩
      · simp [winner, hw, le] at h; subst w
        exact ⟨by simp [mem], by simpa using And.intro (Nat.le_of_not_ge le) low⟩

@[coder_level 3] def choose (l : Limits) (ps : List Plan) := winner l (ps.filterMap (quotePlan l))

theorem optimal (l : Limits) (ps : List Plan) (w : Bid) (h : choose l ps = some w) :
    (∃ p ∈ ps, quotePlan l p = some w) ∧
    ∀ p ∈ ps, ∀ b, quotePlan l p = some b → loss l w ≤ loss l b := by
  obtain ⟨mem, low⟩ := minimum l _ _ h
  exact ⟨List.mem_filterMap.mp mem, fun p hp b hb => low b (List.mem_filterMap.mpr ⟨p,hp,hb⟩)⟩

theorem pareto (l : Limits) (ps : List Plan) (w : Bid) (h : choose l ps = some w)
    (p : Plan) (hp : p ∈ ps) (b : Bid) (hb : quotePlan l p = some b)
    (hc : b.cost ≤ w.cost) (ht : b.ms ≤ w.ms) (hr : b.risk ≤ w.risk) :
    b.cost = w.cost ∧ b.ms = w.ms ∧ b.risk = w.risk := by
  have low := (optimal l ps w h).2 p hp b hb
  have c := Nat.mul_le_mul_left l.costWeight hc
  have t := Nat.mul_le_mul_left l.timeWeight ht
  have r := Nat.mul_le_mul_left l.riskWeight hr
  simp only [loss, Nat.succ_mul] at low
  omega

-- Each round consumes one ticket. Settlement uses actual requests, not bids.
-- An overrun stops further work, but cannot undo an external provider charge.
@[coder_level 1] inductive State where
  | ready (l : Limits) (tickets : Nat)
  | running (l : Limits) (remaining : Nat) (bid : Bid)
  | checking (l : Limits) (remaining : Nat)
  | passed | stopped

@[coder_level 1] inductive Event where
  | propose (plans : List Plan)
  | settle (ticket : Nat) (calls : List Request) (elapsed : Nat)
  | verdict (ticket : Nat) (accepted : Bool)

@[coder_level 3] def step : State → Event → State
  | .passed, _ => .passed
  | .ready l (n+1), .propose ps => match choose l ps with
    | some b => .running l n b
    | none => .stopped
  | .running l n b, .settle ticket calls elapsed =>
    match total calls with
    | none => .stopped
    | some cost =>
      if ticket == n && calls.length == b.work.requests.length && cost ≤ l.money && elapsed ≤ l.ms then
        .checking {l with money := l.money-cost, ms := l.ms-elapsed} n
      else .stopped
  | .checking l n, .verdict ticket ok =>
    if ticket != n then .stopped else if ok then .passed else .ready l n
  | _, _ => .stopped

@[coder_level 1] theorem pass_requires_check (s : State) (e : Event) (h : step s e = .passed) :
    s = .passed ∨ ∃ l n, s = .checking l n ∧ e = .verdict n true := by
  unfold step at h
  split at h <;> simp_all <;> grind

@[coder_level 3] theorem settlement (l next : Limits) (n ticket m : Nat) (b : Bid) (calls : List Request)
    (elapsed : Nat) (h : step (.running l n b) (.settle ticket calls elapsed) = .checking next m) :
    ticket = n ∧ m = n ∧ ∃ cost, total calls = some cost ∧
      next.money + cost = l.money ∧ next.ms + elapsed = l.ms := by
  simp only [step] at h
  split at h <;> simp_all
  split at h <;> simp at h
  obtain ⟨rfl,rfl⟩ := h
  rename_i ok
  exact ⟨ok.1.1.1, rfl, Nat.sub_add_cancel ok.1.2, Nat.sub_add_cancel ok.2⟩

@[coder_level 1] theorem stopped (e : Event) : step .stopped e = .stopped := by cases e <;> rfl
end Coder.WorkPlanner

namespace Coder.WorkPlanner

@[coder_level 0] def rank : State → Nat
  | .ready _ n => 3*n+1
  | .running _ n _ => 3*n+3
  | .checking _ n => 3*n+2
  | _ => 0

@[coder_level 1] theorem progress (s : State) (e : Event) (h : 0 < rank s) : rank (step s e) < rank s := by
  cases s with
  | ready l n =>
    cases n with
    | zero => cases e <;> simp [step,rank]
    | succ n =>
      cases e with
      | propose ps => cases hw : choose l ps <;> simp [step,hw,rank] <;> omega
      | _ => simp [step,rank]
  | running l n b =>
    cases e with
    | settle ticket calls elapsed =>
      cases hc : ProviderCache.total calls <;> simp only [step,hc]
      · simp [rank]
      · split <;> simp [rank]
    | _ => simp [step,rank]
  | checking l n =>
    cases e with
    | verdict ticket ok => by_cases ht : ticket = n <;> cases ok <;> simp [step,rank,ht]
    | _ => simp [step,rank]
  | _ => simp [rank] at h

theorem finite (s : State) (events : List Event) :
    rank (events.foldl step s) ≤ rank s - events.length := by
  induction events generalizing s with
  | nil => simp
  | cons e es ih =>
    simp only [List.foldl_cons, List.length_cons]
    have next := ih (step s e)
    by_cases h : 0 < rank s
    · have := progress s e h; omega
    · cases s <;> simp [rank] at h
      · have same : step .passed e = .passed := rfl
        rw [same] at next; simp [rank] at next ⊢; exact next
      · rw [stopped] at next; simp [rank] at next ⊢; exact next
end Coder.WorkPlanner

namespace Coder.WorkPlanner

@[coder_level 1] theorem unavailable (l : Limits) (ps : List Plan) :
    choose l ps = none ↔ ∀ p ∈ ps, quotePlan l p = none := by
  rw [choose, empty]
  simp [List.filterMap_eq_nil_iff]

-- Synthetic per-request tariff with a strict long-input boundary.
@[coder_level 0] def sample (input : Nat) (reads : Option Nat) (ms : Nat) (writes extended : Nat := 0) : Call :=
  let rates : List Int := if input > 10 then [8,2,12,18,24] else [4,1,6,9,12]
  ⟨⟨input,reads,writes,extended,1,rates⟩,ms⟩

@[coder_level 0] def code : Work → Nat
  | .localCheck => 1
  | .solo _ => 2
  | .advised _ _ => 3
  | .parallel _ _ => 4

@[coder_level 0] def row : State → List Nat
  | .ready l n => [0,n,l.money,l.ms]
  | .running _ n b => [code b.work,n,b.cost,b.ms,b.risk]
  | .checking l n => [5,n,l.money,l.ms]
  | .passed => [6]
  | .stopped => [7]

@[coder_level 3] def observations :=
  let cold := sample 10 (some 0) 8
  let warm := sample 10 (some 8) 6
  let miss := sample 10 none 1
  let limits : Limits := {money := 200, ms := 20, minQuality := 9000}
  let plans : List Plan := [⟨.localCheck,true,some (2,8500)⟩,
    ⟨.solo cold,true,some (2,9200)⟩, ⟨.advised warm cold,true,some (2,9700)⟩,
    ⟨.parallel [warm,cold] none,true,some (3,9600)⟩]
  let decideAt := fun l ps => row (step (.ready l 2) (.propose ps))
  let dispatch := fun c => step (.ready limits 2) (.propose [⟨.solo c,true,some (2,9500)⟩])
  let settled := fun ticket calls ms => step (dispatch warm) (.settle ticket calls ms)
  let checked := settled 1 [cold.request] 12
  let retry := step checked (.verdict 1 false)
  let pass := step checked (.verdict 1 true)
  let selection := [limits, {limits with minQuality := 8000}, {limits with ms := 11},
    {limits with money := 52}, {limits with money := 51}, {limits with ms := 9},
    {limits with timeWeight := 100}, {limits with costWeight := 100},
    {limits with minQuality := 9800}].map fun l => decideAt l plans
  let quotes := [cold,warm,miss,sample 10 (some 11) 1, sample 10 (some 5) 2 4 2,
    sample 10 (some 5) 2 4 5, sample 11 (some 1) 3, sample 10 (some 8) 3 3 0].map (row ∘ dispatch)
  let team := fun workers merge => (⟨.parallel workers merge,true,some (1,9700)⟩ : Plan)
  let many := [warm,cold,warm,cold]
  let scale := {limits with slots := 4}
  let teams := [decideAt limits [team many none], decideAt scale [team many (some warm)],
    decideAt {scale with money := 187} [team many (some warm)],
    decideAt scale [team [warm] none], decideAt scale [team [warm,cold,miss] none],
    decideAt scale [team many (some miss)], decideAt {scale with slots := 0} plans,
    decideAt {scale with slots := 0, minQuality := 8000} plans,
    decideAt {scale with ms := 14} [team many (some warm)],
    decideAt scale [team many none]]
  teams ++ selection ++ quotes ++ [decideAt limits [], decideAt limits [⟨.solo warm,false,some (0,9999)⟩],
    decideAt limits [⟨.solo warm,true,none⟩], decideAt limits [⟨.solo warm,true,some (0,10001)⟩],
    decideAt limits [⟨.solo miss,true,some (0,10000)⟩,⟨.solo warm,true,some (2,9500)⟩],
    decideAt limits [⟨.parallel [warm,cold] none,true,some (3,9600)⟩,⟨.advised warm cold,true,some (0,9600)⟩]] ++
  [checked, pass, retry, step retry (.propose plans), step pass (.verdict 1 false),
   step checked (.verdict 0 true), step (dispatch warm) (.verdict 1 true),
   settled 1 [] 8, settled 0 [warm.request] 8, settled 1 [warm.request] 21,
   settled 1 [miss.request] 8, settled 1 [(sample 40 (some 0) 1).request] 8,
   step (.ready limits 0) (.propose plans), step .stopped (.propose plans),
   step (step (.ready limits 2) (.propose plans)) (.settle 1 [warm.request,cold.request] 16)].map row
end Coder.WorkPlanner

@[coder_level 3] def Coder.workPlanner := Coder.WorkPlanner.observations

namespace Coder.WorkPlanner
open ProviderCache

@[coder_level 1] theorem team_slots (l : Limits) (ws : List Call) (merge : Option Call) (p : Plan) (b : Bid)
    (hw : p.work = .parallel ws merge) (h : quotePlan l p = some b) :
    2 ≤ ws.length ∧ ws.length ≤ l.slots := by
  simpa [hw,Work.fits] using (admitted l p b h).2.1

@[coder_level 3] theorem merge_paid (ws : List Call) (merge : Call) (x y : Nat)
    (hw : total (ws.map Call.request) = some x) (hm : charge merge.request = some y) :
    total (Work.parallel ws (some merge)).requests = some (x+y) := by
  simp only [Work.requests, List.map_append, total_append, hw]
  simp [total, List.mapM_cons, hm]

@[coder_level 3] theorem missing_worker (xs ys : List Call) (w : Call) (merge : Option Call)
    (missing : w.request.reads = none) :
    total (Work.parallel (xs ++ w :: ys) merge).requests = none := by
  simp only [Work.requests, List.append_assoc, List.cons_append, List.map_append, List.map_cons]
  exact missing_reads _ _ _ missing
end Coder.WorkPlanner
