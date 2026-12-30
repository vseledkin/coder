import Coder.System.Exchanges

/-! Unknown final readings in a serialized, nonempty exchange window.
The goal token budget is unrelated to the optional monetary admission cap.
A subtotal is not a measurement. Every packet still supplies its own call. -/
namespace Coder.System.UnknownWindow
open Lifecycle Exchanges

variable {cap : Option Nat} {w : Window} {xs : List Packet} {last : Packet}

-- The last launch is legal only if the preceding goal is still active.
@[coder_level 3] theorem cut (legal : Legal cap w (xs ++ [last])) :
    Legal cap w xs ∧ Open cap (xs.foldl pay w) := by
  induction xs generalizing w with
  | nil => exact ⟨trivial,legal.1⟩
  | cons p xs ih =>
    obtain ⟨live,tools,rest⟩ := legal
    obtain ⟨ok,tail⟩ := ih rest
    exact ⟨⟨live,fun _ => tools (by simp),ok⟩,tail⟩

@[coder_level 3] theorem starts (legal : Legal cap w (xs ++ [last])) : Open cap w := by
  cases xs <;> exact legal.1

-- No global completeness premise. The very next legal exchange excludes
-- an unknown reading on its predecessor, including a rejected tool call.
@[coder_level 2] theorem nonterminal (legal : Legal cap w (xs ++ [last])) {limit : Nat}
    (budget : w.goal.budget = some limit) : complete xs := by
  induction xs generalizing w with
  | nil => simp [complete]
  | cons p xs ih =>
    obtain ⟨⟨live,_⟩,_,rest⟩ := legal
    have again : (finish w.goal p).status = .active := (starts rest).1
    have known : p.receipt.amount.isSome = true := by
      cases h : p.receipt.amount with
      | some => rfl
      | none =>
        rw [finish,h] at again
        exact False.elim (Goal.missing_stops w.goal limit _ live budget again)
    have nextBudget : (pay w p).goal.budget = some limit := (static_fields w.goal p).2.2.trans budget
    exact List.forall_mem_cons.mpr ⟨known,ih rest nextBudget⟩

@[coder_level 2] theorem complete_iff (legal : Legal cap w (xs ++ [last])) {limit : Nat}
    (budget : w.goal.budget = some limit) :
    complete (xs ++ [last]) ↔ last.receipt.amount.isSome = true := by
  constructor
  · exact fun h => h last (by simp)
  · intro yes p mem
    rcases List.mem_append.mp mem with prior | final
    · exact nonterminal legal budget p prior
    · obtain rfl := List.mem_singleton.mp final; exact yes

@[coder_level 2] theorem still_room (legal : Legal cap w (xs ++ [last]))
    (initial : room w.goal) : room (xs.foldl pay w).goal := by
  induction xs generalizing w with
  | nil => exact initial
  | cons p xs ih =>
    obtain ⟨⟨live,_⟩,_,rest⟩ := legal
    exact ih rest (settle_room w.goal p.receipt.amount (update w.goal p) live (starts rest).1)

-- Even without the stronger local-state invariant, a missing budgeted
-- packet can never be followed by another exchange in the same window.
@[coder_level 2] theorem cannot_continue {limit : Nat} (budget : w.goal.budget = some limit)
    (miss : last.receipt.amount = none) (prior : List Packet) (p : Packet) (rest : List Packet) :
    ¬ Legal cap w (prior ++ last :: p :: rest) := by
  induction prior generalizing w with
  | nil =>
    intro h
    have again : (finish w.goal last).status = .active := h.2.2.1.1
    rw [finish,miss] at again
    exact Goal.missing_stops _ _ _ h.1.1 budget again
  | cons q ps ih =>
    intro h
    exact ih ((static_fields w.goal q).2.2.trans budget) h.2.2

-- An explicit partial reading for this window, not the session-wide
-- accumulated total. The subtotal is still available via map units.
@[coder_level 0] def reading (ps : List Packet) : Option Nat :=
  Accounting.publish (ps.all (fun p => p.receipt.amount.isSome)) (ps.map units).sum

@[coder_level 0] theorem measured (ps : List Packet) (n : Nat) :
    reading ps = some n ↔ complete ps ∧ (ps.map units).sum = n := by
  simp [reading,Accounting.publish,List.all_eq_true,complete]

@[coder_level 0] theorem absent (xs : List Packet) (miss : last.receipt.amount = none) :
    reading (xs ++ [last]) = none ∧ reading (xs ++ [last]) ≠ some 0 := by
  simp [reading,Accounting.publish,miss]

@[coder_invariant, coder_level 3] def Posted (s : Window) (ps : List Packet) (t : Window) : Prop :=
  Lifetime.Balanced t.meter t.goal.used ∧ t.goal.turn = s.goal.turn ∧
  t.goal.objective = s.goal.objective ∧ t.goal.budget = s.goal.budget ∧
  t.meter.bill = (ps.map charge).foldl Accounting.record s.meter.bill ∧
  t.meter.bill.calls = s.meter.bill.calls + ps.length ∧
  t.meter.bill.complete = false ∧
  (∀ subtotal, Accounting.publish t.meter.bill.complete subtotal = none) ∧
  (t.meter.bill.priced = true ↔ s.meter.bill.priced = true ∧
    ∀ p ∈ ps, p.receipt.charge.isSome = true) ∧ reading ps = none

@[coder_level 3] theorem posted (ok : Lifetime.Balanced w.meter w.goal.used)
    (legal : Legal cap w (xs ++ [last])) (miss : last.receipt.amount = none) :
    let t := (xs ++ [last]).foldl pay w
    Posted w (xs ++ [last]) t ∧ t.goal.used = w.goal.used + (xs.map units).sum := by
  intro t
  obtain ⟨bal,turn,obj,budget,num,book,calls⟩ := Exchanges.history cap w _ ok legal
  have incomplete : t.meter.bill.complete = false := by
    rw [show t.meter.bill = _ from book,List.map_append,List.foldl_append]
    simp [Accounting.record,charge,Session.Receipt.call,miss]
  refine ⟨⟨bal,turn,obj,budget,book,calls,incomplete,by simp [Accounting.publish,incomplete],?_,
    (absent xs miss).1⟩,?_⟩
  · rw [show t.meter.bill = _ from book,Accounting.priced_iff]
    refine and_congr_right fun _ => ⟨fun priced p mem => priced (charge p) (List.mem_map_of_mem mem),?_⟩
    intro priced c mem
    obtain ⟨p,member,rfl⟩ := List.mem_map.mp mem
    exact priced p member
  · simpa [units,miss,t] using num

@[coder_level 2] theorem finish_missing (g : Goal.State) (live : g.status = .active)
    {limit : Nat} (budget : g.budget = some limit) (space : room g)
    (miss : last.receipt.amount = none) :
    finish g last = {g with status := .usageLimited} ∧
    ∀ grant, (GoalBatch.run g last.receipt.amount grant {} last.tools).launches = [] := by
  have below := space limit (by simp [budget])
  exact ⟨by simp [finish,Goal.settle,live,budget,miss,Nat.not_le_of_lt below],
    fun grant => GoalBatch.limit_cut _ _ grant _ _ live budget (.inl miss)⟩

@[coder_level 3] theorem budgeted (ok : Lifetime.Balanced w.meter w.goal.used)
    (legal : Legal cap w (xs ++ [last])) {limit : Nat} (budget : w.goal.budget = some limit)
    (space : room w.goal) (miss : last.receipt.amount = none) :
    let u := xs.foldl pay w
    let t := (xs ++ [last]).foldl pay w
    complete xs ∧ reading xs = some (xs.map units).sum ∧
    t.goal = {w.goal with used := w.goal.used + (xs.map units).sum,status := .usageLimited} ∧
    t.goal.used < limit ∧ Posted w (xs ++ [last]) t ∧
    (∀ grant, (GoalBatch.run u.goal last.receipt.amount grant {} last.tools).launches = []) ∧
    (∀ other, ¬ Open other t) := by
  intro u t
  obtain ⟨past,live⟩ := cut legal
  obtain ⟨_,turn,obj,b,num,_,_⟩ := Exchanges.history cap w xs ok past
  have reserve := still_room legal space
  have current : u.goal.budget = some limit := b.trans budget
  obtain ⟨ended,shell⟩ := finish_missing u.goal live.1 current reserve miss
  have eq : t.goal = {u.goal with status := .usageLimited} := by
    simp only [t,List.foldl_append,List.foldl_cons,List.foldl_nil,pay]; exact ended
  have known := nonterminal legal budget
  refine ⟨known,(measured _ _).mpr ⟨known,rfl⟩,?_,?_,(posted ok legal miss).1,shell,?_⟩
  · rw [eq]; simp [u,turn,obj,b,num]
  · rw [eq]; exact reserve limit (by simp [b,budget])
  · intro other openNow
    have on := openNow.1; rw [eq] at on; cases on

-- With no goal budget there need be no complete prefix. Missing amounts
-- add no units, but requests are applied and the ledger stays incomplete.
@[coder_level 3] theorem unbudgeted (ok : Lifetime.Balanced w.meter w.goal.used)
    (legal : Legal cap w (xs ++ [last])) (free : w.goal.budget = none)
    (miss : last.receipt.amount = none) :
    let t := (xs ++ [last]).foldl pay w
    t.goal = Goal.settle {w.goal with used := w.goal.used + (xs.map units).sum}
      none (update w.goal last) ∧
    t.goal.used = w.goal.used + (xs.map units).sum ∧
    t.goal.status = (match update w.goal last with
      | .complete => .complete | .pause => .paused
      | .blocked => if 3 ≤ w.goal.turn then .blocked else .active
      | .progress => .active) ∧ Posted w (xs ++ [last]) t := by
  intro t
  obtain ⟨past,live⟩ := cut legal
  obtain ⟨_,turn,obj,b,num,_,_⟩ := Exchanges.history cap w xs ok past
  have start := (starts legal).1
  have prior : (xs.foldl pay w).goal = {w.goal with used := w.goal.used + (xs.map units).sum} := by
    have on := live.1
    rw [← num]
    exact (show ∀ a b : Goal.State, a.objective = b.objective → a.status = b.status →
      a.budget = b.budget → a.turn = b.turn → a = {b with used := a.used} from by
        rintro ⟨_,_,_,_,_⟩ ⟨_,_,_,_,_⟩; simp; grind) _ _ obj (on.trans start.symm) b turn
  have eq : t.goal = Goal.settle {w.goal with used := w.goal.used + (xs.map units).sum}
      none (update w.goal last) := by
    simp only [t,List.foldl_append,List.foldl_cons,List.foldl_nil,pay,finish,prior,miss,same_update]
  exact ⟨eq,(posted ok legal miss).2,by rw [eq]; cases update w.goal last <;> simp [Goal.settle,start,free],(posted ok legal miss).1⟩

-- Exact single-settlement obstruction. No alternate update can repair a
-- positive lost prefix. This quantifies over *all* Option Nat decodings.
@[coder_level 1] theorem single_iff (g : Goal.State) (live : g.status = .active)
    {limit : Nat} (budget : g.budget = some limit) (space : room g)
    (prior : Nat) (amount : Option Nat) (u : Goal.Update) :
    Goal.settle g amount u = {g with used := g.used + prior,status := .usageLimited} ↔
      amount = none ∧ prior = 0 := by
  have below := space limit (by simp [budget])
  cases amount with
  | none => simp [Goal.settle,live,budget,Nat.not_le_of_lt below]
  | some n => cases u <;> simp [Goal.settle,live,budget] <;> grind

@[coder_level 3] theorem impossible (ok : Lifetime.Balanced w.meter w.goal.used)
    (legal : Legal cap w (xs ++ [last])) {limit : Nat} (budget : w.goal.budget = some limit)
    (space : room w.goal) (miss : last.receipt.amount = none)
    (positive : 0 < (xs.map units).sum) {P : Type} (d : Decode P) (s : State)
    (goal : s.goal = some w.goal) (r : Reply P) (hit : (receive d s r).1 = .settled) :
    (receive d s r).2.goal ≠ some ((xs ++ [last]).foldl pay w).goal := by
  have eq := (budgeted ok legal budget space miss).2.2.1
  obtain ⟨pending,keyEq⟩ := (decision d s r).1.mp hit
  rw [eq]
  simp only [receive,pending,keyEq,and_self,↓reduceIte,goal,Option.map_some,ne_eq,Option.some.injEq]
  intro bad
  have zero := ((single_iff _ (starts legal).1 budget space _ _ _).mp bad).2
  omega

-- A numeric aggregate is NOT valid here, even for a zero subtotal.
@[coder_level 3] theorem no_logical (ok : Lifetime.Balanced w.meter w.goal.used)
    (legal : Legal cap w (xs ++ [last])) {limit : Nat} (budget : w.goal.budget = some limit)
    (space : room w.goal) (miss : last.receipt.amount = none)
    (s : State) (goal : s.goal = some w.goal) (pending : s.pending = true) :
    (receive decode s (logical s w.goal xs last)).2.goal ≠ some ((xs ++ [last]).foldl pay w).goal := by
  rw [(budgeted ok legal budget space miss).2.2.1]
  simp only [receive,pending,logical,and_self,↓reduceIte,goal,Option.map_some,ne_eq,Option.some.injEq]
  intro bad
  have absent := ((single_iff _ (starts legal).1 budget space _ _ _).mp bad).1
  cases absent

-- Stage the paid prefix without resolving the logical pending key. This
-- is an explicit extra window cut, not a claim that Lifecycle has a silent
-- transition for it. The final packet is then an ordinary keyed reply.
@[coder_level 1] def stage (s : State) (u : Window) : AccountedGoal.Joint :=
  ⟨{s with goal := some u.goal},u.meter⟩

@[coder_level 2] def terminal (s : State) (u : Window) (p : Packet) : Reply Session.Receipt :=
  ⟨key s,{p.receipt with update := update u.goal p}⟩

variable {i : Nat} {s : AccountedGoal.Joint} {g : Goal.State}

@[coder_level 3] theorem opening (ok : AccountedGoal.Valid i s) (goal : s.localState.goal = some g)
    (legal : Legal cap ⟨g,s.meter⟩ (xs ++ [last])) :
    Lifetime.Balanced s.meter g.used ∧ room g := by
  exact ⟨by simpa [used,goal] using ok.2,((ok.1.2.2 g goal).2 (starts legal).1).2.2⟩

@[coder_level 3] theorem staged (ok : AccountedGoal.Valid i s) (goal : s.localState.goal = some g)
    (legal : Legal cap ⟨g,s.meter⟩ (xs ++ [last])) :
    let u := xs.foldl pay ⟨g,s.meter⟩
    AccountedGoal.Valid i (stage s.localState u) ∧
    key (stage s.localState u).localState = key s.localState ∧
    (stage s.localState u).localState.pending = s.localState.pending := by
  intro u
  obtain ⟨balanced,space⟩ := opening ok goal legal
  obtain ⟨past,live⟩ := cut legal
  obtain ⟨bal,turn,_,_,_,_,_⟩ := Exchanges.history cap _ _ balanced past
  obtain ⟨rev,valid⟩ := ok.1.2.2 g goal
  obtain ⟨run,num,_⟩ := valid (starts legal).1
  have activeNow : u.goal.status = .active := live.1
  refine ⟨⟨⟨ok.1.1,?_,?_⟩,bal⟩,rfl,rfl⟩
  · intro h; exact ⟨by simp [stage,active,activeNow],(ok.1.2.1 h).2⟩
  · intro h eq
    obtain rfl := Option.some.inj (show some u.goal = some h from eq)
    exact ⟨rev,fun _ => ⟨run,turn.trans num,still_room legal space⟩⟩

@[coder_level 3] theorem commit (ok : AccountedGoal.Valid i s) (goal : s.localState.goal = some g)
    (pending : s.localState.pending = true) (legal : Legal cap ⟨g,s.meter⟩ (xs ++ [last])) :
    let u := xs.foldl pay ⟨g,s.meter⟩
    let t := (xs ++ [last]).foldl pay ⟨g,s.meter⟩
    let prior := stage s.localState u
    let r := terminal s.localState u last
    let a : AccountedGoal.Proposal := ⟨cap,.reply r⟩
    let done := AccountedGoal.advance prior a
    AccountedGoal.Valid i prior ∧ r.key = key s.localState ∧
    r.payload.amount = last.receipt.amount ∧ r.payload.call = charge last ∧
    AccountedGoal.result prior a = .settled ∧ accepted prior.localState (.reply r) = [r] ∧
    done.localState.goal = some t.goal ∧ done.meter = t.meter ∧
    AccountedGoal.Valid i done ∧ Retired done.localState r.key ∧
    AccountedGoal.result done a = .stale ∧ AccountedGoal.advance done a = done := by
  intro u t prior r a done
  have valid : AccountedGoal.Valid i prior := (staged ok goal legal).1
  have hit : (receive AccountedGoal.decode prior.localState r).1 = .settled :=
    (decision AccountedGoal.decode _ _).1.mpr ⟨pending,rfl⟩
  have acceptedOne := (decision AccountedGoal.decode _ _).2.mpr hit
  obtain ⟨_,_,_,_,_,_,gone⟩ := match_key AccountedGoal.decode valid.1 r hit
  have dead : Retired done.localState r.key := gone
  have final : AccountedGoal.Valid i done := AccountedGoal.preserve valid a
  refine ⟨valid,rfl,rfl,rfl,hit,acceptedOne,?_,?_,final,dead,AccountedGoal.stale final r dead [] cap⟩
  · change (receive AccountedGoal.decode prior.localState r).2.goal = _
    simp only [receive,prior,stage,pending,r,terminal,key,and_self,↓reduceIte,Option.map_some,
      t,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rfl
  · simp only [done,AccountedGoal.advance,a,AccountedGoal.authorize,AccountedGoal.impact,
      prior,stage,r,terminal,pending,key,and_self,↓reduceIte,t,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rfl

-- Combined budgeted edge. The unknown terminal reading is preserved on
-- the keyed reply and in the window report; an earlier known subtotal
-- is retained even though the complete session measurement is unavailable.
@[coder_level 3] theorem missing_turn (ok : AccountedGoal.Valid i s) (goal : s.localState.goal = some g)
    (pending : s.localState.pending = true) (legal : Legal cap ⟨g,s.meter⟩ (xs ++ [last]))
    {limit : Nat} (budget : g.budget = some limit) (miss : last.receipt.amount = none) :
    let w : Window := ⟨g,s.meter⟩
    let u := xs.foldl pay w
    let t := (xs ++ [last]).foldl pay w
    let r := terminal s.localState u last
    let done := AccountedGoal.advance (stage s.localState u) ⟨cap,.reply r⟩
    complete xs ∧ r.payload.amount = none ∧
    done.localState.goal = some {g with used := g.used + (xs.map units).sum,status := .usageLimited} ∧
    done.meter = t.meter ∧ AccountedGoal.Valid i done ∧ Retired done.localState (key s.localState) ∧
    Posted w (xs ++ [last]) t ∧ (∀ other, ¬ Open other t) ∧
    (∀ grant, (GoalBatch.run u.goal last.receipt.amount grant {} last.tools).launches = []) := by
  intro w u t r done
  obtain ⟨bal,space⟩ := opening ok goal legal
  obtain ⟨known,_,eq,_,paid,noShell,closed⟩ := budgeted bal legal budget space miss
  obtain ⟨_,_,amount,_,_,_,localEq,meterEq,final,gone,_⟩ := commit ok goal pending legal
  exact ⟨known,amount.trans miss,localEq.trans (congrArg some eq),meterEq,final,gone,paid,closed,noShell⟩

-- The original aggregate refinement is valid with only the *last*
-- amount known in the budgeted case, by legality of preceding exchanges.
@[coder_level 3] theorem known_turn (ok : AccountedGoal.Valid i s) (goal : s.localState.goal = some g)
    (pending : s.localState.pending = true) (legal : Legal cap ⟨g,s.meter⟩ (xs ++ [last]))
    {limit : Nat} (budget : g.budget = some limit) (known : last.receipt.amount.isSome = true) :
    let t := (xs ++ [last]).foldl pay ⟨g,s.meter⟩
    let result := receive decode s.localState (logical s.localState g xs last)
    result.2.goal = some t.goal ∧ AccountedGoal.Valid i ⟨result.2,t.meter⟩ ∧
    reading (xs ++ [last]) = some ((xs ++ [last]).map units).sum := by
  have all := (complete_iff legal budget).mpr known
  obtain ⟨_,_,eq,valid,_,_⟩ := refine_turn cap s i ok pending g goal xs last all legal
  exact ⟨eq,valid,(measured _ _).mpr ⟨all,rfl⟩⟩

-- Unbudgeted intermediate omissions and later measured replies: neither
-- a complete later packet nor an arbitrary ledger suffix repairs the gap.
@[coder_level 3] theorem sticky (ok : Lifetime.Balanced w.meter w.goal.used)
    (legal : Legal cap w xs) {p : Packet} (mem : p ∈ xs) (miss : p.receipt.amount = none)
    (later : List Accounting.Call) :
    let bill := later.foldl Accounting.record (xs.foldl pay w).meter.bill
    reading xs = none ∧ bill.complete = false ∧ Accounting.publish bill.complete bill.input = none := by
  intro bill
  have gap : ¬ complete xs := by
    intro all; have known := all p mem; simp [miss] at known
  have lost : bill.complete = false := by
    apply Bool.eq_false_iff.mpr
    intro full
    have first := ((Accounting.complete_iff _ later).mp full).1
    rw [(Exchanges.history cap w xs ok legal).2.2.2.2.2.1,Accounting.complete_iff] at first
    have counted : p.receipt.amount.isSome = true := first.2 (charge p) (List.mem_map_of_mem mem)
    simp [miss] at counted
  refine ⟨?_,lost,by simp [Accounting.publish,lost]⟩
  cases h : reading xs with
  | none => rfl
  | some n => exact False.elim (gap (((measured xs n).mp h).1))

namespace Demo

@[coder_level 0] def first : Packet :=
  ⟨⟨some ⟨25,3,0,0⟩,some 5,some 1000,.progress,none,true⟩,[.read]⟩
@[coder_level 0] def missing : Packet :=
  ⟨⟨some ⟨11,4,0,0⟩,none,some 2000,.progress,some 3000,true⟩,
    [.update .complete,.shell 7,.read]⟩
@[coder_level 0] def zero : Packet :=
  {missing with receipt := {missing.receipt with counts := some ⟨0,0,0,0⟩,output := some 0}}
@[coder_level 0] def again : Packet := {missing with tools := [.read]}
@[coder_level 1] def startGoal (b : Option Nat) : Goal.State := {objective := 9,budget := b}
@[coder_level 1] def seed (b : Option Nat) : Window := ⟨startGoal b,{}⟩
@[coder_level 1] def commands : List AccountedGoal.Proposal :=
  [⟨none,.command (.replace ⟨9,8⟩ (some 100) .plain) {}⟩,⟨none,.dispatch true⟩]
@[coder_level 3] def held := commands.foldl AccountedGoal.advance (AccountedGoal.start 17)
@[coder_level 1] def here := seed (some 100)
@[coder_level 3] def paid := pay here first
@[coder_level 3] def final := pay paid missing
@[coder_level 3] def prior := stage held.localState paid
@[coder_level 3] def keyed := terminal held.localState paid missing
@[coder_level 3] def done := AccountedGoal.advance prior ⟨none,.reply keyed⟩

@[coder_level 3] theorem legal : Legal none here ([first] ++ [missing]) := by
  exact ⟨⟨rfl,rfl⟩,(by intro _ h; cases h),⟨rfl,rfl⟩,(by simp),trivial⟩

@[coder_level 3] theorem witness :
    Reachable (AccountedGoal.system 17) held ∧ AccountedGoal.Valid 17 held ∧
    held.localState.goal = some here.goal ∧ held.localState.pending = true ∧
    AccountedGoal.Valid 17 done ∧ Retired done.localState (key held.localState) ∧
    first.receipt.amount = some 27 ∧ missing.receipt.amount = none ∧
    update paid.goal missing = .complete ∧ keyed.payload.amount = none ∧
    done.localState.goal = some ⟨9,.usageLimited,some 100,27,1⟩ ∧ done.meter = final.meter ∧
    Accounting.row done.meter.bill = [2,36,7,5,3000,1000,0,1] ∧
    reading [first,missing] = none ∧ reading [first,zero] = some 27 ∧
    (pay paid zero).goal.status = .complete ∧ (pay paid zero).meter.bill.complete = true := by
  have valid : AccountedGoal.Valid 17 held := (AccountedGoal.history (AccountedGoal.initial 17) commands).1
  have goal : held.localState.goal = some here.goal := rfl
  have inputs : Legal none ⟨here.goal,held.meter⟩ ([first] ++ [missing]) := legal
  have pend : held.localState.pending = true := rfl
  have budget : here.goal.budget = some 100 := rfl
  have miss : missing.receipt.amount = none := rfl
  obtain ⟨_,_,_,_,ok,gone,_⟩ := missing_turn valid goal pend inputs budget miss
  have ledger : done.meter = final.meter := rfl
  have firstBill : paid.meter.bill = ⟨1,25,3,5,1000,0,true,true⟩ := by
    have c : first.receipt.call = ⟨25,3,5,true,some 1000,0⟩ := rfl
    change Accounting.record {} first.receipt.call = _
    rw [c]; simp [Accounting.record,Accounting.rounded]
  have row : Accounting.row done.meter.bill = [2,36,7,5,3000,1000,0,1] := by
    rw [ledger]
    change Accounting.row (Accounting.record paid.meter.bill missing.receipt.call) = _
    have c : missing.receipt.call = ⟨11,4,0,false,some 2000,3000⟩ := rfl
    rw [firstBill,c]; simp [Accounting.record,Accounting.rounded,Accounting.row]
  exact ⟨AccountedGoal.reachable 17 commands,valid,goal,rfl,ok,gone,rfl,rfl,rfl,rfl,rfl,ledger,row,rfl,rfl,rfl,rfl⟩

-- Both tempting one-shot projections settle, and both are wrong.
@[coder_level 3] theorem counterexample :
    let r := logical held.localState here.goal [first] missing
    let aggregate := receive decode held.localState r
    let finalOnly := receive AccountedGoal.decode held.localState keyed
    aggregate.1 = .settled ∧ aggregate.2.goal = some ⟨9,.complete,some 100,27,1⟩ ∧
    finalOnly.1 = .settled ∧ finalOnly.2.goal = some ⟨9,.usageLimited,some 100,0,1⟩ ∧
    final.goal = ⟨9,.usageLimited,some 100,27,1⟩ ∧
    (∀ (P : Type) (d : Decode P) (p : Reply P), (receive d held.localState p).1 = .settled →
      (receive d held.localState p).2.goal ≠ some final.goal) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
  intro P d p hit
  have space : room here.goal := by simp [room,here,seed,startGoal]
  exact impossible Lifetime.initial legal (limit := 100) rfl space rfl (by decide) d _ rfl p hit

@[coder_level 3] theorem unbounded :
    let s := seed none
    Legal none s [again,first,missing] ∧ again.receipt.amount = none ∧
    (pay s again).goal.status = .active ∧
    ([again,first,missing].foldl pay s).goal = ⟨9,.complete,none,27,1⟩ ∧
    ([again,first,missing].foldl pay s).meter.bill.calls = 3 ∧
    ([again,first].foldl pay s).meter.bill.complete = false ∧ reading [again,first] = none ∧
    ¬ Legal none here [again,first] := by
  intro s
  refine ⟨⟨⟨rfl,rfl⟩,(by intro _ h; cases h),⟨rfl,rfl⟩,(by intro _ h; cases h),
    ⟨rfl,rfl⟩,(by simp),trivial⟩,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro h
  have known := nonterminal (xs := [again]) (last := first) h (limit := 100) rfl again (by simp)
  cases known

-- Legal tests the monetary gate and active status, not token room.
-- This artificial starting state cannot be the active goal of a valid
-- AccountedGoal.Joint. Budget priority precludes unconditional usageLimited.
@[coder_level 3] theorem exhausted :
    let w : Window := ⟨{here.goal with used := 100},{}⟩
    Legal none w [missing] ∧ ¬ room w.goal ∧
    (pay w missing).goal.status = .budgetLimited ∧ (pay w missing).meter.bill.complete = false := by
  intro w
  refine ⟨⟨⟨rfl,rfl⟩,(by simp),trivial⟩,?_,rfl,rfl⟩
  intro space
  exact Nat.lt_irrefl 100 (space 100 rfl)

-- Distinguish conservative input without a read sample, known zero,
-- and missing output with known partial input.
@[coder_level 3] theorem readings :
    let upper := {first.receipt with readsMeasured := false}
    upper.amount = some 30 ∧ upper.cacheMeasured = false ∧
    zero.receipt.amount = some 0 ∧ reading [zero] = some 0 ∧
    missing.receipt.amount = none ∧ reading [missing] = none ∧
    (pay here missing).meter.bill.input = 11 ∧ (pay here missing).meter.bill.complete = false ∧
    (GoalBatch.run paid.goal missing.receipt.amount true {} missing.tools).launches = [] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Demo
end Coder.System.UnknownWindow
