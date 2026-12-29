import Coder.System.Exchanges
import Coder.System.UnknownWindow

/-! Serialized owner cuts. The caller supplies proposed, nonempty logical
windows, not an authenticated physical log. A refusal discards a proposal,
never an already-incurred debt. No external raw Lifecycle reply constructor. -/
namespace Coder.System.MultiWindow
open Lifecycle Exchanges UnknownWindow
open AccountedGoal (Joint Proposal)

@[coder_level 1] inductive Control where
  | command (cmd : Command) (checks : Checks)
  | stop (limited : Bool)
  | reopen

@[coder_level 0] def localEvent : Control → Event Session.Receipt
  | .command cmd x => .command cmd x
  | .stop b => .stop b
  | .reopen => .reopen

@[coder_level 1] structure Job where
  token : Key
  prior : List Packet
  last : Packet
  cap : Option Nat := none
  permit : Bool := true

@[coder_level 0] def Job.packets (j : Job) := j.prior ++ [j.last]
@[coder_level 0] def Job.ask (j : Job) : Proposal := ⟨j.cap,.dispatch j.permit⟩

@[coder_level 1] inductive Action where
  | boundary (ctl : Control) (cap : Option Nat)
  | turn (job : Job)
  | ordinary (cap : Option Nat) (receipt : Session.Receipt)

-- Executable check equivalent to Exchanges.Legal, not to complete.
@[coder_level 3] def fits (cap : Option Nat) (w : Window) : List Packet → Bool
  | [] => true
  | p :: ps => decide (w.goal.status = .active) && AccountedGoal.allowed w.meter cap &&
      (ps.isEmpty || !p.tools.isEmpty) && fits cap (pay w p) ps

@[coder_level 3] theorem fits_iff (cap : Option Nat) (w : Window) (ps : List Packet) :
    fits cap w ps ↔ Legal cap w ps := by
  induction ps generalizing w with
  | nil => simp [fits,Legal]
  | cons p ps ih =>
    simp only [fits,Legal,Open,Bool.and_eq_true,decide_eq_true_eq,ih]
    cases ps <;> simp [and_assoc]

@[coder_level 3] def hold (s : Joint) (j : Job) := AccountedGoal.advance s j.ask

@[coder_level 3] def admit (s : Joint) (j : Job) : Option Goal.State :=
  let h := hold s j
  if AccountedGoal.result s j.ask = .sent ∧ j.token = key h.localState then
    h.localState.goal.filter fun g => fits j.cap ⟨g,h.meter⟩ j.packets
  else none

@[coder_level 3] theorem admitted (s : Joint) (j : Job) (g : Goal.State) :
    admit s j = some g ↔ AccountedGoal.result s j.ask = .sent ∧
      j.token = key (hold s j).localState ∧ (hold s j).localState.goal = some g ∧
      Legal j.cap ⟨g,(hold s j).meter⟩ j.packets := by
  simp [admit,Option.filter_eq_some_iff,fits_iff,and_assoc]

@[coder_level 3] def close (h : Joint) (g : Goal.State) (j : Job) : Joint :=
  let u := j.prior.foldl pay ⟨g,h.meter⟩
  let r := terminal h.localState u j.last
  AccountedGoal.advance (stage h.localState u) ⟨j.cap,.reply r⟩

@[coder_level 3] def outside (s : Joint) (cap : Option Nat) :=
  !active s.localState && !s.localState.pending && AccountedGoal.allowed s.meter cap

@[coder_level 3] def step (s : Joint) : Action → Joint
  | .boundary ctl cap => AccountedGoal.advance s ⟨cap,localEvent ctl⟩
  | .turn j => match admit s j with
    | none => s
    | some g => close (hold s j) g j
  | .ordinary cap r => if outside s cap then
      {s with meter := Lifetime.step s.meter (used s.localState) (.other r)} else s

-- Independent ordered projection from the submitted packets. In particular
-- the terminal receipt here is the original, not a synthetic aggregate.
@[coder_level 3] def receipts (s : Joint) : Action → List Session.Receipt
  | .boundary .. => []
  | .turn j => if (admit s j).isSome then j.packets.map Packet.receipt else []
  | .ordinary cap r => if outside s cap then [r] else []

@[coder_level 3] def keys (s : Joint) : Action → List Key
  | .turn j => if (admit s j).isSome then [j.token] else []
  | _ => []

@[coder_level 3] def otherUnits (s : Joint) : Action → Nat
  | .ordinary cap r => if outside s cap then r.amount.getD 0 else 0
  | _ => 0

@[coder_invariant, coder_level 3] def Ready (i : Nat) (s : Joint) :=
  AccountedGoal.Valid i s ∧ s.localState.pending = false

variable {i : Nat} {s : Joint} {j : Job} {g : Goal.State}

@[coder_level 3] theorem dispatch (hit : admit s j = some g) :
    AccountedGoal.allowed s.meter j.cap ∧ j.permit ∧ active s.localState ∧
    (hold s j).localState.pending ∧
    j.token = ⟨s.localState.owner,s.localState.revision,s.localState.run,s.localState.issued + 1⟩ ∧
    ¬ Retired s.localState j.token := by
  obtain ⟨sent,k,_,_⟩ := (admitted s j g).mp hit
  have auth := AccountedGoal.admission s j.ask (.inr sent)
  have h := issued_key s.localState (j.permit && AccountedGoal.allowed s.meter j.cap) sent
  have eq : j.token = ⟨s.localState.owner,s.localState.revision,s.localState.run,s.localState.issued + 1⟩ :=
    k.trans h.2.2.2.2
  exact ⟨auth,((Bool.and_eq_true _ _).mp h.1).1,h.2.2.1,h.2.2.2.1,eq,by simp [Retired,eq]⟩

@[coder_level 1] theorem ignored (h : admit s j = none) :
    step s (.turn j) = s ∧ receipts s (.turn j) = [] ∧ keys s (.turn j) = [] := by
  simp [step,receipts,keys,h]

@[coder_level 3] theorem stopped (off : active s.localState = false) (j : Job) :
    AccountedGoal.result s j.ask ≠ .sent ∧ admit s j = none := by
  have deny : AccountedGoal.result s j.ask ≠ .sent := by
    intro sent
    have live := (issued_key s.localState (j.permit && AccountedGoal.allowed s.meter j.cap) sent).2.2.1
    rw [off] at live; cases live
  exact ⟨deny,by simp [admit,deny]⟩

@[coder_level 3] theorem stale (dead : Retired s.localState j.token) : admit s j = none := by
  cases h : admit s j with
  | none => rfl
  | some g => exact False.elim ((dispatch h).2.2.2.2.2 dead)

@[coder_level 2] theorem partitions (w : Window) (ps : List Packet) :
    (ps.foldl pay w).meter.retired = w.meter.retired ∧
    (ps.foldl pay w).meter.ordinary = w.meter.ordinary := by
  induction ps generalizing w with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps ih => exact ih (pay w p)

-- All physical packets, with no assumption that any amount is measured.
@[coder_level 3] theorem paid (ok : Ready i s) (hit : admit s j = some g) :
    let h := hold s j
    let final := j.packets.foldl pay ⟨g,h.meter⟩
    let t := step s (.turn j)
    Ready i t ∧ Advances s.localState t.localState ∧ Retired t.localState j.token ∧
    t.localState.goal = some final.goal ∧ t.meter = final.meter ∧
    t.meter.bill = (j.packets.map charge).foldl Accounting.record s.meter.bill ∧
    t.meter.retired = s.meter.retired ∧ t.meter.ordinary = s.meter.ordinary := by
  intro h final t
  obtain ⟨_,k,goal,legal⟩ := (admitted s j g).mp hit
  have held : AccountedGoal.Valid i h := AccountedGoal.preserve ok.1 j.ask
  have pending : h.localState.pending := (dispatch hit).2.2.2.1
  have law : Legal j.cap ⟨g,h.meter⟩ (j.prior ++ [j.last]) := legal
  obtain ⟨valid,_,_,_,_,_,localEq,meterEq,good,dead,_⟩ := commit held goal pending law
  let u := j.prior.foldl pay ⟨g,h.meter⟩
  let mid := stage h.localState u
  let r := terminal h.localState u j.last
  have eq : t = close h g j := by simp [t,step,hit,h]
  have up : Advances s.localState h.localState := (AccountedGoal.history ok.1 [j.ask]).2.1
  have same : Advances h.localState mid.localState := by simp [Advances,mid,stage]
  have lastUp : Advances mid.localState (close h g j).localState :=
    (AccountedGoal.history valid [⟨j.cap,.reply r⟩]).2.1
  have free : (close h g j).localState.pending = false := by
    change (receive AccountedGoal.decode mid.localState r).2.pending = false
    have keyEq : r.key = key mid.localState := rfl
    have owed : mid.localState.pending = true := pending
    simp [receive,keyEq,owed]
  have book := (Exchanges.history j.cap _ _ (opening held goal law).1 law).2.2.2.2.2.1
  have parts := partitions (⟨g,h.meter⟩ : Window) j.packets
  rw [eq]
  refine ⟨⟨good,free⟩,up.trans (same.trans lastUp),by rw [k]; exact dead,localEq,meterEq,?_⟩
  have meter : (close h g j).meter = final.meter := meterEq
  rw [meter]
  exact ⟨book,parts⟩

@[coder_level 3] theorem boundary (ok : Ready i s) (ctl : Control) (cap : Option Nat) :
    let t := step s (.boundary ctl cap)
    Ready i t ∧ Advances s.localState t.localState ∧ t.meter.bill = s.meter.bill ∧
    s.meter.retired ≤ t.meter.retired ∧ t.meter.ordinary = s.meter.ordinary := by
  intro t
  let prop : Proposal := ⟨cap,localEvent ctl⟩
  obtain ⟨valid,up,_,_,_,ret,_⟩ := AccountedGoal.history ok.1 [prop]
  have free := ok.2
  have idle : t.localState.pending = false := by
    cases ctl with
    | command cmd x =>
      cases cmd <;> simp only [t,step,localEvent,AccountedGoal.advance,AccountedGoal.authorize,
        next,Lifecycle.apply,command,free,Bool.false_eq_true,↓reduceIte,store,launch] <;> grind
    | _ => simp [t,step,localEvent,AccountedGoal.advance,AccountedGoal.authorize,
        next,Lifecycle.apply,park,free]
  have keep (c : Prop) [Decidable c] :
      let m := Lifetime.step s.meter (used s.localState) (if c then .retire else .keep)
      m.bill = s.meter.bill ∧ m.ordinary = s.meter.ordinary := by
    by_cases h : c <;> simp [h,Lifetime.step]
  refine ⟨⟨valid,idle⟩,up,?_,ret,?_⟩ <;>
    cases ctl with
    | command cmd x =>
      cases cmd <;> simp only [t,step,localEvent,AccountedGoal.advance,AccountedGoal.authorize,
        AccountedGoal.impact] <;> first | rfl | exact (keep _).1 | exact (keep _).2
    | _ => rfl

@[coder_invariant, coder_level 3] def Effect (i : Nat) (s t : Joint) (rs : List Session.Receipt)
    (ks : List Key) (n : Nat) : Prop :=
  Ready i t ∧ Advances s.localState t.localState ∧
  t.meter.bill = (rs.map Session.Receipt.call).foldl Accounting.record s.meter.bill ∧
  s.meter.retired ≤ t.meter.retired ∧ t.meter.ordinary = s.meter.ordinary + n ∧
  ks.Nodup ∧ ∀ k ∈ ks, k.owner = i ∧ ¬ Retired s.localState k ∧ Retired t.localState k

@[coder_level 3] theorem idle_effect (ok : Ready i s) : Effect i s s [] [] 0 := by
  exact ⟨ok,by simp [Advances],rfl,Nat.le_refl _,rfl,by simp,by simp⟩

@[coder_level 3] theorem single (ok : Ready i s) (a : Action) :
    Effect i s (step s a) (receipts s a) (keys s a) (otherUnits s a) := by
  cases a with
  | boundary ctl cap =>
    obtain ⟨good,up,book,ret,num⟩ := boundary ok ctl cap
    exact ⟨good,up,book,ret,num,by simp [keys],by simp [keys]⟩
  | ordinary cap r =>
    cases h : outside s cap with
    | false => simpa [step,receipts,keys,otherUnits,h] using idle_effect ok
    | true =>
      simp only [step,receipts,keys,otherUnits,h,↓reduceIte]
      have bal := Lifetime.preserve _ _ (.other r) ok.1.2
      exact ⟨⟨⟨ok.1.1,bal⟩,ok.2⟩,by simp [Advances],rfl,Nat.le_refl _,rfl,by simp,by simp⟩
  | turn j =>
    cases h : admit s j with
    | none => simpa [step,receipts,keys,otherUnits,h] using idle_effect ok
    | some g =>
      obtain ⟨good,up,dead,_,_,book,ret,ordinary⟩ := paid ok h
      obtain ⟨_,_,_,_,bound,fresh⟩ := dispatch h
      simp only [receipts,keys,otherUnits,h,Option.isSome_some,↓reduceIte]
      refine ⟨good,up,?_,Nat.le_of_eq ret.symm,ordinary,by simp,?_⟩
      · rw [List.map_map]; exact book
      · intro k mem
        obtain rfl := List.mem_singleton.mp mem
        exact ⟨by rw [bound]; exact ok.1.1.1,fresh,dead⟩

@[coder_level 3] theorem join {t u : Joint} {rs rt : List Session.Receipt}
    {ks kt : List Key} {m n : Nat} (left : Effect i s t rs ks m) (right : Effect i t u rt kt n) :
    Effect i s u (rs ++ rt) (ks ++ kt) (m + n) := by
  obtain ⟨_,up,book,ret,num,nd,all⟩ := left
  obtain ⟨valid,more,book',ret',num',nd',later⟩ := right
  refine ⟨valid,up.trans more,?_,Nat.le_trans ret ret',?_,?_,?_⟩
  · rw [List.map_append,List.foldl_append,← book,book']
  · rw [num',num,Nat.add_assoc]
  · apply List.nodup_append.mpr
    exact ⟨nd,nd',fun k a l b eq => (later l b).2.1 (eq ▸ (all k a).2.2)⟩
  · intro k mem
    rcases List.mem_append.mp mem with a | b
    · obtain ⟨owner,fresh,dead⟩ := all k a
      exact ⟨owner,fresh,dead.later more⟩
    · obtain ⟨owner,fresh,dead⟩ := later k b
      exact ⟨owner,fun old => fresh (old.later up),dead⟩

@[coder_level 2] def execute (s : Joint) (xs : List Action) := xs.foldl step s

@[coder_level 2] def project {α : Type} (f : Joint → Action → List α) (s : Joint) : List Action → List α
  | [] => []
  | a :: xs => f s a ++ project f (step s a) xs

@[coder_level 3] def ordinary (s : Joint) : List Action → Nat
  | [] => 0
  | a :: xs => otherUnits s a + ordinary (step s a) xs

@[coder_level 3] theorem history (ok : Ready i s) (xs : List Action) :
    Effect i s (execute s xs) (project receipts s xs) (project keys s xs) (ordinary s xs) := by
  induction xs generalizing s with
  | nil => exact idle_effect ok
  | cons a xs ih =>
    have first := single ok a
    exact join first (ih first.1)

@[coder_level 3] theorem initial (i : Nat) : Ready i (AccountedGoal.start i) :=
  ⟨AccountedGoal.initial i,rfl⟩

@[coder_level 3] theorem replay (ok : Ready i s) (xs ys : List Action)
    (j : Job) (old : j.token ∈ project keys s xs) :
    let t := execute s (xs ++ ys)
    admit t j = none ∧ step t (.turn j) = t ∧ receipts t (.turn j) = [] ∧ keys t (.turn j) = [] := by
  intro t
  have h := history ok xs
  have dead := (h.2.2.2.2.2.2 j.token old).2.2
  have up := (history h.1 ys).2.1
  have no : admit t j = none := by
    unfold t execute; rw [List.foldl_append]; exact stale (dead.later up)
  exact ⟨no,ignored no⟩

-- The only source of new activity at a cut where the goal is stopped.
@[coder_level 3] def launches (s : Joint) : Action → Prop
  | .boundary ctl cap => AccountedGoal.result s ⟨cap,localEvent ctl⟩ = .started
  | _ => False

@[coder_level 3] theorem stays_off (ok : Ready i s) (off : active s.localState = false)
    (a : Action) (no : ¬ launches s a) : active (step s a).localState = false := by
  cases a with
  | ordinary cap r => simp [step]; split <;> exact off
  | turn j => rw [(ignored (stopped off j).2).1]; exact off
  | boundary ctl cap =>
    let p : Proposal := ⟨cap,localEvent ctl⟩
    have h := Lifecycle.preserve AccountedGoal.decode ok.1.1 (AccountedGoal.authorize s.meter p)
    apply Bool.eq_false_iff.mpr
    intro live
    rcases h.2.2.2 live with prior | bump
    · rw [off] at prior; cases prior
    · exact no (h.2.2.1 (by omega)).2

@[coder_level 3] theorem until_start (ok : Ready i s) (off : active s.localState = false)
    (xs : List Action) (quiet : ∀ pre a post, xs = pre ++ a :: post → ¬ launches (execute s pre) a) :
    active (execute s xs).localState = false ∧ project keys s xs = [] ∧
    ∀ j, AccountedGoal.result (execute s xs) j.ask ≠ .sent ∧ admit (execute s xs) j = none := by
  induction xs generalizing s with
  | nil => exact ⟨off,rfl,stopped off⟩
  | cons a xs ih =>
    have nextOff := stays_off ok off a (quiet [] a xs rfl)
    have noKey : keys s a = [] := by
      cases a with
      | turn j => exact (ignored (stopped off j).2).2.2
      | _ => rfl
    obtain ⟨halt,empty,refuse⟩ := ih (single ok a).1 nextOff
      (fun pre b post eq => quiet (a :: pre) b post (by rw [eq]; rfl))
    exact ⟨halt,by rw [project,noKey,empty]; rfl,refuse⟩

@[coder_level 2] theorem split_project {α : Type} (f : Joint → Action → List α)
    (s : Joint) (xs ys : List Action) :
    project f s (xs ++ ys) = project f s xs ++ project f (execute s xs) ys := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => simp only [List.cons_append,project,ih,List.append_assoc]; rfl

@[coder_level 2] theorem position (s : Joint) (pre post : List Action) (j : Job)
    (hit : admit (execute s pre) j = some g) :
    let tail := step (execute s pre) (.turn j)
    project receipts s (pre ++ .turn j :: post) = project receipts s pre ++
      (j.packets.map Packet.receipt ++ project receipts tail post) ∧
    project keys s (pre ++ .turn j :: post) = project keys s pre ++ j.token :: project keys tail post := by
  intro tail
  rw [split_project,split_project keys]
  simp [project,receipts,keys,hit,tail]

-- This is also the introduction rule for an arbitrary legal stream of
-- packets: no extra requirement on terminal tools, unknowns, or prices.
@[coder_level 3] theorem accept_iff (s : Joint) (j : Job) :
    keys s (.turn j) = [j.token] ↔
    AccountedGoal.result s j.ask = .sent ∧ j.token = key (hold s j).localState ∧
    ∃ g, (hold s j).localState.goal = some g ∧ Legal j.cap ⟨g,(hold s j).meter⟩ j.packets := by
  constructor
  · intro picked
    cases h : admit s j with
    | none => simp [keys,h] at picked
    | some g =>
      obtain ⟨sent,k,goal,legal⟩ := (admitted s j g).mp h
      exact ⟨sent,k,g,goal,legal⟩
  · rintro ⟨sent,k,g,goal,legal⟩
    simp [keys,(admitted s j g).mpr ⟨sent,k,goal,legal⟩]

@[coder_level 2] theorem count_calls (bill : Accounting.Ledger) (rs : List Session.Receipt) :
    ((rs.map Session.Receipt.call).foldl Accounting.record bill).calls = bill.calls + rs.length := by
  induction rs generalizing bill with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.map_cons,List.foldl_cons,ih,List.length_cons,Accounting.record]; omega

@[coder_level 3] theorem ledger (ok : Ready i s) (xs : List Action) :
    let t := execute s xs
    let rs := project receipts s xs
    AccountedGoal.Valid i t ∧ t.localState.pending = false ∧
    t.meter.bill = (rs.map Session.Receipt.call).foldl Accounting.record s.meter.bill ∧
    t.meter.bill.calls = s.meter.bill.calls + rs.length ∧
    (t.meter.bill.complete = true ↔ s.meter.bill.complete = true ∧
      ∀ r ∈ rs, r.amount.isSome = true) ∧
    (t.meter.bill.priced = true ↔ s.meter.bill.priced = true ∧
      ∀ r ∈ rs, r.charge.isSome = true) ∧
    t.meter.ordinary = s.meter.ordinary + ordinary s xs ∧ s.meter.retired ≤ t.meter.retired ∧
    (project keys s xs).Nodup := by
  intro t rs
  obtain ⟨ready,_,book,ret,num,nd,_⟩ := history ok xs
  have eq : t.meter.bill = (rs.map Session.Receipt.call).foldl Accounting.record s.meter.bill := book
  refine ⟨ready.1,ready.2,eq,by rw [eq,count_calls],?_,?_,num,ret,nd⟩
  · rw [eq,Accounting.complete_iff]
    refine and_congr_right fun _ => ⟨fun h r mem => h r.call (List.mem_map_of_mem mem),?_⟩
    intro h c mem; obtain ⟨r,member,rfl⟩ := List.mem_map.mp mem; exact h r member
  · rw [eq,Accounting.priced_iff]
    refine and_congr_right fun _ => ⟨fun h r mem => h r.call (List.mem_map_of_mem mem),?_⟩
    intro h c mem; obtain ⟨r,member,rfl⟩ := List.mem_map.mp mem; exact h r member

@[coder_level 3] theorem missing_sticks (ok : Ready i s) (pre post : List Action) (j : Job)
    (hit : admit (execute s pre) j = some g) {p : Packet} (mem : p ∈ j.packets)
    (missing : p.receipt.amount = none) :
    let bill := (execute s (pre ++ .turn j :: post)).meter.bill
    bill.complete = false ∧ Accounting.publish bill.complete bill.input = none := by
  intro bill
  have gap : bill.complete = false := by
    apply Bool.eq_false_iff.mpr; intro yes
    have all := ((ledger ok (pre ++ .turn j :: post)).2.2.2.2.1.mp yes).2
    rw [(position s pre post j hit).1] at all
    have measured := all p.receipt (List.mem_append_right _
      (List.mem_append_left _ (List.mem_map_of_mem mem)))
    simp [missing] at measured
  exact ⟨gap,by simp [Accounting.publish,gap]⟩

@[coder_level 3] theorem missing_stops (ok : Ready i s) (hit : admit s j = some g)
    {limit : Nat} (budget : g.budget = some limit) (missing : j.last.receipt.amount = none) :
    let t := step s (.turn j)
    t.localState.goal.map Goal.State.status = some .usageLimited ∧
    used t.localState = g.used + (j.prior.map units).sum ∧
    ∀ nextJob, admit t nextJob = none := by
  intro t
  obtain ⟨_,_,goal,legal⟩ := (admitted s j g).mp hit
  have held : AccountedGoal.Valid i (hold s j) := AccountedGoal.preserve ok.1 j.ask
  have law : Legal j.cap ⟨g,(hold s j).meter⟩ (j.prior ++ [j.last]) := legal
  have eq := (missing_turn held goal (dispatch hit).2.2.2.1 law budget missing).2.2.1
  have saved : t.localState.goal = some {g with used := g.used + (j.prior.map units).sum,status := .usageLimited} := by simp only [t,step,hit]; exact eq
  exact ⟨by simp [saved],by simp [used,saved],fun a => (stopped (by simp [active,saved]) a).2⟩

-- The only admitted path consumes exactly one dispatched key and retains
-- the final *batch* decision. The packet's raw suggested update is not a
-- second authority. No arbitrary input receipt becomes a Lifecycle reply.
@[coder_level 3] theorem last_only (ok : Ready i s) (hit : admit s j = some g) :
    let h := hold s j
    let u := j.prior.foldl pay ⟨g,h.meter⟩
    let before := stage h.localState u
    let r := terminal h.localState u j.last
    let t := step s (.turn j)
    AccountedGoal.Valid i before ∧ before.localState.pending ∧
    key before.localState = j.token ∧ r.key = j.token ∧
    r.payload.update = Exchanges.update u.goal j.last ∧ r.payload.amount = j.last.receipt.amount ∧
    r.payload.call = j.last.receipt.call ∧ accepted before.localState (.reply r) = [r] ∧
    t = AccountedGoal.advance before ⟨j.cap,.reply r⟩ ∧ key t.localState = j.token ∧
    t.localState.issued = s.localState.issued + 1 := by
  intro h u before r t
  obtain ⟨_,bound,goal,legal⟩ := (admitted s j g).mp hit
  have valid : AccountedGoal.Valid i h := AccountedGoal.preserve ok.1 j.ask
  obtain ⟨_,_,_,pending,issued,_⟩ := dispatch hit
  have law : Legal j.cap ⟨g,h.meter⟩ (j.prior ++ [j.last]) := legal
  obtain ⟨good,_,amount,call,_,yes,_⟩ := commit valid goal pending law
  have eq : t = AccountedGoal.advance before ⟨j.cap,.reply r⟩ := by simp only [t,step,hit]; rfl
  have kept : key t.localState = j.token := by
    rw [eq]
    change key (receive AccountedGoal.decode before.localState r).2 = j.token
    have pos : before.localState.pending = true := pending
    have k : r.key = key before.localState := rfl
    rw [receive,ite_eq_left_iff.mpr (fun no => False.elim (no ⟨pos,k⟩))]
    exact bound.symm
  exact ⟨good,pending,bound.symm,bound.symm,rfl,amount,call,yes,eq,kept,
    congrArg Key.turn (kept.trans issued)⟩

@[coder_level 1] theorem no_ordinary_bypass (on : active s.localState) (cap : Option Nat)
    (r : Session.Receipt) :
    step s (.ordinary cap r) = s ∧ receipts s (.ordinary cap r) = [] := by
  simp [step,receipts,outside,on]

-- Financial admission cannot be reopened under a fixed monetary cap by
-- a local reset, a new objective, or an intervening ordinary receipt.
@[coder_level 2] theorem floor (b : Accounting.Ledger) (cs : List Accounting.Call) :
    let total := cs.foldl Accounting.record b
    b.cost + b.extra ≤ total.cost + total.extra := by
  induction cs generalizing b with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    have bound := Accounting.quote_floor b c
    exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) bound) (ih (Accounting.record b c))

@[coder_level 3] theorem capped (ok : Ready i s) (xs : List Action) (limit : Nat)
    (closed : s.meter.bill.priced = false ∨ limit ≤ s.meter.bill.cost + s.meter.bill.extra) :
    let t := execute s xs
    AccountedGoal.allowed t.meter (some limit) = false ∧
    (∀ j : Job, j.cap = some limit → admit t j = none) ∧
    (∀ ctl, AccountedGoal.result t ⟨some limit,localEvent ctl⟩ ≠ .started) ∧
    outside t (some limit) = false := by
  intro t
  have denied : AccountedGoal.allowed t.meter (some limit) = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    simp only [AccountedGoal.allowed,decide_eq_true_eq,Spending.allowed_iff,Option.mem_def] at yes
    obtain ⟨n,price,lt⟩ := yes limit rfl
    simp [Accounting.publish] at price
    obtain ⟨priced,total⟩ := price
    have book := (history ok xs).2.2.1
    rcases closed with missing | reached
    · have prior := ((ledger ok xs).2.2.2.2.2.1.mp priced).1
      simp [missing] at prior
    · have more : s.meter.bill.cost + s.meter.bill.extra ≤ t.meter.bill.cost + t.meter.bill.extra := by
        unfold t; rw [book]; exact floor _ _
      omega
  refine ⟨denied,?_,?_,by simp [outside,denied]⟩
  · intro j cap
    cases h : admit t j with
    | none => rfl
    | some g => have yes := (dispatch h).1; rw [cap,denied] at yes; cases yes
  · intro ctl yes
    have allow : AccountedGoal.allowed t.meter (some limit) :=
      AccountedGoal.admission t ⟨some limit,localEvent ctl⟩ (.inl yes)
    rw [denied] at allow; cases allow

namespace Demo

@[coder_level 0] def r (n : Option Nat) : Session.Receipt :=
  ⟨some ⟨1,0,0,0⟩,n,some 0,.progress,none,true⟩
@[coder_level 0] def read : Packet := ⟨r (some 1),[.read]⟩
@[coder_level 0] def text : Packet := ⟨r (some 0),[]⟩
@[coder_level 0] def gap : Packet := ⟨r none,[.read]⟩
@[coder_level 0] def finishGap : Packet := ⟨r none,[.update .complete]⟩
@[coder_level 0] def finishKnown : Packet := ⟨r (some 2),[.update .complete]⟩
@[coder_level 1] def one : Job := ⟨⟨17,1,1,1⟩,[read],text,none,true⟩
@[coder_level 1] def two : Job := ⟨⟨17,1,1,2⟩,[read],finishGap,none,true⟩
@[coder_level 1] def three : Job := ⟨⟨17,3,2,1⟩,[gap],finishKnown,none,true⟩
@[coder_level 1] def start : Joint := AccountedGoal.start 17
@[coder_level 1] def beginEvents : List Action := [
  .ordinary none (r (some 3)),.boundary (.command (.replace ⟨1,6⟩ (some 100) .plain) {}) none]
@[coder_level 1] def midEvents : List Action := [
  .turn one,.boundary (.command .inspect {}) none,.turn {one with last := finishKnown},
  .turn {two with prior := [gap]},.ordinary none (r none),.turn two]
@[coder_level 1] def endEvents : List Action := [
  .turn {two with token := ⟨17,1,1,3⟩},.boundary (.command .clear {}) none,
  .ordinary none (r (some 0)),.boundary (.command (.replace ⟨8,4⟩ none .plain) {}) none,
  .turn two,.turn three]
@[coder_level 0] def actions := beginEvents ++ midEvents ++ endEvents
@[coder_level 3] def opened := execute start beginEvents
@[coder_level 3] def afterOne := step opened (.turn one)
@[coder_level 3] def stoppedState := execute opened midEvents
@[coder_level 3] def final := execute stoppedState endEvents

@[coder_level 3] theorem refusals :
    afterOne.localState.goal = some ⟨1,.active,some 100,3,1⟩ ∧
    admit afterOne {one with last := finishKnown} = none ∧
    AccountedGoal.result afterOne two.ask = .sent ∧
    admit afterOne {two with prior := [gap]} = none ∧
    outside afterOne none = false ∧
    stoppedState.localState.goal = some ⟨1,.usageLimited,some 100,5,2⟩ ∧
    AccountedGoal.result stoppedState two.ask = .denied ∧
    stoppedState.meter.bill.calls = 5 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

@[coder_level 3] theorem mixed :
    execute start actions = final ∧ Ready 17 final ∧
    project keys start actions = [one.token,two.token,three.token] ∧
    project receipts start actions = [r (some 3),read.receipt,text.receipt,read.receipt,
      finishGap.receipt,r (some 0),gap.receipt,finishKnown.receipt] ∧
    final.localState.goal = some ⟨8,.complete,none,3,1⟩ ∧
    final.meter.retired = 5 ∧ final.meter.ordinary = 5 ∧
    final.meter.bill.calls = 8 ∧ final.meter.bill.complete = false ∧ final.meter.bill.priced = true := by
  have eq : execute start actions = final := by
    simp only [actions,execute,List.foldl_append]; rfl
  have ok := (history (initial 17) actions).1
  exact ⟨eq,eq ▸ ok,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- Cost admission is distinct from the token cap. The first unpriced
-- receipt was ordinary; even a fresh objective cannot reset the gate.
@[coder_level 3] theorem retained :
    let t := step start (.ordinary none {r (some 3) with charge := none})
    let ctl := Control.command (.replace ⟨9,4⟩ none .plain) {}
    AccountedGoal.result t ⟨some 10,localEvent ctl⟩ = .preflight ∧
    AccountedGoal.result t ⟨none,localEvent ctl⟩ = .started ∧
    (step t (.boundary ctl none)).meter.ordinary = 4 ∧
    admit (step t (.boundary ctl none)) {one with cap := some 10} = none := by
  exact ⟨rfl,rfl,rfl,rfl⟩

-- The same first packet is legal as a singleton terminal or as the first
-- nonterminal in a longer window. Nothing in Legal certifies finality.
@[coder_level 3] theorem segmentation :
    let short := {one with prior := [],last := read}
    keys opened (.turn short) = [one.token] ∧ keys opened (.turn one) = [one.token] ∧
    (step opened (.turn short)).meter.bill.calls = 2 ∧ afterOne.meter.bill.calls = 3 ∧
    (step opened (.turn short)).localState.issued = afterOne.localState.issued ∧
    (step opened (.turn short)).localState.goal ≠ afterOne.localState.goal := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,?_⟩
  change (some ⟨1,.active,some 100,2,1⟩ : Option Goal.State) ≠ some ⟨1,.active,some 100,3,1⟩
  decide

end Demo
end Coder.System.MultiWindow
