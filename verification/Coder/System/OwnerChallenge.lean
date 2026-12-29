import Coder.System.OwnerMachine

/-! Independent controls on the serial Ownership machine. No producer or store assumptions. -/
namespace Coder.System.OwnerChallenge
open Ownership

-- Retain only successful attempts, but thread *every* proposal through the real next.
@[coder_level 3] def taken (s : State) : List Action → List Action
  | [] => []
  | a :: rest => (if (attempt s a).isSome then [a] else []) ++ taken (next s a) rest

@[coder_level 1] def ask : Action → Option Question
  | .reserve _ q => some q
  | _ => none

@[coder_level 1] def payment : Action → Option Answer
  | .response _ (.paid r) => some r
  | _ => none

@[coder_level 1] def question (r : Answer) := r.source.request

@[coder_level 2] def due : Option Open → List Answer
  | some ⟨_,_,.due r⟩ => [r]
  | _ => []

@[coder_level 2] def asks (s : State) := s.journal.map question ++ s.outstanding.toList.map Open.question
@[coder_level 2] def paid (s : State) := s.journal ++ due s.outstanding

variable {s t : State} {a : Action}

@[coder_level 3] theorem books (ok : Coherent s) (h : attempt s a = some t) :
    asks t = asks s ++ (ask a).toList ∧ paid t = paid s ++ (payment a).toList := by
  cases a with
  | edit i =>
    simp only [attempt,Option.some.injEq] at h; subst t
    simp [asks,paid,command,ask,payment]
  | rotate policy =>
    simp only [attempt,Option.some.injEq] at h; subst t
    simp [asks,paid,change,ask,payment]
  | reserve cap q =>
    obtain ⟨_,idle,_,_,slot,j,_⟩ := issued ok h
    simp [asks,paid,j,slot,idle,ask,payment,due]
  | send x =>
    obtain ⟨⟨q,xs,c⟩,e,ready,_,_,rfl⟩ := launched h
    cases ready
    simp [asks,paid,e,ask,payment,due]
  | response x out =>
    obtain ⟨⟨q,xs,c⟩,p,e,w,u,rfl⟩ := observed h
    cases w
    cases out <;> simp [update] at u
    · subst p; simp [asks,paid,e,ask,payment,due]
    · subst p; simp [asks,paid,e,ask,payment,due]
    · obtain ⟨_,rfl⟩ := u; simp [asks,paid,e,ask,payment,due]
  | settle =>
    obtain ⟨_,idle,_,⟨q,xs,c⟩,r,e,w,eq,_,j,_⟩ := posted ok h
    cases w
    simp [asks,paid,j,idle,e,ask,payment,due,question,eq]
  | branch b g =>
    obtain ⟨_,_,idle,empty,_,_,j,_⟩ := child ok h
    simp [asks,paid,j,empty,idle,ask,payment]

@[coder_level 3] theorem suffix (ok : Coherent s) (xs : List Action) :
    let u := xs.foldl next s
    Coherent u ∧ asks u = asks s ++ (taken s xs).filterMap ask ∧
      paid u = paid s ++ (taken s xs).filterMap payment := by
  induction xs generalizing s with
  | nil => simp [taken,ok]
  | cons a xs ih =>
    cases h : attempt s a with
    | none => simpa [taken,next,h] using ih ok
    | some u =>
      obtain ⟨valid,qs,rs⟩ := ih (accepted ok h).2
      obtain ⟨x,y⟩ := books ok h
      rw [x] at qs; rw [y] at rs
      simp only [List.foldl_cons,taken,next,h,Option.getD_some,Option.isSome_some,ite_true]
      refine ⟨valid,?_,?_⟩
      · rw [qs]; cases e : ask a <;> simp [e]
      · rw [rs]; cases e : payment a <;> simp [e]

@[coder_level 3] theorem unique_stamp (ok : Coherent s) :
    ((paid s).map Answer.stamp).Nodup := by
  have nd := ok.2.2.1
  cases e : s.outstanding with
  | none => simpa [paid,e,due]
  | some p =>
    obtain ⟨q,xs,c⟩ := p
    have cur := (linked ok e).2.2.2.2.2
    cases c with
    | due r => simpa [paid,e,due,List.nodup_append,nd] using cur.2
    | _ => simp [paid,e,due,nd]

@[coder_level 3] theorem histories (sel : Selection) (xs : List Action) :
    let events := taken (initial sel) xs
    let u := xs.foldl next (initial sel)
    Reachable (machine sel) u ∧ events.filterMap ask = asks u ∧
      events.filterMap payment = paid u ∧ ((events.filterMap payment).map Answer.stamp).Nodup ∧
      u.goal.meter.bill = bills u.journal := by
  intro events u
  obtain ⟨valid,qs,rs⟩ := suffix (start sel) xs
  have q : events.filterMap ask = asks u := qs.symm
  have r : events.filterMap payment = paid u := rs.symm
  exact ⟨reachable sel xs,q,r,by rw [r]; exact unique_stamp valid,valid.2.1⟩

-- A projected wire address intentionally forgets channel, epoch, grant and turn.
@[coder_level 1] def wire : Action → Option (Nat × Nat)
  | .send x => some (x.request.occurrence,x.ordinal)
  | _ => none

@[coder_level 2] def count : Option Open → Nat
  | none => 0
  | some ⟨_,xs,.ready⟩ => xs.length
  | some ⟨_,xs,_⟩ => xs.length + 1

-- Once crossed, a coordinate stays behind the send frontier through every action.
@[coder_level 2] def past (s : State) (z : Nat × Nat) : Prop :=
  z.1 < s.journal.length ∨ (z.1 = s.journal.length ∧ z.2 < count s.outstanding)

@[coder_level 3] theorem frontier (ok : Coherent s) (h : attempt s a = some t) (z : Nat × Nat) :
    (past s z → past t z) ∧ (wire a = some z → ¬ past s z ∧ past t z) := by
  cases a with
  | edit i =>
    simp only [attempt,Option.some.injEq] at h; subst t
    simp [past,command,wire]
  | rotate policy =>
    simp only [attempt,Option.some.injEq] at h; subst t
    simp [past,change,wire]
  | reserve cap q =>
    obtain ⟨_,idle,_,_,slot,j,_⟩ := issued ok h
    simp [past,j,slot,idle,count,wire]
  | send x =>
    obtain ⟨⟨q,xs,c⟩,e,ready,_,cur,rfl⟩ := launched h
    cases ready
    have occ : q.occurrence = s.journal.length := (linked ok e).2.2.1
    have req : x.request = q := cur.1
    have ord : x.ordinal = xs.length := cur.2
    constructor
    · simp only [past,e,count]; omega
    · simp only [wire,Option.some.injEq]; rintro rfl
      simp [past,e,count,req,ord,occ]
  | response x out =>
    obtain ⟨⟨q,xs,c⟩,p,e,w,u,rfl⟩ := observed h
    cases w
    cases out <;> simp [update] at u
    · subst p; simp [past,e,wire,count]
    · subst p; simp [past,e,wire,count]
    · obtain ⟨_,rfl⟩ := u; simp [past,e,wire,count]
  | settle =>
    obtain ⟨_,idle,_,_,_,_,_,_,_,j,_⟩ := posted ok h
    simp [past,j,idle,wire,count]; omega
  | branch b g =>
    obtain ⟨_,_,idle,empty,_,_,j,_⟩ := child ok h
    simp [past,j,idle,empty,wire]

@[coder_level 3] theorem serial (ok : Coherent s) (xs : List Action) :
    let sends := (taken s xs).filterMap wire
    sends.Nodup ∧ (∀ z ∈ sends, ¬ past s z) := by
  induction xs generalizing s with
  | nil => simp [taken]
  | cons a xs ih =>
    cases h : attempt s a with
    | none => simpa [taken,next,h] using ih ok
    | some u =>
      obtain ⟨nd,before⟩ := ih (accepted ok h).2
      have prior : ∀ z ∈ (taken u xs).filterMap wire, ¬ past s z :=
        fun z hz p => before z hz ((frontier ok h z).1 p)
      cases e : wire a with
      | none => simpa [taken,next,h,e] using And.intro nd prior
      | some z =>
        obtain ⟨early,late⟩ := (frontier ok h z).2 e
        have fresh : z ∉ (taken u xs).filterMap wire := fun hz => before z hz late
        simp [taken,next,h,e,nd,fresh,early]
        simpa using prior

-- Coherent alone does not require a positionally correct *historical* journal.
@[coder_invariant, coder_level 3] def Numbered (s : State) : Prop :=
  (asks s).map Question.occurrence = List.range (asks s).length

@[coder_level 3] theorem numbering (ok : Coherent s) (old : Numbered s)
    (h : attempt s a = some t) : Numbered t := by
  have eq := (books ok h).1
  unfold Numbered at old ⊢
  rw [eq]
  cases a with
  | reserve cap q =>
    obtain ⟨val,idle,_,_,slot,j,_⟩ := issued ok h
    have pos : q.occurrence = (asks s).length := by
      have l := (linked val slot).2.2.1
      simpa [asks,idle,j] using l
    simp [ask,pos,old,List.range_succ]
  | _ => simpa [ask] using old

@[coder_level 3] theorem numbered {sel : Selection} (reach : Reachable (machine sel) s) : Numbered s := by
  induction reach with
  | @start s i => change s = initial sel at i; subst s; rfl
  | @next s e t r step ih =>
    have eq : t = next s e.1 := step.2
    rw [eq]; unfold next
    cases h : attempt s e.1 with
    | none => exact ih
    | some u => exact numbering ((safe sel).reachable r) ih h

@[coder_level 3] theorem no_reissue (sel : Selection) (xs : List Action) :
    let qs := (taken (initial sel) xs).filterMap ask
    qs.map Question.occurrence = List.range qs.length := by
  rw [(histories sel xs).2.1]
  exact numbered (reachable sel xs)

-- A policy change at a refused question can leave a permanently stale ready slot.
@[coder_invariant, coder_level 3] def Stuck (s : State) (p : Open) : Prop :=
  s.outstanding = some p ∧ ((p.channel = .ready ∧ p.question.grant.epoch < s.selection.epoch) ∨
    ∃ x, p.channel = .uncertain x)

@[coder_level 3] theorem blocked {p : Open} (h : Stuck s p) :
    (∀ x, launch s x = none) ∧ (∀ x o, observe s x o = none) ∧ post s = none ∧
    (∀ cap q, issue s cap q = none) ∧ (∀ b g, install s b g = none) := by
  obtain ⟨slot,ready|⟨x,ch⟩⟩ := h
  case inr =>
    refine ⟨fun y => ?_,fun y o => ?_,?_,fun cap q => ?_,fun b g => ?_⟩ <;>
      simp [launch,observe,post,issue,install,slot,ch]
  obtain ⟨ch,lt⟩ := ready
  have stale : authority s.selection ≠ some p.question.grant :=
    fun eq => Nat.ne_of_lt lt (authorized eq).2
  refine ⟨fun x => ?_,fun x o => ?_,?_,fun cap q => ?_,fun b g => ?_⟩ <;>
    simp [launch,observe,post,issue,install,slot,ch,stale]

@[coder_level 3] theorem stuck_suffix {p : Open} (ok : Coherent s) (bad : Stuck s p) (xs : List Action) :
    let u := xs.foldl next s
    Stuck u p ∧ u.journal = s.journal ∧ u.goal.localState = s.goal.localState ∧
      u.goal.meter.bill = s.goal.meter.bill := by
  induction xs generalizing s with
  | nil => exact ⟨bad,rfl,rfl,rfl⟩
  | cons a xs ih =>
    obtain ⟨send,back,finish,reserve,branch⟩ := blocked bad
    cases a with
    | edit i =>
      obtain ⟨co,j,_,bill,same,_⟩ := edited ok i
      have stays : Stuck (command s i) p := bad
      obtain ⟨keep,k,g,m⟩ := ih co stays
      exact ⟨keep,k.trans j,g.trans (same (by simp [bad.1])),m.trans bill⟩
    | rotate policy =>
      have stays : Stuck (change s policy) p := ⟨bad.1,bad.2.imp_left
        (fun r => ⟨r.1,Nat.lt_succ_of_lt r.2⟩)⟩
      exact ih (renew ok policy).1 stays
    | _ => simpa [next,attempt,send,back,finish,reserve,branch] using ih ok bad

namespace Checks

-- No live node, physical provider, global allocator or receipt authentication assumed.
@[coder_level 0] def home : Binding :=
  ⟨⟨1,2,⟨3,4⟩⟩,⟨5,17,⟨3,6⟩⟩,⟨8,2⟩,⟨3,7⟩,10,12⟩
@[coder_level 0] def other : Binding :=
  ⟨home.workspace,⟨5,18,⟨3,16⟩⟩,⟨8,3⟩,⟨3,17⟩,11,13⟩
@[coder_level 0] def sel : Selection := ⟨home,9,1,some (31,false)⟩
@[coder_level 1] def beginGoal : Action := .edit ⟨none,.replace ⟨23,7⟩ none .plain,{}⟩
@[coder_level 0] def q (n : Nat) : Question :=
  ⟨⟨home,1,31,false⟩,⟨17,1,1,1⟩,41,some ⟨⟨17,41⟩,"Coder","ask",1,0⟩,n⟩
@[coder_level 0] def x (n : Nat) : Exchange := ⟨q n,0,50⟩
@[coder_level 0] def r (n : Nat) : Answer := ⟨x n,63,71+n,90,GoalResume.billed .progress 1,[]⟩
@[coder_level 3] def run (xs : List Action) : State := xs.foldl next (initial sel)
@[coder_level 1] def flight : List Action := [beginGoal,.reserve none (q 0),.send (x 0)]
@[coder_level 1] def paidOnce : List Action := flight ++ [.response (x 0) (.paid (r 0)),.settle]
@[coder_level 1] def back : List Action := paidOnce ++
  [.rotate none,.branch other 11,.branch home 9,.rotate sel.policy,beginGoal]
@[coder_level 1] def again : List Action := back ++ [.reserve none (q 1),.send (x 1)]

-- Relative separation is symmetric. Even a revoked full grant can be re-created;
-- a previous *complete* question cannot, since the inherited journal grew.
@[coder_level 4] theorem ancestor :
    let a := run back
    let b := run again
    Reachable (machine sel) b ∧ taken (initial sel) again = again ∧
    Separate home other ∧ Separate other home ∧
    authority (run (paidOnce ++ [.rotate none])).selection = none ∧
    authority (run (paidOnce ++ [.rotate none,.branch other 11,.branch home 9])).selection = none ∧
    a.selection = sel ∧ a.journal = [r 0] ∧ authority a.selection = some (q 0).grant ∧
    issue a none (q 0) = none ∧ (issue a none (q 1)).isSome = true ∧
    (q 1).grant = (q 0).grant ∧ (q 1).turn = (q 0).turn ∧ (q 1).visit = (q 0).visit ∧
    (x 1).ordinal = (x 0).ordinal ∧ (x 1).channel = (x 0).channel ∧
    b.outstanding = some ⟨q 1,[],.waiting (x 1)⟩ ∧ b.goal.meter.bill.calls = 1 := by
  exact ⟨reachable sel again,rfl,by decide +kernel,by decide +kernel,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- Distinguish an outer exchange substitution, inner substitution and stamp reuse.
@[coder_level 1] def mixed : List Action := again ++
  [.response (x 0) .declined,.response (x 1) (.paid (r 0)),
   .response (x 1) (.paid {r 0 with source := x 1}),.branch other 12,.settle,
   .response (x 1) (.paid (r 1)),.settle,.settle]

@[coder_level 4] theorem substitutes :
    let b := run again
    let old := {r 0 with source := x 1}
    let c := run mixed
    Reachable (machine sel) c ∧ Coherent c ∧
    (∀ o, observe b (x 0) o = none) ∧ observe b (x 1) (.paid (r 0)) = none ∧
    Permit b (.response (x 1) (.paid old)) ∧ observe b (x 1) (.paid old) = none ∧
    (observe b (x 1) (.paid (r 1))).isSome = true ∧
    taken (initial sel) mixed = again ++ [.response (x 1) (.paid (r 1)),.settle] ∧
    c.journal = [r 0,r 1] ∧ c.goal.meter.bill.calls = 2 ∧ c.outstanding = none ∧
    (r 1).payload = (r 0).payload ∧ (r 1).timestamp = (r 0).timestamp ∧ (r 1).basis = (r 0).basis := by
  have reach := reachable sel mixed
  exact ⟨reach,(safe sel).reachable reach,fun _ => rfl,rfl,
    ⟨⟨q 1,[],.waiting (x 1)⟩,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

@[coder_level 1] def retry : Exchange := ⟨q 0,1,50⟩
@[coder_level 1] def refused : List Action := flight ++ [.response (x 0) .declined]
@[coder_level 1] def stale : List Action := refused ++ [.rotate sel.policy]

@[coder_level 4] theorem stranded :
    let before := run refused
    let after := run stale
    let p : Open := ⟨q 0,[x 0],.ready⟩
    Reachable (machine sel) after ∧ taken (initial sel) stale = stale ∧
    (launch before retry).isSome = true ∧ launch before (x 0) = none ∧
    after.selection.policy = before.selection.policy ∧ Stuck after p ∧
    ∀ xs : List Action, let u := xs.foldl next after
      Stuck u p ∧ u.goal.localState.pending = true ∧ u.journal = [] ∧
      (∀ x, launch u x = none) ∧ (∀ x o, observe u x o = none) ∧ post u = none ∧
      (∀ cap q, issue u cap q = none) ∧ (∀ b g, install u b g = none) := by
  intro before after p
  have reach := reachable sel stale
  have bad : Stuck after p := ⟨rfl,.inl ⟨rfl,by decide +kernel⟩⟩
  refine ⟨reach,rfl,rfl,rfl,rfl,bad,?_⟩
  intro xs u
  obtain ⟨stuck,j,localSame,_⟩ := stuck_suffix ((safe sel).reachable reach) bad xs
  exact ⟨stuck,congrArg Lifecycle.State.pending localSame,j,blocked stuck⟩

-- This is not an authorization criterion for delayed replies. Root matching is stronger.
@[coder_level 4] theorem weak_key :
    let b := run again
    Lifecycle.key b.goal.localState = (r 0).source.request.turn ∧
    AccountedGoal.result b.goal (entry (r 0)) = .settled ∧
    observe b (x 0) (.paid (r 0)) = none ∧ post b = none := by
  exact ⟨rfl,rfl,rfl,rfl⟩

-- Distinguish an unreachable malformed state from actual history collisions.
@[coder_level 3] def swapped : State := {run paidOnce with journal := [r 1]}

@[coder_level 4] theorem malformed :
    Coherent swapped ∧ ∀ init, ¬ Reachable (machine init) swapped := by
  have co : Coherent (run paidOnce) := (safe sel).reachable (reachable sel paidOnce)
  refine ⟨⟨co.1,co.2.1,by simp [swapped],rfl⟩,?_⟩
  intro init reach
  have h := numbered reach
  change [1] = ([0] : List Nat) at h
  cases h

-- No branch alias in this control. A VisitTrail admission would be consumed once.
@[coder_level 0] def v : VisitTrail.Visit := ⟨⟨17,41⟩,"Coder","ask",1,0⟩
@[coder_level 0] def qNext : Question := {q 1 with turn := ⟨17,1,1,2⟩}
@[coder_level 0] def xNext : Exchange := ⟨qNext,0,50⟩
@[coder_level 1] def sameVisit : List Action := paidOnce ++ [.reserve none qNext,.send xNext]

@[coder_level 4] theorem repeated_visit :
    let s := run paidOnce
    let t := run sameVisit
    Reachable (machine sel) t ∧ taken (initial sel) sameVisit = sameVisit ∧
    (q 0).visit = some v ∧ qNext.visit = some v ∧
    (VisitTrail.run v.key {} [.running v,.finish ⟨v,.returned⟩]).isSome = true ∧
    VisitTrail.run v.key {} [.running v,.finish ⟨v,.returned⟩,.running v] = none ∧
    issue s (some 1) qNext = none ∧ (issue s none qNext).isSome = true ∧
    observe t (x 0) .unknown = none ∧ (observe t xNext .unknown).isSome = true := by
  exact ⟨reachable sel sameVisit,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- Different accepted histories need not leave distinguishable residues.
@[coder_level 1] def paths (ch : Nat) : List Action :=
  let y := {x 0 with channel := ch}
  [beginGoal,.reserve none (q 0),.send y,.response y .declined,.send retry,
   .response retry (.paid {r 0 with source := retry}),.settle]

@[coder_level 4] theorem lost_refusal :
    let left := paths 50
    let right := paths 51
    Reachable (machine sel) (run left) ∧ Reachable (machine sel) (run right) ∧
    taken (initial sel) left = left ∧ taken (initial sel) right = right ∧
    left ≠ right ∧ run left = run right ∧
    (run left).journal = [{r 0 with source := retry}] := by
  refine ⟨reachable sel _,reachable sel _,rfl,rfl,?_,rfl,rfl⟩
  intro same; cases same

end Checks

@[coder_level 1] def sent : Action → Option Exchange
  | .send x => some x
  | _ => none
@[coder_level 1] def answered : Action → Option Exchange
  | .response x _ => some x
  | _ => none
@[coder_level 2] def pending : Option Open → List Exchange
  | some ⟨_,_,.waiting x⟩ => [x]
  | _ => []

@[coder_level 3] theorem channel_step (ok : Coherent s) (h : attempt s a = some t) :
    pending s.outstanding ++ (sent a).toList = (answered a).toList ++ pending t.outstanding := by
  cases a with
  | edit i => simp only [attempt,Option.some.injEq] at h; subst t; simp [sent,answered,command]
  | rotate policy => simp only [attempt,Option.some.injEq] at h; subst t; simp [sent,answered,change]
  | reserve cap q =>
    obtain ⟨_,idle,_,_,slot,_⟩ := issued ok h
    rw [idle,slot]; rfl
  | send x =>
    obtain ⟨⟨q,xs,c⟩,e,ready,_,_,rfl⟩ := launched h
    cases ready; rw [e]; rfl
  | response x out =>
    obtain ⟨⟨q,xs,c⟩,p,e,w,u,rfl⟩ := observed h
    cases w; rw [e]
    cases out <;> simp [update] at u
    · subst p; rfl
    · subst p; rfl
    · obtain ⟨_,rfl⟩ := u; rfl
  | settle =>
    obtain ⟨_,idle,_,⟨q,xs,c⟩,r,e,w,_⟩ := posted ok h
    cases w; rw [e,idle]; rfl
  | branch b g =>
    obtain ⟨_,_,idle,empty,_⟩ := child ok h
    rw [idle,empty]; rfl

@[coder_level 3] theorem channel_suffix (ok : Coherent s) (xs : List Action) :
    let events := taken s xs
    pending s.outstanding ++ events.filterMap sent =
      events.filterMap answered ++ pending (xs.foldl next s).outstanding := by
  induction xs generalizing s with
  | nil => simp [taken]
  | cons a xs ih =>
    cases h : attempt s a with
    | none => simpa [taken,next,h] using ih ok
    | some u =>
      have frame := channel_step ok h
      have tail := ih (accepted ok h).2
      have eq : pending s.outstanding ++ ((sent a).toList ++ (taken u xs).filterMap sent) =
          (answered a).toList ++ ((taken u xs).filterMap answered ++ pending (xs.foldl next u).outstanding) := by
        rw [← List.append_assoc,frame,List.append_assoc,tail]
      cases es : sent a <;> cases ea : answered a <;> simpa [taken,next,h,es,ea] using eq

@[coder_level 3] theorem channel_history (sel : Selection) (xs : List Action) :
    let events := taken (initial sel) xs
    events.filterMap sent = events.filterMap answered ++
      pending (xs.foldl next (initial sel)).outstanding := channel_suffix (start sel) xs

-- The distinction is per selection incarnation, not a blanket ban on equal policy flags.
@[coder_level 2] def expired (s : State) (g : Grant) : Prop :=
  s.selection.binding ≠ g.binding ∨ g.epoch < s.selection.epoch

@[coder_level 1] def newWork : Action → Option Grant
  | .reserve _ q => some q.grant
  | .send x => some x.request.grant
  | _ => none

@[coder_level 2] theorem expired_ne {g : Grant} (old : expired s g) :
    authority s.selection ≠ some g := by
  intro eq
  obtain ⟨same,epoch⟩ := authorized eq
  exact old.elim (fun bad => bad same.symm) (fun lt => (Nat.ne_of_lt lt) epoch)

@[coder_level 3] theorem expiry_step {g : Grant} (ok : Coherent s) (h : attempt s a = some t)
    (old : expired s g) (fresh : ∀ k, a ≠ .branch g.binding k) :
    expired t g ∧ newWork a ≠ some g := by
  have live := (accepted ok h).1
  cases a with
  | edit i =>
    simp only [attempt,Option.some.injEq] at h; subst t; exact ⟨old,by simp [newWork]⟩
  | rotate pol =>
    simp only [attempt,Option.some.injEq] at h; subst t
    exact ⟨old.imp_right Nat.lt_succ_of_lt,by simp [newWork]⟩
  | reserve cap q =>
    have auth : authority s.selection = some q.grant := live.2.1
    simp only [attempt,issue] at h; split at h
    · cases h
      exact ⟨old,fun e => expired_ne old (auth.trans e)⟩
    · cases h
  | send x =>
    have auth : authority s.selection = some x.request.grant := live.1
    obtain ⟨_,_,_,_,_,rfl⟩ := launched h
    exact ⟨old,fun e => expired_ne old (auth.trans e)⟩
  | response x out =>
    obtain ⟨_,_,_,_,_,rfl⟩ := observed h
    exact ⟨old,by simp [newWork]⟩
  | settle =>
    simp only [attempt,post] at h
    cases e : s.outstanding with
    | none => simp [e] at h
    | some p =>
      cases c : p.channel <;> simp [e,c] at h
      subst t; exact ⟨old,by simp [newWork]⟩
  | branch b k =>
    simp [attempt,install] at h
    obtain ⟨_,rfl⟩ := h
    have ne : b ≠ g.binding := by intro eq; subst b; exact fresh k rfl
    exact ⟨.inl ne,by simp [newWork]⟩

-- Rejected branch proposals are harmless. Forbid only *accepted* re-installation
-- of this exact binding, not arbitrary branches or settlement against the old grant.
@[coder_level 3] theorem expired_suffix {g : Grant} (ok : Coherent s) (old : expired s g)
    (xs : List Action) (fresh : ∀ k, Action.branch g.binding k ∉ taken s xs) :
    expired (xs.foldl next s) g ∧ g ∉ (taken s xs).filterMap newWork := by
  induction xs generalizing s with
  | nil => simp [taken,old]
  | cons a xs ih =>
    cases h : attempt s a with
    | none =>
      have eq : taken s (a :: xs) = taken s xs := by simp [taken,next,h]
      rw [eq] at fresh
      simpa [taken,next,h] using ih ok old fresh
    | some u =>
      have eq : taken s (a :: xs) = a :: taken u xs := by simp [taken,next,h]
      rw [eq] at fresh ⊢
      obtain ⟨pastNow,unused⟩ := expiry_step ok h old fun k e => fresh k (by simp [e])
      obtain ⟨pastEnd,no⟩ := ih (accepted ok h).2 pastNow
        (fun k mem => fresh k (List.mem_cons_of_mem _ mem))
      refine ⟨by simpa [next,h] using pastEnd,?_⟩
      intro hit
      obtain ⟨act,mem,use⟩ := List.mem_filterMap.mp hit
      rcases List.mem_cons.mp mem with rfl | prev
      · exact unused use
      · exact no (List.mem_filterMap.mpr ⟨act,prev,use⟩)

@[coder_level 3] theorem no_revival {g : Grant} (ok : Coherent s) (live : authority s.selection = some g)
    (policy : Option (Nat × Bool)) (xs : List Action)
    (fresh : ∀ k, Action.branch g.binding k ∉ taken (change s policy) xs) :
    authority (xs.foldl next (change s policy)).selection ≠ some g ∧
    g ∉ (taken (change s policy) xs).filterMap newWork := by
  have lt : g.epoch < (change s policy).selection.epoch := by
    rw [(authorized live).2]; exact Nat.lt_succ_self _
  obtain ⟨fin,never⟩ := expired_suffix (renew ok policy).1 (.inr lt) xs fresh
  exact ⟨expired_ne fin,never⟩

namespace Checks

-- Raw proposals may repeat. This projection deliberately does not treat an
-- out-of-phase response as a queued message or a recognized provider event.
@[coder_level 1] def noisy : List Action :=
  let second := Action.response retry (.paid {r 0 with source := retry})
  [.reserve none (q 0),beginGoal,.reserve none (q 0),.reserve none (q 0),
   .response (x 0) .unknown,.send (x 0),.send (x 0),second,.response (x 0) .declined,
   .send (x 0),.send retry,.response (x 0) .declined,second,.settle,.settle]

@[coder_level 4] theorem delayed :
    let second := Outcome.paid {r 0 with source := retry}
    Reachable (machine sel) (run noisy) ∧ taken (initial sel) noisy = paths 50 ∧
    run noisy = run (paths 50) ∧ (run noisy).goal.meter.bill.calls = 1 ∧
    observe (run flight) retry second = none ∧
    (observe (run (refused ++ [.send retry])) retry second).isSome = true := by
  exact ⟨reachable sel _,rfl,rfl,rfl,rfl,rfl⟩

@[coder_level 4] theorem unresolved :
    let xs := flight ++ [.response (x 0) .unknown]
    let p : Open := ⟨q 0,[],.uncertain (x 0)⟩
    Reachable (machine sel) (run xs) ∧ taken (initial sel) xs = xs ∧
    authority (run xs).selection = some (q 0).grant ∧
    ∀ ys, let u := List.foldl next (run xs) ys
      Stuck u p ∧ observe u (x 0) (.paid (r 0)) = none ∧ launch u retry = none ∧
      u.journal = [] ∧ u.goal.meter.bill.calls = 0 := by
  intro xs p
  have reach := reachable sel xs
  have stuck : Stuck (run xs) p := ⟨rfl,.inr ⟨x 0,rfl⟩⟩
  refine ⟨reach,rfl,rfl,?_⟩
  intro ys u
  obtain ⟨st,j,_,b⟩ := stuck_suffix ((safe sel).reachable reach) stuck ys
  obtain ⟨deny,refuse,_⟩ := blocked st
  exact ⟨st,refuse _ _,deny _,j,congrArg Accounting.Ledger.calls b⟩

end Checks
-- Logical posting only. Project no money from counts.
@[coder_level 1] def commit : Action → Bool
  | .settle => true
  | _ => false

@[coder_level 3] theorem delta (ok : Coherent s) (h : attempt s a = some t) :
    ∃ d, t.journal = s.journal ++ d ∧ d.length = (commit a).toNat := by
  cases a with
  | edit i => simp only [attempt,Option.some.injEq] at h; subst t; exact ⟨[],by simp [command],rfl⟩
  | rotate p => simp only [attempt,Option.some.injEq] at h; subst t; exact ⟨[],by simp [change],rfl⟩
  | reserve cap q =>
    obtain ⟨_,_,_,_,_,j,_⟩ := issued ok h
    exact ⟨[],by simpa using j,rfl⟩
  | send x => exact ⟨[],by simpa using (waiting ok h).2.2.1,rfl⟩
  | response x o => exact ⟨[],by simpa using (recorded ok h).2.2.1,rfl⟩
  | settle =>
    obtain ⟨_,_,_,_,r,_,_,_,_,j,_⟩ := posted ok h
    exact ⟨[r],j,rfl⟩
  | branch b k =>
    obtain ⟨_,_,_,_,_,_,j,_⟩ := child ok h
    exact ⟨[],by simpa using j,rfl⟩

@[coder_level 3] theorem extends_book (ok : Coherent s) (xs : List Action) :
    ∃ d, (xs.foldl next s).journal = s.journal ++ d ∧ d.length = (taken s xs).countP commit := by
  induction xs generalizing s with
  | nil => exact ⟨[],by simp,rfl⟩
  | cons a xs ih =>
    cases h : attempt s a with
    | none => simpa [taken,next,h] using ih ok
    | some u =>
      obtain ⟨d,j,len⟩ := delta ok h
      obtain ⟨more,k,n⟩ := ih (accepted ok h).2
      refine ⟨d ++ more,?_,?_⟩
      · simp [next,h,k,j]
      · cases c : commit a <;> simp [taken,next,h,len,n,c,Nat.add_comm]

@[coder_level 2] theorem calls (xs : List Answer) (b : Accounting.Ledger) :
    (xs.foldl (fun m r => Accounting.record m r.payload.call) b).calls = b.calls + xs.length := by
  induction xs generalizing b with
  | nil => rfl
  | cons r rs ih =>
    rw [List.foldl_cons,ih,List.length_cons]
    change b.calls + 1 + rs.length = b.calls + (rs.length + 1)
    omega

@[coder_level 3] theorem tally (sel : Selection) (xs : List Action) :
    let u := xs.foldl next (initial sel)
    u.goal.meter.bill.calls = u.journal.length ∧
      u.journal.length = (taken (initial sel) xs).countP commit := by
  intro u
  obtain ⟨d,book,len⟩ := extends_book (start sel) xs
  have co : Coherent u := (safe sel).reachable (reachable sel xs)
  constructor
  · rw [co.2.1]; simpa [bills] using calls u.journal {}
  · exact (congrArg List.length book).trans len

end Coder.System.OwnerChallenge
