import Coder.System.DriverPrefix
import Coder.System.RevisionSource

/-! One unfiltered ParkedDriver history, from the committed definition
of a revision to a settlement or the admission of a delayed stop. The
launch of a resumed run need not be the defining command. -/
namespace Coder.System.DriverVersion
open ParkedDriver Lifecycle AccountedGoal DriverPrefix

-- The competing occurrence may even be a delayed clear. Do not assume
-- it is direct, latest, or a write of a particular label or budget.
@[coder_level 3] def Writes (s : Frame) (a : Action) (n : Nat) : Prop :=
  ∃ b, (route s a).post = some b ∧ RevisionSource.Writes s.driver b n

variable {s : Frame} {a : Action} {i n label : Nat} {budget : Option Nat}

@[coder_level 3] theorem unique (s : Frame) {left right head rest : List Action}
    {x y : Action} (eq : left ++ x :: right = head ++ y :: rest)
    (first : Writes (ParkedDriver.run s left) x n)
    (second : Writes (ParkedDriver.run s head) y n) :
    left = head ∧ x = y ∧ right = rest := by
  obtain ⟨b,one,h⟩ := first
  obtain ⟨c,two,g⟩ := second
  rw [ParkedDriver.project] at h g
  have pos := congrArg (inputs s) eq
  rw [(cut s left right x).2.1,(cut s head rest y).2.1,one,two] at pos
  simp only [Option.toList_some,List.singleton_append] at pos
  have same := (RevisionSource.unique pos h g).1
  exact distinct s eq (forwarded one).2.1 (forwarded two).2.1 (by unfold word plans; rw [same])

-- Separate the token budget installed by the verb from the spending cap
-- on this command. Edits inherit the former from the pre-command goal.
@[coder_level 1] def Defines (old : State) (c : Command) (label : Nat)
    (budget : Option Nat) : Prop :=
  match c with
  | .replace t limit _ => t.label = label ∧ limit = budget
  | .edit (some t) => t.label = label ∧ ∃ g, old.goal = some g ∧ g.budget = budget
  | _ => False

@[coder_level 1] theorem defines {old new : State} {c : Command} {v : Verdict}
    (put : RevisionSource.Installs old c v new)
    (seen : RevisionSource.view new = some (label,budget)) : Defines old c label budget := by
  cases c with
  | replace t limit ans => simpa [Defines,RevisionSource.view,put.2] using seen
  | edit text =>
    cases text with
    | none => contradiction
    | some t =>
      obtain ⟨g,previous,installed⟩ := put
      have facts : t.label = label ∧ g.budget = budget := by
        split at installed <;> simpa [RevisionSource.view,installed.2] using seen
      exact ⟨facts.1,g,previous,facts.2⟩
  | clear => simp [RevisionSource.view,put.2] at seen
  | _ => contradiction

@[coder_level 3] theorem direct (write : Writes s a n)
    (seen : RevisionSource.view (step s a).driver.book.localState = some (label,budget)) :
    ∃ c x cap v, a = .direct c x cap ∧ s.phase = .ready ∧ s.mail = none ∧
      verdict s a = some v ∧ (v = .started ∨ v = .saved) ∧ x.persist ∧
      Defines s.driver.book.localState c label budget ∧
      RevisionSource.Installs s.driver.book.localState c v (step s a).driver.book.localState := by
  obtain ⟨b,post,w⟩ := write
  obtain ⟨_,p,consume,c,y,submitted,gate,_,_,saved,hit,installed⟩ := RevisionSource.committed w
  have driver : (step s a).driver = Goal.step s.driver b := by simp [step,post]
  rw [← driver] at installed
  have shape := defines installed seen
  cases b with
  | delayed k verb lock x =>
    simp only [Goal.route] at submitted
    split at submitted
    · cases submitted
      cases verb <;> simp [Goal.commandFor,BusyGoal.Verb.cmd,authorize] at gate <;>
        obtain ⟨rfl,_⟩ := gate <;> contradiction
    · contradiction
  | work q =>
    cases submitted
    obtain ⟨cap,event⟩ := p
    cases event with
    | command raw x =>
      simp only [authorize,Event.command.injEq] at gate
      obtain ⟨rfl,rfl⟩ := gate
      have whereAt : a = .direct raw x cap ∧ s.phase = .ready ∧ s.mail = none := by
        cases a with
        | direct cmd y limit =>
          simp only [route] at post
          split at post
          · contradiction
          · rename_i h
            simp at h
            cases post
            exact ⟨rfl,h⟩
        | deliver o z => obtain ⟨_,_,_,_,bad,_⟩ := delivery post; contradiction
        | acquire l => cases l <;> simp [route] at post <;> grind
        | _ => simp [route] at post <;> grind
      exact ⟨raw,x,cap,_,whereAt.1,whereAt.2.1,whereAt.2.2,(forwarded post).2.2,hit,saved,shape,installed⟩
    | _ => simp [authorize] at gate

-- Includes both ends and all raw cuts (including those without posts).
@[coder_invariant, coder_level 3] def Source (i : Nat) (pre suffix : List Action)
    (n label : Nat) (budget : Option Nat) : Prop :=
  let init := ParkedDriver.start i
  ∃ before c x cap v gap, pre = before ++ .direct c x cap :: gap ∧
    let t := ParkedDriver.run init before
    let a := Action.direct c x cap
    let u := step t a
    t.phase = .ready ∧ t.mail = none ∧ Writes t a n ∧
    verdict t a = some v ∧ (v = .started ∨ v = .saved) ∧ x.persist ∧
    Defines t.driver.book.localState c label budget ∧
    RevisionSource.Installs t.driver.book.localState c v u.driver.book.localState ∧
    (∀ left right, gap = left ++ right →
      let m := (ParkedDriver.run init (before ++ a :: left)).driver.book.localState
      m.owner = i ∧ m.revision = n ∧ RevisionSource.view m = some (label,budget)) ∧
    ∀ other e rest, pre ++ suffix = other ++ e :: rest →
      Writes (ParkedDriver.run init other) e n → before = other ∧ a = e ∧ gap ++ suffix = rest

@[coder_level 3] theorem frame (s : Frame) (xs : List Action)
    (same : (ParkedDriver.run s xs).driver.book.localState.revision = s.driver.book.localState.revision) :
    RevisionSource.view (ParkedDriver.run s xs).driver.book.localState =
      RevisionSource.view s.driver.book.localState := by
  rw [ParkedDriver.project] at same ⊢
  exact RevisionSource.stable _ _ same

@[coder_level 3] theorem source (i : Nat) (pre suffix : List Action)
    (src : RevisionSource.Origin i (inputs (ParkedDriver.start i) pre)
      (inputs (ParkedDriver.run (ParkedDriver.start i) pre) suffix) n (some (label,budget))) :
    Source i pre suffix n label budget := by
  let init := ParkedDriver.start i
  have endRev : (ParkedDriver.run init pre).driver.book.localState.revision = n := by
    rw [ParkedDriver.project]; exact ((RevisionSource.origin_iff ..).mp src).2.1
  obtain ⟨before,b,gap,pos,write,seen,_⟩ := src
  obtain ⟨l,a,r,eq,post,driver⟩ := ParkedDriver.locate init pre before gap b pos
  let t := ParkedDriver.run init l
  have raw : Writes t a n := ⟨b,post,by rw [driver]; exact write⟩
  have atWrite : (step t a).driver = Goal.step (Goal.execute (Goal.initial i) before) b := by
    simp only [step,t,post,driver]; rfl
  have view : RevisionSource.view (step t a).driver.book.localState = some (label,budget) := by
    rw [atWrite]; exact seen
  obtain ⟨c,x,cap,v,rfl,ready,mail,value,hit,persist,shape,installed⟩ := direct raw view
  let u := step t (.direct c x cap)
  refine ⟨l,c,x,cap,v,r,eq,ready,mail,raw,value,hit,persist,shape,installed,?_,?_⟩
  · intro left right split
    have owner := (ParkedDriver.reachable i (l ++ .direct c x cap :: left)).1.1.1.1
    have align (ys : List Action) : ParkedDriver.run init (l ++ .direct c x cap :: ys) =
        ParkedDriver.run u ys := by
      unfold ParkedDriver.run; rw [List.foldl_append,List.foldl_cons]; rfl
    have base : u.driver.book.localState.revision = n := by
      unfold u; rw [atWrite]; exact write.2
    rw [eq,align,ParkedDriver.project] at endRev
    have same : (Goal.execute u.driver (inputs u r)).book.localState.revision =
        u.driver.book.localState.revision := endRev.trans base.symm
    have cuts := RevisionSource.interval u.driver (inputs u r) same (inputs u left)
      (inputs (ParkedDriver.run u left) right) (by rw [split]; exact (DriverPrefix.append u left right).1)
    refine ⟨owner,?_⟩
    rw [align,ParkedDriver.project]
    exact ⟨cuts.1.trans base,cuts.2.1.trans view⟩
  · intro other e rest full competitor
    rw [eq,List.append_assoc,List.cons_append] at full
    exact unique init full raw competitor

@[coder_level 3] theorem source_iff (i : Nat) (pre suffix : List Action) (n label : Nat)
    (budget : Option Nat) :
    let t := (ParkedDriver.run (ParkedDriver.start i) pre).driver.book.localState
    Source i pre suffix n label budget ↔
      t.revision = n ∧ RevisionSource.view t = some (label,budget) := by
  intro t
  constructor
  · rintro ⟨l,c,x,cap,v,r,eq,_,_,_,_,_,_,_,_,cuts,_⟩
    unfold t; rw [eq]; exact (cuts r [] (List.append_nil _).symm).2
  · rintro ⟨rfl,h⟩
    have pos : 0 < t.revision := by
      cases old : t.goal with
      | none => simp [RevisionSource.view,old] at h
      | some g => exact ((ParkedDriver.reachable i pre).1.1.1.2.2 g old).1
    apply source
    apply (RevisionSource.origin_iff ..).mpr
    unfold t at pos h ⊢
    rw [ParkedDriver.project] at pos h ⊢
    exact ⟨pos,rfl,h⟩

-- The action in this prefix determines both the 108 settlement result
-- and the 107 writer-level reply. The suffix begins after the real step.
@[coder_level 3] theorem settlement (i : Nat) (pre tail : List Action) (a : Action)
    (hit : verdict (ParkedDriver.run (ParkedDriver.start i) pre) a = some .settled) :
    let init := ParkedDriver.start i
    let t := ParkedDriver.run init pre
    let u := step t a
    ∃ r g, a = .reply r ∧ t.driver.book.localState.goal = some g ∧
      r.key.owner = i ∧ r.key.revision = t.driver.book.localState.revision ∧
      IssueSource i pre (a :: tail) r.key ∧ LaunchSource i pre r ∧
      Source i pre (a :: tail) r.key.revision g.objective g.budget ∧
      RevisionSource.view u.driver.book.localState = some (g.objective,g.budget) ∧
      u.driver.book.meter.bill = Accounting.record t.driver.book.meter.bill r.payload.call := by
  intro init t u
  obtain ⟨r,rfl,busy,_,bill,issue,launch⟩ := DriverPrefix.settled i pre tail a hit
  let a := Action.reply r
  let b := Goal.Input.work ⟨none,.reply r⟩
  have post : (route t a).post = some b := by simp [route,t,a,b,busy,init]
  have actual : u.driver = Goal.step t.driver b := by change (step t a).driver = _; simp only [step,post]
  have align : t.driver = Goal.execute (Goal.initial i) (inputs init pre) := ParkedDriver.project init pre
  have yes : result t.driver.book ⟨none,.reply r⟩ = .settled :=
    Option.some.inj ((forwarded post).2.2.symm.trans hit)
  rw [align] at yes
  obtain ⟨g,goal,owner,rev,src,kept⟩ := RevisionSource.settlement i (inputs init pre)
    (inputs u tail) none r yes
  have full : inputs t (a :: tail) = b :: inputs u tail := by rw [inputs,post]; rfl
  refine ⟨r,g,rfl,by rw [align]; exact goal,owner,by rw [align]; exact rev,issue,launch,?_,?_,bill⟩
  · apply source
    rw [full]; exact src
  · rw [actual,align]; exact kept

-- A retained envelope stores status and usage as sampled, not as they
-- must be at delivery. Recover equality of the budget from the original
-- launch slot and revision stability, not from GuardedBusy.agrees.
@[coder_level 3] theorem captured (i : Nat) (left gap : List Action) {p : Goal.Packet}
    {v : BusyGoal.Verb}
    (sample : Goal.capture (ParkedDriver.run (ParkedDriver.start i) left).driver v = some p)
    (same : p.key = Goal.identity
      (ParkedDriver.run (ParkedDriver.start i) (left ++ gap)).driver.book.localState) :
    let u := (ParkedDriver.run (ParkedDriver.start i) left).driver.book.localState
    let t := (ParkedDriver.run (ParkedDriver.start i) (left ++ gap)).driver.book.localState
    p.intent.seen.goal = u.goal ∧ u.revision = p.key.revision ∧
      RevisionSource.view u = RevisionSource.view t := by
  intro u t
  obtain ⟨_,slot,intent,_⟩ := Goal.enter sample
  have initial : p.key = Goal.identity u := (ParkedDriver.reachable i left).1.2 _ slot
  have rev : t.revision = u.revision := congrArg Goal.Token.revision (same.symm.trans initial)
  refine ⟨by rw [intent]; rfl,congrArg Goal.Token.revision initial.symm,?_⟩
  unfold t ParkedDriver.run at rev ⊢
  rw [List.foldl_append] at rev ⊢
  exact (frame (ParkedDriver.run (ParkedDriver.start i) left) gap rev).symm

-- A projected stop is not assumed to save. Its defining goal is the one
-- just BEFORE delivery, including when the verb clears that goal.
@[coder_invariant, coder_level 3] def StopSource (i : Nat) (pre tail : List Action)
    (o : Option BusyGoal.Verb) (x : Checks) (v : Verdict) (p : Goal.Packet) : Prop :=
  let init := ParkedDriver.start i
  let t := ParkedDriver.run init pre
  let a := Action.deliver o x
  let u := step t a
  ∃ left verb gap g seen, pre = left ++ .interrupt verb :: gap ∧
    Goal.capture (ParkedDriver.run init left).driver verb = some p ∧
    t.mail = some p ∧ o = some verb ∧ p.key.owner = i ∧ p.key = Goal.identity t.driver.book.localState ∧
    p.intent.seen.goal = some seen ∧ t.driver.book.localState.goal = some g ∧
    seen.objective = g.objective ∧ seen.budget = g.budget ∧
    Source i left (.interrupt verb :: gap ++ a :: tail) p.key.revision g.objective g.budget ∧
    Source i pre (a :: tail) p.key.revision g.objective g.budget ∧
    v = result t.driver.book (Goal.commandFor verb x) ∧
    u.driver.slot = none ∧ u.driver.book.meter.bill = t.driver.book.meter.bill ∧
    ∀ later other lock y, Goal.dispatch (ParkedDriver.run u later).driver p other lock y = none

@[coder_level 3] theorem stop (i : Nat) (pre tail : List Action) (o : Option BusyGoal.Verb)
    (x : Checks) (v : Verdict)
    (hit : verdict (ParkedDriver.run (ParkedDriver.start i) pre) (.deliver o x) = some v) :
    ∃ p, StopSource i pre tail o x v p := by
  let init := ParkedDriver.start i
  let t := ParkedDriver.run init pre
  let a := Action.deliver o x
  let u := step t a
  cases h : (route t a).post with
  | none => rw [(silent h).2.2] at hit; contradiction
  | some b =>
    obtain ⟨l,verb,gap,limited,mid,wait,rest,p,order,_,_,capture,_,_,_,_,_,_,mail,operand,input,_,_,_,_,_,gone,_,bill,once⟩ :=
      ParkedDriver.authorized i pre o x b h
    obtain ⟨q,_,mailed,_,_,admitted,_,_⟩ := delivery h
    have same : p = q := Option.some.inj (mail.symm.trans mailed)
    subst q
    subst b
    have align : t.driver = Goal.execute (Goal.initial i) (inputs init pre) := ParkedDriver.project init pre
    rw [align] at admitted
    obtain ⟨g,goal,owner,id,src,_⟩ := RevisionSource.admitted i (inputs init pre)
      (inputs u tail) p.key verb true x admitted
    rw [← align] at goal id
    have full : inputs t (a :: tail) = .delayed p.key verb true x :: inputs u tail := by
      rw [inputs,h]; rfl
    have sourceNow : Source i pre (a :: tail) p.key.revision g.objective g.budget := by
      apply source; rw [full]; exact src
    let later := gap ++ .park limited :: (mid ++ .release :: (wait ++ .acquire .current :: rest))
    have split : pre = l ++ .interrupt verb :: later := by simp [order,later,List.append_assoc]
    have sameId : p.key = Goal.identity (ParkedDriver.run init (l ++ .interrupt verb :: later)).driver.book.localState := by
      rw [← split]; exact id
    obtain ⟨sample,rev,kept⟩ := captured i l (.interrupt verb :: later) capture sameId
    have atLeft : RevisionSource.view (ParkedDriver.run init l).driver.book.localState =
        some (g.objective,g.budget) := by
      rw [kept,← split]
      change RevisionSource.view t.driver.book.localState = _
      simp only [RevisionSource.view,goal,Option.map_some]
    have first : Source i l (.interrupt verb :: later ++ a :: tail) p.key.revision g.objective g.budget :=
      (source_iff ..).mpr ⟨rev,atLeft⟩
    cases seen : (ParkedDriver.run init l).driver.book.localState.goal with
    | none => simp [RevisionSource.view,seen] at atLeft
    | some original =>
      simp only [RevisionSource.view,seen,Option.map_some,Option.some.injEq,Prod.mk.injEq] at atLeft
      refine ⟨p,l,verb,later,g,original,split,capture,mail,operand,owner,id,sample.trans seen,goal,
        atLeft.1,atLeft.2,first,sourceNow,?_,gone,bill,once⟩
      exact Option.some.inj (hit.symm.trans (forwarded h).2.2)

@[coder_level 3] theorem eligible (i : Nat) (pre tail : List Action) (p : Goal.Packet) (x : Checks)
    (ready : (ParkedDriver.run (ParkedDriver.start i) pre).phase = .ready)
    (mail : (ParkedDriver.run (ParkedDriver.start i) pre).mail = some p)
    (ok : Goal.admits (ParkedDriver.run (ParkedDriver.start i) pre).driver p.key true) :
    let t := ParkedDriver.run (ParkedDriver.start i) pre
    let o := some p.intent.verb
    let v := result t.driver.book (Goal.commandFor p.intent.verb x)
    verdict t (.deliver o x) = some v ∧ StopSource i pre tail o x v p := by
  intro t o v
  have post : (route t (.deliver o x)).post = some (.delayed p.key p.intent.verb true x) := by
    apply (submit_iff ..).mpr
    exact ⟨ready,p,mail,by simp [Goal.dispatch,o,t,ok]⟩
  have hit : verdict t (.deliver o x) = some v := (forwarded post).2.2
  obtain ⟨q,src⟩ := stop i pre tail o x v hit
  have same : p = q := by
    obtain ⟨_,_,_,_,_,_,_,held,_⟩ := src
    exact Option.some.inj (mail.symm.trans held)
  exact ⟨hit,same.symm ▸ src⟩

-- Reconcile two arbitrary observations in ONE raw history. No equality
-- of labels or budgets, runs, intervening actions or goals is assumed.
@[coder_level 3] theorem common {pre tail earlier later : List Action}
    {other : Nat} {limit : Option Nat}
    (wordEq : pre ++ tail = earlier ++ later)
    (first : Source i pre tail n label budget) (second : Source i earlier later n other limit) :
    label = other ∧ budget = limit ∧
    ∃ left c x cap gap₁ gap₂, pre = left ++ .direct c x cap :: gap₁ ∧
      earlier = left ++ .direct c x cap :: gap₂ ∧ gap₁ ++ tail = gap₂ ++ later ∧
      Writes (ParkedDriver.run (ParkedDriver.start i) left) (.direct c x cap) n := by
  obtain ⟨l,c,x,cap,_,g,one,_,_,write,_,_,_,_,_,cuts,_⟩ := first
  obtain ⟨h,d,y,b,_,k,two,_,_,written,_,_,_,_,_,more,_⟩ := second
  rw [one,two,List.append_assoc,List.cons_append,List.append_assoc,List.cons_append] at wordEq
  obtain ⟨rfl,cmd,rest⟩ := unique _ wordEq write written
  cases cmd
  have pair := ((cuts [] g rfl).2.2).symm.trans (more [] k rfl).2.2
  exact ⟨(Prod.mk.inj (Option.some.inj pair)).1,(Prod.mk.inj (Option.some.inj pair)).2,
    l,c,x,cap,g,k,one,two,rest,write⟩

namespace Witness
open ParkedDriver.Controls (create)

-- Park, save the identical text twice, fail another edit, then resume.
-- Three different committed versions have the same observed pair.
@[coder_level 1] def same : Action := .direct (.edit (some ⟨9,13⟩)) {} none
@[coder_level 1] def first : List Action :=
  [.acquire .current,create true,.park false,.release,.acquire .current,same,.release,.acquire .current]
@[coder_level 1] def nextRun : List Action :=
  [.release,.acquire .current,.direct (.edit (some ⟨8,11⟩)) {persist := false} none,
   .release,.acquire .current,.direct .resume {} none,.issue true none,.interrupt .clear]
@[coder_level 1] def pre := first ++ same :: nextRun
@[coder_level 1] def answer : Reply Session.Receipt := ⟨⟨7,3,2,1⟩,DelayedReplay.receipt false⟩
@[coder_level 1] def after : List Action := [.reply answer,.park false,.release,.acquire .current]
@[coder_level 1] def clear := Action.deliver (some .clear) {}
@[coder_level 1] def ready (n : Nat) : Frame :=
  ⟨{book := {localState := ⟨7,some ⟨9,.paused,some 100,0,1⟩,n,1,0,false⟩}},.ready,none⟩

@[coder_level 3] theorem edited :
    let t := ParkedDriver.run (ParkedDriver.start 7) first
    let u := step t same
    t = ready 2 ∧ u.driver.book.localState.goal = t.driver.book.localState.goal ∧
    Writes t same 3 ∧ u = {ready 3 with phase := .done} := by
  intro t u
  have old : t = ready 2 := by
    let a : List Action := [.acquire .current,create true,.park false]
    let b := step ParkedDriver.Controls.live (.park false)
    have start : ParkedDriver.run (ParkedDriver.start 7) a = b := rfl
    change ParkedDriver.run (ParkedDriver.run (ParkedDriver.start 7) a)
      [.release,.acquire .current,same,.release,.acquire .current] = _
    rw [start]; rfl
  refine ⟨old,?_⟩
  unfold u; rw [old]
  exact ⟨rfl,⟨.work ⟨none,.command (.edit (some ⟨9,13⟩)) {}⟩,rfl,
    by change (1 : Nat) ≠ 0; decide,rfl⟩,rfl⟩

@[coder_level 1] def packet : Goal.Packet :=
  ⟨⟨7,3,2⟩,⟨.clear,⟨some ⟨9,.active,some 100,0,1⟩,3⟩⟩⟩
@[coder_level 1] def waiting : Frame :=
  ⟨⟨{localState := ⟨7,some ⟨9,.active,some 100,0,1⟩,3,2,1,true⟩},some ⟨7,3,2⟩⟩,.busy,some packet⟩

@[coder_level 3] theorem resumed : ParkedDriver.run (ParkedDriver.start 7) pre = waiting := by
  have split : ParkedDriver.run (ParkedDriver.start 7) pre =
      ParkedDriver.run (step (ParkedDriver.run (ParkedDriver.start 7) first) same) nextRun := by
    simp only [pre,ParkedDriver.run,List.foldl_append,List.foldl_cons]
  rw [split,edited.2.2.2]
  let gap : List Action := [.release,.acquire .current,
    .direct (.edit (some ⟨8,11⟩)) {persist := false} none,.release,.acquire .current]
  have kept : ParkedDriver.run {ready 3 with phase := .done} gap = ready 3 := rfl
  change ParkedDriver.run (ParkedDriver.run {ready 3 with phase := .done} gap)
    [.direct .resume {} none,.issue true none,.interrupt .clear] = _
  rw [kept]; rfl

-- The reply and stop belong to the second run of the third revision.
-- Usage changes between capture and delivery; the defining budget cannot.
@[coder_level 3] theorem both (tail : List Action) :
    let init := ParkedDriver.start 7
    let due := ParkedDriver.run init pre
    let t := ParkedDriver.run init (pre ++ after)
    verdict due (.reply answer) = some .settled ∧
    IssueSource 7 pre (after ++ clear :: tail) answer.key ∧ LaunchSource 7 pre answer ∧
    Source 7 pre (after ++ clear :: tail) 3 9 (some 100) ∧
    ¬ Source 7 pre (after ++ clear :: tail) 2 9 (some 100) ∧
    ¬ Source 7 pre (after ++ clear :: tail) 3 9 (some 101) ∧
    t.driver.book.localState.goal = some ⟨9,.paused,some 100,27,1⟩ ∧
    verdict t clear = some .saved ∧ StopSource 7 (pre ++ after) tail (some .clear) {} .saved packet ∧
    Source 7 (pre ++ after) (clear :: tail) 3 9 (some 100) ∧
    (step t clear).driver.book.localState.goal = none ∧
    ∀ other e rest, (pre ++ after) ++ clear :: tail = other ++ e :: rest →
      Writes (ParkedDriver.run init other) e 3 → first = other ∧ same = e ∧
        nextRun ++ (after ++ clear :: tail) = rest := by
  dsimp only
  have arrival : ParkedDriver.run (ParkedDriver.start 7) (pre ++ after) = ParkedDriver.run waiting after := by
    unfold ParkedDriver.run
    rw [List.foldl_append]; exact congrArg (fun s => ParkedDriver.run s after) resumed
  have hit : verdict (ParkedDriver.run (ParkedDriver.start 7) pre) (.reply answer) = some .settled := by
    rw [resumed]; rfl
  obtain ⟨r,g,raw,goal,_,_,issue,launch,src,_,_⟩ := settlement 7 pre
    ([.park false,.release,.acquire .current] ++ clear :: tail) (.reply answer) hit
  cases raw
  rw [resumed] at goal
  have actual : g = ⟨9,.active,some 100,0,1⟩ := Option.some.inj goal.symm
  subst g
  let t := ParkedDriver.run (ParkedDriver.start 7) (pre ++ after)
  have readyAt : t.phase = .ready := by unfold t; rw [arrival]; rfl
  have mail : t.mail = some packet := by unfold t; rw [arrival]; rfl
  have admitted : Goal.admits t.driver packet.key true := by unfold t; rw [arrival]; rfl
  have stopSrc := eligible 7 (pre ++ after) tail packet {} readyAt mail admitted
  dsimp only at stopSrc
  rw [arrival] at stopSrc
  have stopDef : Source 7 (pre ++ after) (clear :: tail) 3 9 (some 100) := by
    apply (source_iff ..).mpr
    rw [arrival]; exact ⟨rfl,rfl⟩
  rw [arrival]
  refine ⟨hit,issue,launch,src,?_,?_,rfl,stopSrc.1,stopSrc.2,stopDef,rfl,?_⟩
  · intro bad
    have h := ((source_iff ..).mp bad).1
    rw [resumed] at h; contradiction
  · intro bad
    have h := ((source_iff ..).mp bad).2
    rw [resumed] at h; contradiction
  · intro other e rest pos write
    rw [List.append_assoc,pre,List.append_assoc,List.cons_append] at pos
    exact unique (ParkedDriver.start 7) pos edited.2.2.1 write

end Witness
end Coder.System.DriverVersion
