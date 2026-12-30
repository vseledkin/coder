import Coder.System.ParkedDriver
import Coder.System.SentHistory

/-! Project actual one-mail ParkedDriver attempts to the foreground audit.
The projection keeps one row per raw action, including absence of a post.
All transitions below are existing driver transitions, not a new scheduler. -/
namespace Coder.System.DriverPrefix
open ParkedDriver Lifecycle AccountedGoal

@[coder_level 0] abbrev Local := Event Session.Receipt

-- Only use on a driver post: even a delayed packet has already passed
-- the run, verb and lock checks when it appears in this projection.
@[coder_level 2] def request : Goal.Input → Proposal
  | .work p => p
  | .delayed _ v _ x => Goal.commandFor v x

@[coder_level 3] def emitted (s : Frame) (a : Action) : Option Local :=
  (route s a).post.map fun b => authorize s.driver.book.meter (request b)

@[coder_level 3] def verdict (s : Frame) (a : Action) : Option Verdict :=
  (route s a).post.map fun b => result s.driver.book (request b)

@[coder_level 3] def plans (s : Frame) (xs : List Action) := Goal.script s.driver (inputs s xs)
@[coder_level 3] def word (s : Frame) (xs : List Action) := events s.driver.book (plans s xs)

variable {i : Nat} {s : Frame} {a : Action} {b : Goal.Input} {e : Local}

@[coder_level 3] theorem posted (hit : (route s a).post = some b) :
    ∃ consume, Goal.route s.driver b = some (request b,consume) := by
  cases b with
  | work p => exact ⟨false,rfl⟩
  | delayed k v lock x =>
    refine ⟨true,?_⟩
    cases a with
    | deliver o y =>
      obtain ⟨_,p,_,yes⟩ := (submit_iff ..).mp hit
      unfold Goal.dispatch at yes
      split at yes
      · rename_i h
        cases yes
        simp [Goal.route,request,(Bool.and_eq_true_iff.mp h).2]
      · contradiction
    | acquire l => cases l <;> simp [route] at hit <;> grind
    | _ => simp [route] at hit <;> grind

@[coder_level 3] theorem forwarded (hit : (route s a).post = some b) :
    (step s a).driver.book = advance s.driver.book (request b) ∧
    emitted s a = some (authorize s.driver.book.meter (request b)) ∧
    verdict s a = some (result s.driver.book (request b)) := by
  obtain ⟨consume,yes⟩ := posted hit
  simp [step,hit,Goal.step,yes,Goal.commit,emitted,verdict]

@[coder_level 3] theorem silent (no : (route s a).post = none) :
    (step s a).driver = s.driver ∧ emitted s a = none ∧ verdict s a = none := by
  simp [step,no,emitted,verdict]

@[coder_level 3] theorem plans_cons (s : Frame) (a : Action) (xs : List Action) :
    plans s (a :: xs) = ((route s a).post.map request).toList ++ plans (step s a) xs := by
  unfold plans
  rw [inputs]
  cases h : (route s a).post with
  | none => simp [step,h]
  | some b =>
    obtain ⟨_,yes⟩ := posted h
    simp [Goal.script,yes,step,h]

@[coder_level 3] theorem word_cons (s : Frame) (a : Action) (xs : List Action) :
    word s (a :: xs) = (emitted s a).toList ++ word (step s a) xs := by
  unfold word
  rw [plans_cons]
  cases h : (route s a).post with
  | none => simp [(silent h).1,(silent h).2.1]
  | some b => simp [events,(forwarded h).1,(forwarded h).2.1]

@[coder_level 3] theorem append (s : Frame) (xs ys : List Action) :
    let t := ParkedDriver.run s xs
    inputs s (xs ++ ys) = inputs s xs ++ inputs t ys ∧
    plans s (xs ++ ys) = plans s xs ++ plans t ys ∧
    word s (xs ++ ys) = word s xs ++ word t ys := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons a xs ih =>
    obtain ⟨ins,ps,es⟩ := ih (step s a)
    simp only [List.cons_append,inputs,plans_cons,word_cons,ins,ps,es,List.append_assoc]
    exact ⟨rfl,rfl,rfl⟩

-- No post and a posted refusal are different observations. The frame
-- can change (lease, mail, phase) even when the writer does not.
@[coder_level 3] def rows (s : Frame) : List Action → List (Action × Option Local × Option Verdict)
  | [] => []
  | a :: xs => (a,emitted s a,verdict s a) :: rows (step s a) xs

@[coder_level 3] theorem retained (s : Frame) (xs : List Action) :
    (rows s xs).map Prod.fst = xs ∧ (rows s xs).filterMap (·.2.1) = word s xs := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons a xs ih =>
    obtain ⟨raw,es⟩ := ih (step s a)
    simp only [rows,List.map_cons,raw,List.filterMap_cons,es,word_cons]
    cases emitted s a <;> exact ⟨trivial,rfl⟩

@[coder_level 3] theorem cut (s : Frame) (xs ys : List Action) (a : Action) :
    let t := ParkedDriver.run s xs
    let u := step t a
    rows s (xs ++ a :: ys) = rows s xs ++ (a,emitted t a,verdict t a) :: rows u ys ∧
    inputs s (xs ++ a :: ys) = inputs s xs ++ ((route t a).post.toList ++ inputs u ys) ∧
    plans s (xs ++ a :: ys) = plans s xs ++ (((route t a).post.map request).toList ++ plans u ys) ∧
    word s (xs ++ a :: ys) = word s xs ++ ((emitted t a).toList ++ word u ys) := by
  intro t u
  obtain ⟨ins,ps,es⟩ := append s xs (a :: ys)
  rw [inputs] at ins
  rw [plans_cons] at ps
  rw [word_cons] at es
  refine ⟨?_,ins,ps,es⟩
  clear ins ps es
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons _) (ih (step s x))

@[coder_level 3] theorem excluded (busy : s.phase = .busy) (c : Command) (x : Checks)
    (cap : Option Nat) (o : Option BusyGoal.Verb) (ys : List Action) :
    let d := Action.direct c x cap
    let m := Action.deliver o x
    step s d = s ∧ step s m = s ∧ (route s d).post = none ∧ (route s m).post = none ∧
    rows s (d :: m :: ys) = (d,none,none) :: (m,none,none) :: rows s ys ∧
    word s (d :: m :: ys) = word s ys := by
  intro d m
  obtain ⟨sd,nd,sm,nm,_⟩ := ParkedDriver.excluded busy c x cap o
  refine ⟨sd,sm,nd,nm,?_⟩
  simp only [rows,word_cons,d,m,sd,sm,emitted,verdict,nd,nm]
  exact ⟨rfl,rfl⟩

@[coder_level 3] theorem command_ready {c : Command} {x : Checks}
    (hit : emitted s a = some (.command c x)) : s.phase = .ready := by
  apply Classical.byContradiction
  intro bad
  cases a with
  | acquire l => cases l <;> simp [emitted,route,request,authorize] at hit <;> grind
  | direct | deliver => simp [emitted,route,bad] at hit
  | _ => simp [emitted,route,request,authorize] at hit <;> grind

@[coder_level 3] theorem permitted (ok : Sound i s) (hit : emitted s a = some e) :
    ObjectiveAudit.permits s.driver.book.localState e := by
  cases e with
  | command c x =>
    have ready := command_ready hit
    have off := (quiet ok (by rw [ready]; decide)).1
    cases c <;> simp [ObjectiveAudit.permits,off]
  | _ => rfl

-- The recorded result is the one returned by the gated proposal, and
-- is also the verdict in the guarded semantics. No screen filtering.
@[coder_level 3] theorem observed (ok : Sound i s) (hit : emitted s a = some e) :
    ∃ b, (route s a).post = some b ∧ authorize s.driver.book.meter (request b) = e ∧
      verdict s a = some (result s.driver.book (request b)) ∧
      (step s a).driver.book = advance s.driver.book (request b) ∧
      ObjectiveAudit.attempt decode s.driver.book.localState e =
        (result s.driver.book (request b),(step s a).driver.book.localState) := by
  have perm := permitted ok hit
  cases post : (route s a).post with
  | none => rw [(silent post).2.1] at hit; contradiction
  | some b =>
    obtain ⟨book,event,v⟩ := forwarded post
    have eq := Option.some.inj (event.symm.trans hit)
    refine ⟨b,rfl,eq,v,book,?_⟩
    rw [ObjectiveAudit.attempt,ite_eq_left perm,← eq,book]
    rfl

@[coder_level 3] theorem guarded (ok : Sound i s) (xs : List Action) :
    ObjectiveAudit.Guarded decode s.driver.book.localState (word s xs) := by
  induction xs generalizing s with
  | nil => trivial
  | cons a xs ih =>
    have rest := ih (ParkedDriver.preserve ok a)
    rw [word_cons]
    cases h : (route s a).post with
    | none =>
      obtain ⟨same,no,_⟩ := silent h
      rw [same] at rest
      rw [no]; exact rest
    | some b =>
      obtain ⟨book,event,_⟩ := forwarded h
      rw [event]
      rw [book] at rest
      exact ⟨permitted ok event,rest⟩

@[coder_level 3] theorem projection (ok : Sound i s) (xs : List Action) :
    let l := s.driver.book.localState
    let es := word s xs
    let t := (ParkedDriver.run s xs).driver.book
    ObjectiveAudit.Guarded decode l es ∧ ObjectiveAudit.screen decode l es = es ∧
    ObjectiveAudit.execute decode l es = t.localState ∧
    t.meter.bill = ((ObjectiveAudit.credited decode l es).map fun r => r.payload.call).foldl
      Accounting.record s.driver.book.meter.bill := by
  intro l es t
  have guard := guarded ok xs
  have same := ObjectiveAudit.identity decode guard
  have exec := (ObjectiveAudit.projection decode l es).2
  have done := ParkedDriver.history ok.1 xs
  refine ⟨guard,same,?_,?_⟩
  · rw [← exec,same]; exact done.2.2.1.symm
  · rw [ObjectiveAudit.credited,same]; exact done.2.2.2.2.2.2.1

-- From any INITIALIZED action prefix, not a presumed guarded schedule.
@[coder_level 3] theorem history (i : Nat) (xs : List Action) :
    let es := word (ParkedDriver.start i) xs
    let t := (ParkedDriver.run (ParkedDriver.start i) xs).driver.book
    ObjectiveAudit.Guarded decode {owner := i} es ∧
    ObjectiveAudit.execute decode {owner := i} es = t.localState ∧
    t.meter.bill = ((ObjectiveAudit.credited decode {owner := i} es).map fun r => r.payload.call).foldl
      Accounting.record {} := by
  have h := projection (ParkedDriver.reachable i []) xs
  exact ⟨h.1,h.2.2⟩

-- Invert a projected position, retaining even silent actions on both sides.
@[coder_level 3] theorem lift (s : Frame) (xs : List Action) {before after : List Local}
    (pos : word s xs = before ++ e :: after) :
    ∃ pre a post, xs = pre ++ a :: post ∧ word s pre = before ∧
      let t := ParkedDriver.run s pre
      emitted t a = some e ∧ word (step t a) post = after := by
  induction xs generalizing s before with
  | nil => simp [word,plans,inputs,Goal.script,events] at pos
  | cons a xs ih =>
    rw [word_cons] at pos
    cases h : emitted s a with
    | none =>
      rw [h] at pos
      obtain ⟨pre,b,post,eq,w,tail⟩ := ih (step s a) pos
      exact ⟨a :: pre,b,post,by rw [eq]; rfl,by rw [word_cons,h]; exact w,tail⟩
    | some v =>
      rw [h] at pos
      cases before with
      | nil =>
        obtain ⟨rfl,endEq⟩ := List.cons.inj pos
        exact ⟨[],a,xs,rfl,rfl,h,endEq⟩
      | cons x ys =>
        obtain ⟨rfl,rest⟩ := List.cons.inj pos
        obtain ⟨pre,b,post,eq,w,tail⟩ := ih (step s a) rest
        exact ⟨a :: pre,b,post,by rw [eq]; rfl,by rw [word_cons,h,w]; rfl,tail⟩

-- Silent stretches can have equal projected prefixes. Two emitting
-- positions in the same raw history cannot share such a prefix.
@[coder_level 3] theorem distinct (s : Frame) {left right head rest : List Action}
    {x y : Action} {v w : Local} (eq : left ++ x :: right = head ++ y :: rest)
    (one : emitted (ParkedDriver.run s left) x = some v)
    (two : emitted (ParkedDriver.run s head) y = some w)
    (same : word s left = word s head) : left = head ∧ x = y ∧ right = rest := by
  rcases List.append_eq_append_iff.mp eq with ⟨gap,rfl,tail⟩ | ⟨gap,rfl,tail⟩
  · cases gap with
    | nil => simp at tail; exact ⟨by simp,tail⟩
    | cons a xs =>
      obtain ⟨rfl,_⟩ := List.cons.inj tail
      rw [(append s left _).2.2,word_cons,one] at same
      have len := congrArg List.length same
      simp at len
  · cases gap with
    | nil => simp at tail; exact ⟨by simp,tail.1.symm,tail.2.symm⟩
    | cons a xs =>
      obtain ⟨rfl,_⟩ := List.cons.inj tail
      rw [(append s head _).2.2,word_cons,two] at same
      have len := congrArg List.length same
      simp at len

@[coder_level 3] theorem delivery {o : Option BusyGoal.Verb} {x : Checks}
    (hit : (route s (.deliver o x)).post = some b) :
    ∃ p, s.phase = .ready ∧ s.mail = some p ∧ o = some p.intent.verb ∧
      b = .delayed p.key p.intent.verb true x ∧ Goal.admits s.driver p.key true ∧
      verdict s (.deliver o x) = some (result s.driver.book (Goal.commandFor p.intent.verb x)) ∧
      (step s (.deliver o x)).driver.slot = none := by
  obtain ⟨ready,p,mail,yes⟩ := (submit_iff ..).mp hit
  unfold Goal.dispatch at yes
  split at yes
  · rename_i guard
    obtain ⟨verb,ok⟩ := Bool.and_eq_true_iff.mp guard
    cases yes
    refine ⟨p,ready,mail,beq_iff_eq.mp verb,rfl,ok,(forwarded hit).2.2,?_⟩
    simp [step,hit,Goal.step,Goal.route,ok,Goal.commit,(Goal.management _ _ _).1]
  · contradiction

@[coder_level 3] theorem issuing {v : Bool} (hit : emitted s a = some (.dispatch v)) :
    ∃ permit cap, a = .issue permit cap ∧ s.phase = .busy ∧ s.mail = none ∧
      (route s a).post = some (.work ⟨cap,.dispatch permit⟩) ∧
      (permit && allowed s.driver.book.meter cap) = v := by
  cases a with
  | issue permit cap =>
    refine ⟨permit,cap,rfl,?_⟩
    simp only [emitted,route] at hit
    split at hit
    · rename_i guard
      simp at guard
      obtain ⟨busy,mail⟩ := guard
      exact ⟨busy,mail,by simp [route,busy,mail],by simpa [request,authorize] using hit⟩
    · contradiction
  | deliver o x =>
    cases h : (route s (.deliver o x)).post with
    | none => rw [(silent h).2.1] at hit; contradiction
    | some b =>
      obtain ⟨p,_,_,_,rfl,_⟩ := delivery h
      rw [(forwarded h).2.1] at hit; simp [request,Goal.commandFor,authorize] at hit
  | acquire l => cases l <;> simp [emitted,route,request,authorize] at hit <;> grind
  | _ => simp [emitted,route,request,authorize] at hit <;> grind

-- Compare any raw action producing sent, not just one already known to
-- be an issue, or one selected by a matching final pending state.
@[coder_level 3] def Sent (s : Frame) (a : Action) (k : Key) : Prop :=
  verdict s a = some .sent ∧ key (step s a).driver.book.localState = k

@[coder_level 3] theorem sent_iff (ok : Sound i s) (k : Key) : Sent s a k ↔
    emitted s a = some (.dispatch true) ∧ SentHistory.Issued s.driver.book.localState true k := by
  cases h : emitted s a with
  | none =>
    simp [emitted] at h
    simp [Sent,(silent h).2.2]
  | some e =>
    obtain ⟨_,_,_,v,_,res⟩ := observed ok h
    rw [ObjectiveAudit.attempt,ite_eq_left (permitted ok h)] at res
    unfold Sent
    have vEq := congrArg Prod.fst res
    have tEq := congrArg Prod.snd res
    simp only at vEq tEq
    rw [v,← vEq,← tEq]
    cases e with
    | dispatch b =>
      simp only [Lifecycle.apply,Option.some.injEq,Event.dispatch.injEq]
      constructor
      · rintro ⟨go,target⟩
        have yes := (issued_key _ _ go).1
        subst b; exact ⟨rfl,go,target⟩
      · rintro ⟨rfl,issued⟩; exact issued
    | command c x => cases c <;> simp [Lifecycle.apply,command,inFlight,store,Lifecycle.launch] <;> grind
    | _ => simp [Lifecycle.apply,receive,park] <;> grind

@[coder_level 3] theorem unique_sent (i : Nat) {left right head rest : List Action}
    {x y : Action} {k : Key} (eq : left ++ x :: right = head ++ y :: rest)
    (first : Sent (ParkedDriver.run (ParkedDriver.start i) left) x k)
    (second : Sent (ParkedDriver.run (ParkedDriver.start i) head) y k) :
    left = head ∧ x = y ∧ right = rest := by
  let init := ParkedDriver.start i
  obtain ⟨one,go⟩ := (sent_iff (ParkedDriver.reachable i left) k).mp first
  obtain ⟨two,again⟩ := (sent_iff (ParkedDriver.reachable i head) k).mp second
  have split : word init left ++ .dispatch true :: word (step (ParkedDriver.run init left) x) right =
      word init head ++ .dispatch true :: word (step (ParkedDriver.run init head) y) rest := by
    have h := congrArg (word init) eq
    rw [(cut init left right x).2.2.2,(cut init head rest y).2.2.2,one,two] at h
    exact h
  apply distinct init eq one two
  apply (SentHistory.unique_dispatch decode true (k := k) (Lifecycle.initial i) split ?_ ?_).1
  · change SentHistory.Issued (ObjectiveAudit.execute decode {owner := i} (word init left)) true k
    rw [(history i left).2.1]; exact go
  · change SentHistory.Issued (ObjectiveAudit.execute decode {owner := i} (word init head)) true k
    rw [(history i head).2.1]; exact again

-- Invert the driver's actual observed settlement. A late callback after
-- park may have no post at all; a stale posted one is not a settlement.
@[coder_level 3] theorem paid (hit : verdict s a = some .settled) :
    ∃ r, a = .reply r ∧ s.phase = .busy ∧ emitted s a = some (.reply r) ∧
      (receive decode s.driver.book.localState r).1 = .settled ∧
      (step s a).driver.book.meter.bill = Accounting.record s.driver.book.meter.bill r.payload.call := by
  cases h : (route s a).post with
  | none => rw [(silent h).2.2] at hit; contradiction
  | some b =>
    obtain ⟨book,event,v⟩ := forwarded h
    have yes := Option.some.inj (v.symm.trans hit)
    cases b with
    | delayed k verb l x =>
      cases verb <;> simp [request,Goal.commandFor,BusyGoal.Verb.cmd,result,authorize,
        Lifecycle.apply,command,store,inFlight] at yes <;> grind
    | work p =>
      obtain ⟨cap,e⟩ := p
      cases e with
      | command c x =>
        cases c <;> simp [request,result,authorize,Lifecycle.apply,command,store,inFlight,Lifecycle.launch] at yes <;> grind
      | reply r =>
        have accept : (receive decode s.driver.book.localState r).1 = .settled := yes
        have debt := (decision decode _ _).1.mp accept
        have input : a = .reply r ∧ s.phase = .busy := by
          cases a with
          | deliver o x => obtain ⟨_,_,_,_,bad,_⟩ := delivery h; contradiction
          | acquire l => cases l <;> simp [route] at h <;> grind
          | _ => simp [route] at h <;> grind
        refine ⟨r,input.1,input.2,event,accept,?_⟩
        rw [book]
        simp [request,advance,authorize,impact,debt,Lifetime.step]
      | _ => simp [request,result,authorize,Lifecycle.apply,send,park] at yes <;> grind

-- The sole raw issue must actually post, return sent and be allowed
-- under the cap on its own action, using the pre-dispatch book.
@[coder_invariant, coder_level 3] def IssueSource (i : Nat) (pre suffix : List Action)
    (k : Key) : Prop :=
  let init := ParkedDriver.start i
  let debt := (ParkedDriver.run init pre).driver.book.localState
  ∃ before cap gap, pre = before ++ .issue true cap :: gap ∧
    let u := ParkedDriver.run init before
    let send := Action.issue true cap
    u.phase = .busy ∧ u.mail = none ∧ u.driver.book.localState.pending = false ∧
    allowed u.driver.book.meter cap ∧
    (route u send).post = some (.work ⟨cap,.dispatch true⟩) ∧
    emitted u send = some (.dispatch true) ∧ Sent u send k ∧
    (∀ left right, gap = left ++ right →
      let v := ParkedDriver.run init (before ++ send :: left)
      v.phase = .busy ∧ v.driver.book.localState = debt ∧ debt.pending ∧ key debt = k) ∧
    ∀ other x rest, pre ++ suffix = other ++ x :: rest →
      Sent (ParkedDriver.run init other) x k →
      before = other ∧ send = x ∧ gap ++ suffix = rest

@[coder_level 3] theorem state_at (i : Nat) (xs : List Action) :
    SentHistory.walk decode true {owner := i} (word (ParkedDriver.start i) xs) =
      (ParkedDriver.run (ParkedDriver.start i) xs).driver.book.localState := (history i xs).2.1

@[coder_level 3] theorem issue_source (i : Nat) (pre suffix : List Action)
    {r : Reply Session.Receipt} {post : List Local}
    (src : SentHistory.Source decode true i (word (ParkedDriver.start i) pre) r post) :
    IssueSource i pre suffix r.key := by
  let init := ParkedDriver.start i
  obtain ⟨_,_,_,_,before,v,gap,_,pos,issued,yes,free,_,_,_,_,_,cuts,_⟩ := src
  subst v
  obtain ⟨left,a,right,split,prior,em,after⟩ := lift init pre pos
  let u := ParkedDriver.run init left
  obtain ⟨permit,cap,rfl,busy,empty,actual,gate⟩ := issuing em
  obtain ⟨rfl,allow⟩ := Bool.and_eq_true_iff.mp gate
  rw [← prior,state_at] at issued free
  have sent := (sent_iff (a := .issue true cap) (ParkedDriver.reachable i left) r.key).mpr ⟨em,issued⟩
  refine ⟨left,cap,right,split,busy,empty,free,allow,actual,em,sent,?_,?_⟩
  · intro l h eq
    let t := step u (.issue true cap)
    have align : gap = word t l ++ word (ParkedDriver.run t l) h := by
      rw [← after,eq]; exact (append t l h).2.2
    obtain ⟨same,pending,tag,_⟩ := cuts _ _ align
    have mapped : word init (left ++ .issue true cap :: l) = before ++ .dispatch true :: word t l := by
      rw [(cut init left l _).2.2.2,prior,em]; rfl
    rw [← mapped,state_at] at same pending tag
    rw [state_at] at same
    have on := ((ParkedDriver.reachable i (left ++ .issue true cap :: l)).1.1.1.2.1 pending).1
    exact ⟨(ParkedDriver.reachable i _).2 on,same,same ▸ pending,by rw [← same]; exact tag⟩
  · intro other x rest eq hit
    rw [split,List.append_assoc,List.cons_append] at eq
    exact unique_sent i eq sent hit

-- A starting command is direct, never delivery of a retained stop.
-- Recover the original checks as well as their gated form.
@[coder_level 3] theorem starting (ok : Sound i s) {c : Command} {x : Checks}
    (event : emitted s a = some (.command c x))
    (yes : (ObjectiveAudit.attempt decode s.driver.book.localState (.command c x)).1 = .started) :
    ∃ y cap, a = .direct c y cap ∧ s.phase = .ready ∧ s.mail = none ∧
      x = {y with admission := y.admission && allowed s.driver.book.meter cap} ∧
      allowed s.driver.book.meter cap ∧ verdict s a = some .started ∧
      (step s a).phase = .busy ∧
      (step s a).driver.slot = some (Goal.identity (step s a).driver.book.localState) ∧
      (step s a).driver.book.localState =
        (ObjectiveAudit.attempt decode s.driver.book.localState (.command c x)).2 := by
  obtain ⟨b,post,auth,v,_,res⟩ := observed ok event
  rw [res] at yes
  change result s.driver.book (request b) = .started at yes
  cases b with
  | delayed k verb l y => exact ((Goal.management _ verb y).1 yes).elim
  | work p =>
    obtain ⟨cap,e⟩ := p
    obtain ⟨cmd,y,actual,shape,ready,empty,busy⟩ := direct_only _ _ _ post yes
    change e = .command cmd y at shape
    subst e
    simp only [request,authorize,Event.command.injEq] at auth
    obtain ⟨rfl,rfl⟩ := auth
    subst a
    have live := ParkedDriver.launch s cmd y cap (by rw [ready]; decide) busy
    rw [yes] at v
    exact ⟨y,cap,rfl,ready,empty,rfl,live.2.2.2.1,v,busy,live.2.2.2.2.1,(congrArg Prod.snd res).symm⟩

@[coder_invariant, coder_level 3] def LaunchSource (i : Nat) (pre : List Action)
    (r : Reply Session.Receipt) : Prop :=
  let init := ParkedDriver.start i
  ∃ before c y cap gap label, pre = before ++ .direct c y cap :: gap ∧
    let u := ParkedDriver.run init before
    let a := Action.direct c y cap
    let live := step u a
    let l := live.driver.book.localState
    u.phase = .ready ∧ u.mail = none ∧ allowed u.driver.book.meter cap ∧
    verdict u a = some .started ∧ Explicit (P := Session.Receipt) (.command c y) ∧
    live.phase = .busy ∧ live.driver.slot = some (Goal.identity l) ∧ l.run = r.key.run ∧
    r.key.turn = (ObjectiveAudit.credited decode l (word live gap)).length + 1 ∧
    ObjectiveAudit.Continuity decode l (word live gap) r label ∧
    ∀ left right, gap = left ++ right →
      let t := ParkedDriver.run live left
      let m := t.driver.book.localState
      t.phase = .busy ∧ active m ∧ m.run = r.key.run ∧ m.revision = r.key.revision ∧
      ObjectiveAudit.objective m = some label

@[coder_level 3] theorem provenance (i : Nat) (pre suffix : List Action)
    (r : Reply Session.Receipt)
    (hit : (receive decode (ParkedDriver.run (ParkedDriver.start i) pre).driver.book.localState r).1 = .settled) :
    IssueSource i pre suffix r.key ∧ LaunchSource i pre r := by
  let init := ParkedDriver.start i
  rw [← (history i pre).2.1] at hit
  obtain ⟨src,before,c,x,after,label,pos,_,explicit,yes,runEq,_,turn,continuous⟩ :=
    SentHistory.foreground decode i (word init pre) r [] hit
  refine ⟨issue_source i pre suffix src,?_⟩
  obtain ⟨left,a,right,split,prior,em,rest⟩ := lift init pre pos
  rw [← prior,(history i left).2.1] at yes runEq turn continuous
  obtain ⟨y,cap,rfl,ready,empty,checks,allow,v,busy,slot,localEq⟩ :=
    starting (ParkedDriver.reachable i left) em yes
  rw [← localEq] at runEq turn continuous
  rw [← rest] at turn continuous
  have raw : Explicit (P := Session.Receipt) (.command c y) := by
    cases c with
    | edit t => cases t <;> exact explicit
    | _ => exact explicit
  refine ⟨left,c,y,cap,right,label,split,ready,empty,allow,v,raw,busy,slot,runEq,turn,continuous,?_⟩
  intro l h eq
  let live := step (ParkedDriver.run init left) (.direct c y cap)
  have sound : Sound i live := ParkedDriver.preserve (ParkedDriver.reachable i left) _
  have align : word live right = word live l ++ word (ParkedDriver.run live l) h := by
    rw [eq]; exact (append live l h).2.2
  have kept := continuous.2.1 _ _ align
  rw [(projection sound l).2.2.1] at kept
  have on : Sound i (ParkedDriver.run live l) := by
    have later := ParkedDriver.reachable i (left ++ .direct c y cap :: l)
    unfold ParkedDriver.run at later
    rw [List.foldl_append,List.foldl_cons] at later
    exact later
  exact ⟨on.2 kept.1,kept⟩

-- Only premise: a settlement verdict at this raw action. Neither its kind,
-- the accepted key, an issuing position nor a schedule guard is supplied.
@[coder_level 3] theorem settled (i : Nat) (pre tail : List Action) (a : Action)
    (hit : verdict (ParkedDriver.run (ParkedDriver.start i) pre) a = some .settled) :
    let init := ParkedDriver.start i
    let t := ParkedDriver.run init pre
    let u := step t a
    ∃ r, a = .reply r ∧ t.phase = .busy ∧
      rows init (pre ++ a :: tail) = rows init pre ++ (a,some (.reply r),some .settled) :: rows u tail ∧
      u.driver.book.meter.bill = Accounting.record t.driver.book.meter.bill r.payload.call ∧
      IssueSource i pre (a :: tail) r.key ∧ LaunchSource i pre r := by
  intro init t u
  obtain ⟨r,eq,busy,event,accept,bill⟩ := paid hit
  refine ⟨r,eq,busy,?_,bill,provenance i pre (a :: tail) r accept⟩
  rw [(cut init pre tail a).1,event,hit]

-- A posted refusal (or inspection) preserves the full accounted book,
-- not necessarily the authority slot. It still occupies an event position.
@[coder_level 3] theorem rejected {v : Verdict} (hit : verdict s a = some v)
    (no : v ≠ .saved ∧ v ≠ .started ∧ v ≠ .sent ∧ v ≠ .settled ∧ v ≠ .parked) :
    (step s a).driver.book = s.driver.book ∧
    ∃ event, emitted s a = some event ∧ (Lifecycle.apply decode s.driver.book.localState event).1 = v := by
  cases h : (route s a).post with
  | none => rw [(silent h).2.2] at hit; contradiction
  | some b =>
    obtain ⟨book,event,val⟩ := forwarded h
    have eq := Option.some.inj (val.symm.trans hit)
    refine ⟨?_,_,event,eq⟩
    rw [book]
    generalize request b = p at eq ⊢
    obtain ⟨cap,t⟩ := p
    subst v
    cases t with
    | command c x => exact AccountedGoal.rejected _ _ _ _ ⟨no.2.1,no.1⟩
    | reply r =>
      have miss := mt (decision decode s.driver.book.localState r).1.mpr no.2.2.2.1
      simp [advance,authorize,Lifecycle.next,Lifecycle.apply,receive,impact,miss,Lifetime.step]
    | _ =>
      simp [result,authorize,Lifecycle.apply,send,park] at no
      simp [advance,authorize,Lifecycle.next,Lifecycle.apply,send,park,impact,Lifetime.step]
      repeat first | rfl | split | solve | grind

-- ParkedDriver.authorized already derives the lease corridor through
-- Goal.crossing and one-use retirement. Attach it to this very row, even
-- if a delayed command returns ended or saveFailed rather than saved.
@[coder_level 3] theorem stop_row (i : Nat) (pre tail : List Action) (o : Option BusyGoal.Verb)
    (x : Checks) (v : Verdict)
    (hit : verdict (ParkedDriver.run (ParkedDriver.start i) pre) (.deliver o x) = some v) :
    let init := ParkedDriver.start i
    let t := ParkedDriver.run init pre
    let a := Action.deliver o x
    let u := step t a
    ∃ left verb gap limited mid wait rest p,
      pre = (((left ++ .interrupt verb :: gap) ++ .park limited :: mid) ++ .release :: wait) ++
        .acquire .current :: rest ∧
      Goal.capture (ParkedDriver.run init left).driver verb = some p ∧
      o = some verb ∧ GuardedBusy.agrees p.intent t.driver.book.localState ∧
      v = result t.driver.book (Goal.commandFor verb x) ∧
      rows init (pre ++ a :: tail) = rows init pre ++
        (a,some (authorize t.driver.book.meter (Goal.commandFor verb x)),some v) :: rows u tail ∧
      u.driver.slot = none ∧ u.driver.book.meter.bill = t.driver.book.meter.bill ∧
      ∀ later other lock y, Goal.dispatch (ParkedDriver.run u later).driver p other lock y = none := by
  intro init t a u
  cases h : (route t a).post with
  | none => rw [(silent h).2.2] at hit; contradiction
  | some b =>
    obtain ⟨l,verb,g,bound,m,w,r,p,eq,_,_,seen,_,_,_,_,_,_,_,operand,input,agree,_,_,_,_,gone,_,bill,once⟩ :=
      ParkedDriver.authorized i pre o x b h
    subst b
    obtain ⟨_,event,val⟩ := forwarded h
    refine ⟨l,verb,g,bound,m,w,r,p,eq,seen,operand,agree,Option.some.inj (hit.symm.trans val),?_,gone,bill,once⟩
    rw [(cut init pre tail a).1,event,hit]; rfl

namespace Witness
open ParkedDriver.Controls (live waiting unlocked create pause)

@[coder_level 1] def opening : List Action := [.acquire .current,create true]
@[coder_level 1] def answer : Reply Session.Receipt := ⟨⟨7,1,1,1⟩,DelayedReplay.receipt true⟩
@[coder_level 1] def noise : List Action :=
  [.direct .resume {} none,.issue false none,.issue true none,.issue true none,
   .reply {answer with key := {answer.key with owner := 8}},.interrupt .pause,
   .issue true none,.park false]

-- The raw foreground rule is strictly stronger than permits: an active,
-- nonpending resume would start another run if sent to the kernel.
@[coder_level 3] theorem contrast :
    let e : Local := .command .resume {}
    let a := Action.direct .resume {} none
    ObjectiveAudit.permits live.driver.book.localState e ∧
    (ObjectiveAudit.attempt decode live.driver.book.localState e).1 = .started ∧
    step live a = live ∧ rows live [a] = [(a,none,none)] ∧ word live [a] = [] ∧
    (rows live noise).map (·.2.2) =
      [none,some .denied,some .sent,some .busy,some .stale,none,none,none] ∧
    ParkedDriver.run live noise = waiting := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- Same raw issue submitted three times with the same argument. The
-- pending retry and the attempt after interrupt cannot be the source.
@[coder_level 3] theorem positive (tail : List Action) :
    let pre := opening ++ noise
    let t := ParkedDriver.run (ParkedDriver.start 7) pre
    let a := Action.reply answer
    verdict t a = some .settled ∧ (step t a).driver.book.meter.bill.calls = 1 ∧
    IssueSource 7 pre (a :: tail) answer.key ∧ LaunchSource 7 pre answer := by
  intro pre t a
  have eq : t = waiting := by
    unfold t pre ParkedDriver.run
    rw [List.foldl_append]
    exact contrast.2.2.2.2.2.2
  have hit : verdict t a = some .settled := by rw [eq]; rfl
  obtain ⟨r,raw,_,_,_,issue,launch⟩ := DriverPrefix.settled 7 pre tail a hit
  change Action.reply answer = .reply r at raw
  cases raw
  exact ⟨hit,by rw [eq]; rfl,issue,launch⟩

-- A posted failure and an envelope mismatch both preserve the book,
-- but only one uses up the slot. Neither is a successful mutation.
@[coder_level 3] theorem refusal :
    let ready := step unlocked (.acquire .current)
    let fail := Action.deliver (some .pause) {persist := false}
    let wrong := Action.deliver (some .clear) {}
    let ended := ParkedDriver.Controls.settled
    ended.phase = .busy ∧ active ended.driver.book.localState = false ∧
    verdict ended pause = none ∧ step ended pause = ended ∧
    verdict ready wrong = none ∧ (step ready wrong).driver = ready.driver ∧
    ready.driver.slot ≠ none ∧ (step ready wrong).mail = none ∧
    verdict ready fail = some .saveFailed ∧ (step ready fail).driver.book = ready.driver.book ∧
    (step ready fail).driver.slot = none ∧ verdict ready pause = some .saved := by
  intro ready fail wrong ended
  have slot : ready.driver.slot ≠ none := by
    change some Goal.Controls.seen ≠ none
    exact Option.some_ne_none _
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,slot,rfl,rfl,rfl,rfl,rfl⟩

end Witness
end Coder.System.DriverPrefix
