import Coder.System.OwnerMachine

/-! Local ownership effects. A rejected attempt stutters globally. A processed
command still participates in the accounted goal even if its verdict leaves
that component unchanged. A branch installs history under a different owner. -/
namespace Coder.System.OwnerFrames
open Ownership

@[coder_level 0] inductive Field where
  | binding | checkpoint | epoch | policy | life | retired | ordinary | bill | journal
  | question | refusals | channel
  deriving DecidableEq

@[coder_level 1] def Same (s t : State) : Field → Prop
  | .binding => s.selection.binding = t.selection.binding
  | .checkpoint => s.selection.checkpoint = t.selection.checkpoint
  | .epoch => s.selection.epoch = t.selection.epoch
  | .policy => s.selection.policy = t.selection.policy
  | .life => s.goal.localState = t.goal.localState
  | .retired => s.goal.meter.retired = t.goal.meter.retired
  | .ordinary => s.goal.meter.ordinary = t.goal.meter.ordinary
  | .bill => s.goal.meter.bill = t.goal.meter.bill
  | .journal => s.journal = t.journal
  | .question => s.outstanding.map Open.question = t.outstanding.map Open.question
  | .refusals => s.outstanding.map Open.refused = t.outstanding.map Open.refused
  | .channel => s.outstanding.map Open.channel = t.outstanding.map Open.channel

@[coder_level 1] def writes : Action → List Field
  | .edit i => match i.cmd with
    | .inspect => []
    | .clear | .replace .. => [.life,.retired]
    | _ => [.life]
  | .rotate _ => [.epoch,.policy]
  | .reserve .. => [.life,.question,.refusals,.channel]
  | .send _ => [.channel]
  | .response _ .declined => [.refusals,.channel]
  | .response .. => [.channel]
  | .settle => [.life,.bill,.journal,.question,.refusals,.channel]
  | .branch .. => [.binding,.checkpoint,.epoch,.policy,.life,.retired]

@[coder_level 1] def footprint (e : Action × Bool) := if e.2 then writes e.1 else []

variable {s t : State} {a : Action} {sel : Selection} {e : Action × Bool}

@[coder_level 2] theorem stutter (step : (machine sel).step s (a,false) t) :
    attempt s a = none ∧ t = s := by
  obtain ⟨h,rfl⟩ := step
  change false = (attempt s a).isSome at h
  cases eq : attempt s a <;> simp_all [next]

@[coder_level 2] theorem processed (step : (machine sel).step s (a,true) t) :
    attempt s a = some t := by
  obtain ⟨h,rfl⟩ := step
  change true = (attempt s a).isSome at h
  cases eq : attempt s a <;> simp_all [next]

-- Captures the only dynamic command check. None of the other command
-- checks is supplied by a scope sample or inferred from the journal.
@[coder_level 2] def checks (s : State) (i : Intent) : Lifecycle.Checks :=
  {i.checks with admission := i.checks.admission && AccountedGoal.allowed s.goal.meter i.cap}

@[coder_level 3] theorem edit (s : State) (i : Intent) :
    let t := next s (.edit i)
    attempt s (.edit i) = some t ∧
    AccountedGoal.result s.goal (intent i) = (Lifecycle.command s.goal.localState i.cmd (checks s i)).1 ∧
    t.goal.localState = (Lifecycle.command s.goal.localState i.cmd (checks s i)).2 ∧
    t.goal.localState.pending = s.goal.localState.pending :=
  ⟨rfl,rfl,rfl,pending_command ..⟩

@[coder_level 3] theorem editFrame (s : State) (i : Intent) (f : Field) (out : f ∉ writes (.edit i)) :
    Same s (command s i) f := by
  cases f <;> first | rfl | skip
  all_goals
    rcases i with ⟨cap,cmd,x⟩
    cases cmd <;> simp [writes] at out
    all_goals simp only [Same,command,AccountedGoal.advance,AccountedGoal.authorize,intent,
      AccountedGoal.impact,Lifecycle.next,Lifecycle.apply]
    all_goals repeat first | rfl | split | simp only [Lifecycle.command,Lifecycle.inFlight]

@[coder_level 3] theorem outside (hit : attempt s a = some t) (f : Field) (out : f ∉ writes a) :
    Same s t f := by
  cases a with
  | edit i => cases hit; exact editFrame s i f out
  | rotate => cases hit; cases f <;> first | rfl | simp [writes] at out
  | reserve cap q =>
    simp only [attempt,issue] at hit
    split at hit <;> cases hit
    cases f <;> first | rfl | simp [writes] at out
  | send x =>
    obtain ⟨p,h,_,_,_,rfl⟩ := launched hit
    cases f <;> first | rfl | simp [Same,h,writes] at *
  | response x o =>
    obtain ⟨p,q,h,_,upd,rfl⟩ := observed hit
    cases o <;> simp [update] at upd
    all_goals first | subst q | obtain ⟨_,rfl⟩ := upd
    all_goals cases f <;> first | rfl | simp [Same,h,writes] at *
  | settle =>
    simp only [attempt,post] at hit
    cases slot : s.outstanding with
    | none => simp [slot] at hit
    | some p =>
      cases ch : p.channel <;> simp [slot,ch] at hit
      subst t
      cases f <;> first | rfl | simp [writes] at out
      all_goals simp only [Same,AccountedGoal.advance,AccountedGoal.authorize,entry,AccountedGoal.impact]
      all_goals split <;> rfl
  | branch b g =>
    simp [attempt,install] at hit
    obtain ⟨⟨idle,_⟩,rfl⟩ := hit
    cases f <;> first | rfl | simp [Same,inheritBook,idle,writes] at *

@[coder_level 3] theorem frame (step : (machine sel).step s e t) (f : Field) (out : f ∉ footprint e) :
    Same s t f := by
  rcases e with ⟨a,_|_⟩
  · rw [(stutter step).2]; cases f <;> rfl
  · exact outside (processed step) f out

@[coder_level 1] def due (s : State) : Option Answer := do
  let p ← s.outstanding
  match p.channel with
  | .due r => some r
  | _ => none

@[coder_level 1] inductive Effect where
  | idle
  | advance (p : AccountedGoal.Proposal)
  | install (b : Binding) (generation : Nat)

@[coder_level 2] def effect (s : State) : Action × Bool → Effect
  | (.edit i,true) => .advance (intent i)
  | (.reserve cap _,true) => .advance (propose cap)
  | (.settle,true) => match due s with
    | some r => .advance (entry r)
    | none => .idle
  | (.branch b g,true) => .install b g
  | _ => .idle

@[coder_level 3] def Simulates (s t : State) : Effect → Prop
  | .idle => t.goal = s.goal
  | .advance p => t.selection = s.selection ∧ t.goal = AccountedGoal.advance s.goal p ∧
      (AccountedGoal.system s.selection.binding.root.record).step s.goal
        (p,AccountedGoal.result s.goal p) t.goal
  | .install b g => s.outstanding = none ∧ Separate s.selection.binding b ∧
      t.selection = ⟨b,g,0,none⟩ ∧ t.goal = Fork.branch b.root.record s.goal ∧
      t.journal = s.journal ∧ t.outstanding = none

@[coder_level 3] theorem payment (hit : attempt s .settle = some t) :
    ∃ r, due s = some r ∧ t.goal = AccountedGoal.advance s.goal (entry r) ∧
      t.selection = s.selection ∧ t.journal = s.journal ++ [r] ∧ t.outstanding = none := by
  cases slot : s.outstanding with
  | none => simp [attempt,post,slot] at hit
  | some p =>
    cases ch : p.channel <;> simp [attempt,post,slot,ch] at hit
    subst t
    exact ⟨_,by simp [due,slot,ch],rfl,rfl,rfl,rfl⟩

@[coder_level 3] theorem simulate (step : (machine sel).step s e t) :
    Simulates s t (effect s e) := by
  rcases e with ⟨a,_|_⟩
  · rw [(stutter step).2]; cases a <;> rfl
  have hit := processed step
  cases a with
  | edit => cases hit; exact ⟨rfl,rfl,rfl,rfl⟩
  | rotate => cases hit; rfl
  | reserve =>
    simp only [attempt,issue] at hit
    split at hit <;> cases hit
    exact ⟨rfl,rfl,rfl,rfl⟩
  | send => obtain ⟨_,_,_,_,_,rfl⟩ := launched hit; rfl
  | response => obtain ⟨_,_,_,_,_,rfl⟩ := observed hit; rfl
  | settle =>
    obtain ⟨r,has,paid,same,_⟩ := payment hit
    simp only [effect,has]
    exact ⟨same,paid,rfl,paid⟩
  | branch =>
    simp [attempt,install] at hit
    obtain ⟨⟨idle,sep⟩,rfl⟩ := hit
    exact ⟨idle,sep,rfl,rfl,rfl,rfl⟩

-- Operational reads are projections, not entire resources. For example,
-- launch checks the length of refusals but need not read their contents.
@[coder_level 1] def launchKey (s : State) : Option (Question × Nat) := do
  let p ← s.outstanding
  match p.channel with
  | .ready => some (p.question,p.refused.length)
  | _ => none

@[coder_level 1] def waitingFor (s : State) : Option Exchange := do
  let p ← s.outstanding
  match p.channel with
  | .waiting x => some x
  | _ => none

@[coder_level 1] def ReplyReads (s t : State) : Outcome → Prop
  | .declined => Same s t .refusals
  | .unknown => True
  | .paid r => (r.stamp ∈ s.journal.map Answer.stamp ↔ r.stamp ∈ t.journal.map Answer.stamp)

-- Separation does not inspect lease or load coordinates.
@[coder_level 0] def origin (s : State) :=
  let b := s.selection.binding
  (b.workspace,b.root,b.descriptor,b.conversation)

@[coder_level 1] theorem separate (b : Binding) (eq : origin s = origin t) :
    Separate s.selection.binding b ↔ Separate t.selection.binding b := by
  simp [origin] at eq
  simp [Separate,eq.1,eq.2.1,eq.2.2.1,eq.2.2.2]

@[coder_level 2] def Reads (s t : State) : Action → Prop
  | .edit i => s.goal.localState = t.goal.localState ∧ checks s i = checks t i ∧
      match i.cmd with
      | .clear | .replace .. => Same s t .retired
      | _ => True
  | .rotate _ => Same s t .epoch
  | .reserve cap _ => s.outstanding.isNone = t.outstanding.isNone ∧
      authority s.selection = authority t.selection ∧
      s.selection.binding.root.record = t.selection.binding.root.record ∧
      s.goal.localState = t.goal.localState ∧
      AccountedGoal.allowed s.goal.meter cap = AccountedGoal.allowed t.goal.meter cap ∧
      s.journal.length = t.journal.length
  | .send _ => authority s.selection = authority t.selection ∧ launchKey s = launchKey t
  | .response _ o => waitingFor s = waitingFor t ∧ ReplyReads s t o
  | .settle => due s = due t ∧ Same s t .life ∧ Same s t .bill ∧ Same s t .journal
  | .branch _ _ => s.outstanding.isNone = t.outstanding.isNone ∧
      origin s = origin t ∧
      Lifecycle.used s.goal.localState = Lifecycle.used t.goal.localState ∧ Same s t .retired

@[coder_level 1] def Matches (a : Action) : Option State → Option State → Prop
  | none,none => True
  | some u,some v => ∀ f ∈ writes a, Same u v f
  | _,_ => False

@[coder_level 3] theorem sendReplay (x : Exchange) (h : Reads s t (.send x)) :
    Matches (.send x) (launch s x) (launch t x) := by
  obtain ⟨auth,key⟩ := h
  cases hs : s.outstanding <;> cases ht : t.outstanding
  case some.some p q =>
    cases l : p.channel <;> cases r : q.channel <;>
      simp [launchKey,hs,ht,l,r] at key <;> simp [launch,hs,ht,l,r] <;> try trivial
    obtain ⟨req,num⟩ := key
    rw [auth,req,num]; split <;> simp [Matches,writes,Same]
  case none.some q =>
    cases r : q.channel <;> simp [launchKey,hs,ht,r] at key <;> simp [launch,hs,ht,r,Matches]
  case some.none p =>
    cases l : p.channel <;> simp [launchKey,hs,ht,l] at key <;> simp [launch,hs,ht,l,Matches]
  case none.none => simp [launch,hs,ht,Matches]

@[coder_level 3] theorem responseReplay (x : Exchange) (o : Outcome) (h : Reads s t (.response x o)) :
    Matches (.response x o) (observe s x o) (observe t x o) := by
  obtain ⟨key,read⟩ := h
  cases hs : s.outstanding <;> cases ht : t.outstanding
  case some.some p q =>
    cases l : p.channel <;> cases r : q.channel <;>
      simp [waitingFor,hs,ht,l,r] at key <;> simp [observe,hs,ht,l,r] <;> try trivial
    subst_vars
    split
    · cases o with
      | declined =>
        simp [ReplyReads,Same,hs,ht] at read
        simp [update,Matches,writes,Same,read]
      | unknown => simp [update,Matches,writes,Same]
      | paid ans =>
        simp only [ReplyReads] at read
        simp only [update,read]; split <;> simp [Matches,writes,Same]
    · trivial
  case none.some q =>
    cases r : q.channel <;> simp [waitingFor,hs,ht,r] at key <;> simp [observe,hs,ht,r,Matches]
  case some.none p =>
    cases l : p.channel <;> simp [waitingFor,hs,ht,l] at key <;> simp [observe,hs,ht,l,Matches]
  case none.none => simp [observe,hs,ht,Matches]

@[coder_level 3] theorem settleReplay (h : Reads s t .settle) :
    Matches .settle (post s) (post t) := by
  have shape (u : State) : post u = (due u).map (fun r => {u with
      goal := AccountedGoal.advance u.goal (entry r)
      journal := u.journal ++ [r]
      outstanding := none}) := by
    cases slot : u.outstanding with
    | none => simp [post,due,slot]
    | some p => cases c : p.channel <;> simp [post,due,slot,c]
  simp only [Reads,Same] at h
  obtain ⟨eq,life,bill,log⟩ := h
  rw [shape,shape,eq]
  cases due t with
  | none => trivial
  | some r =>
    simp only [Option.map_some,Matches,writes,List.forall_mem_cons,List.not_mem_nil,
      Same,AccountedGoal.advance,AccountedGoal.authorize,entry,AccountedGoal.impact,life,log]
    split <;> simp [Lifetime.step,bill]

@[coder_level 3] theorem editReplay (i : Intent) (h : Reads s t (.edit i)) :
    Matches (.edit i) (some (command s i)) (some (command t i)) := by
  obtain ⟨life,checked,ret⟩ := h
  have auth : AccountedGoal.authorize s.goal.meter (intent i) =
      Lifecycle.Event.command i.cmd (checks t i) := by rw [← checked]; rfl
  have auth' : AccountedGoal.authorize t.goal.meter (intent i) =
      Lifecycle.Event.command i.cmd (checks t i) := rfl
  simp only [Matches,command,AccountedGoal.advance,auth,auth',life]
  cases e : i.cmd <;> simp [writes,e,Same,AccountedGoal.impact] at ret ⊢
  all_goals split <;> simp [Lifetime.step,ret]

@[coder_level 3] theorem replay (h : Reads s t a) :
    Matches a (attempt s a) (attempt t a) := by
  cases a with
  | edit i => exact editReplay i h
  | rotate policy =>
    change s.selection.epoch = t.selection.epoch at h
    simp [attempt,change,rotate,Matches,writes,Same,h]
  | reserve cap q =>
    obtain ⟨empty,auth,owner,life,allow,len⟩ := h
    simp only [attempt,issue,propose,AccountedGoal.result,AccountedGoal.advance,
      AccountedGoal.authorize,empty,auth,owner,life,allow,len]
    split <;> rename_i test <;> simp only [test,ite_true] <;> simp [Matches,writes,Same]
  | send x => exact sendReplay x h
  | response x o => exact responseReplay x o h
  | settle => exact settleReplay h
  | branch b g =>
    simp only [Reads,Same] at h
    obtain ⟨empty,apart,used,ret⟩ := h
    simp only [attempt,install,empty,separate b apart]
    split <;> simp [Matches,writes,Same,inheritBook,Fork.branch,Lifetime.step,used,ret]

-- This is equality of the observed Boolean even for rejected attempts.
-- Their successor is the caller's own unchanged state, not a common state.
@[coder_level 3] theorem replayStep (step : (machine sel).step s e t) {v : State}
    (h : Reads s v e.1) :
    (machine sel).step v e (next v e.1) ∧
    ∀ f ∈ footprint e, Same t (next v e.1) f := by
  have eq := replay h
  rcases e with ⟨a,_|_⟩
  · rw [(stutter step).1] at eq
    cases x : attempt v a <;> rw [x] at eq
    · exact ⟨⟨by change false = (attempt v a).isSome; rw [x]; rfl,rfl⟩,by simp [footprint]⟩
    · contradiction
  · rw [processed step] at eq
    cases x : attempt v a <;> rw [x] at eq
    · contradiction
    · refine ⟨⟨by change true = (attempt v a).isSome; rw [x]; rfl,rfl⟩,?_⟩
      simp only [next,x,Option.getD_some]; exact eq

-- Permissions have their own support, not necessarily the operational
-- reads. The edit implication holds for *every* state by admission.
@[coder_level 1] def slotView (s : State) :=
  s.outstanding.map fun p => (p.channel,p.question,p.refused.length)

@[coder_level 2] def PermitReads (s t : State) : Action → Prop
  | .edit _ | .rotate _ => True
  | .reserve cap _ => s.outstanding.isNone = t.outstanding.isNone ∧
      authority s.selection = authority t.selection ∧
      AccountedGoal.allowed s.goal.meter cap = AccountedGoal.allowed t.goal.meter cap ∧
      Lifecycle.key s.goal.localState = Lifecycle.key t.goal.localState
  | .send _ => authority s.selection = authority t.selection ∧ slotView s = slotView t ∧
      Lifecycle.key s.goal.localState = Lifecycle.key t.goal.localState
  | .response .. => slotView s = slotView t
  | .settle => slotView s = slotView t ∧
      s.journal.map Answer.stamp = t.journal.map Answer.stamp ∧
      Lifecycle.key s.goal.localState = Lifecycle.key t.goal.localState
  | .branch .. => s.outstanding.isNone = t.outstanding.isNone ∧ origin s = origin t

@[coder_level 1] theorem vacant (eq : s.outstanding.isNone = t.outstanding.isNone) :
    s.outstanding = none ↔ t.outstanding = none := by
  rw [← Option.isNone_iff_eq_none,← Option.isNone_iff_eq_none,eq]

@[coder_level 2] theorem sendPermission (x : Exchange) (h : PermitReads s t (.send x)) :
    Permit s (.send x) ↔ Permit t (.send x) := by
  obtain ⟨auth,view,key⟩ := h
  by_cases on : authority t.selection = some x.request.grant
  · obtain ⟨sb,se⟩ := authorized (auth.trans on)
    obtain ⟨tb,te⟩ := authorized on
    have bind : Bound s x.request ↔ Bound t x.request := by
      simp only [Bound,auth,key,sb.symm.trans tb,se.symm.trans te]
    cases l : s.outstanding <;> cases r : t.outstanding <;> simp [slotView,l,r] at view
    · simp [Permit,l,r]
    · obtain ⟨ch,q,len⟩ := view
      simp [Permit,l,r,auth,Current,ch,q,len,bind]
  · simp [Permit,auth,on]

@[coder_level 3] theorem permission (h : PermitReads s t a) : Permit s a ↔ Permit t a := by
  cases a with
  | edit i =>
    have free (u : State) : Permit u (.edit i) := fun ok => AccountedGoal.admission _ (intent i) (.inl ok)
    exact iff_of_true (free s) (free t)
  | rotate => rfl
  | reserve cap q =>
    obtain ⟨empty,auth,funds,key⟩ := h
    simp only [Lifecycle.key,Lifecycle.Key.mk.injEq] at key
    obtain ⟨owner,rev,run,num⟩ := key
    simp only [Permit,vacant empty,auth,funds,owner,rev,run,num]
  | send x => exact sendPermission x h
  | response x o =>
    cases l : s.outstanding <;> cases r : t.outstanding <;> simp [PermitReads,slotView,l,r] at h
    · simp [Permit,l,r]
    · obtain ⟨ch,q,len⟩ := h; simp [Permit,l,r,Current,ch,q,len]
  | settle =>
    obtain ⟨view,stamps,key⟩ := h
    cases l : s.outstanding <;> cases r : t.outstanding <;> simp [slotView,l,r] at view
    · simp [Permit,l,r]
    · obtain ⟨ch,q,len⟩ := view; simp [Permit,l,r,Current,ch,q,len,stamps,key]
  | branch b g => simp only [Permit,vacant h.1,separate b h.2]

-- Exact projections, including silent actions and unsuccessful proposals.
-- These are local observations of a labeled step, not new transitions.
@[coder_level 1] def selected (s : State) : Action × Bool → Selection
  | (.rotate policy,true) => rotate s.selection policy
  | (.branch b g,true) => ⟨b,g,0,none⟩
  | _ => s.selection

@[coder_level 2] def slotAfter (s : State) : Action × Bool → Option Open
  | (.reserve _ q,true) => some {question := q}
  | (.send x,true) => s.outstanding.map fun p => {p with channel := .waiting x}
  | (.response x o,true) => s.outstanding.bind fun p => update s p x o
  | (.settle,true) => none
  | _ => s.outstanding

@[coder_level 1] def debit (s : State) : Action × Bool → Option Answer
  | (.settle,true) => due s
  | _ => none

@[coder_level 3] theorem components (step : (machine sel).step s e t) :
    t.selection = selected s e ∧ t.outstanding = slotAfter s e ∧
    t.journal = s.journal ++ (debit s e).toList := by
  rcases e with ⟨a,_|_⟩
  · rw [(stutter step).2]; cases a <;> simp [selected,slotAfter,debit]
  have hit := processed step
  cases a with
  | edit | rotate => cases hit; exact ⟨rfl,rfl,(List.append_nil _).symm⟩
  | reserve =>
    simp only [attempt,issue] at hit
    split at hit <;> cases hit
    exact ⟨rfl,rfl,(List.append_nil _).symm⟩
  | send =>
    obtain ⟨_,slot,_,_,_,rfl⟩ := launched hit
    exact ⟨rfl,by simp [slotAfter,slot],(List.append_nil _).symm⟩
  | response =>
    obtain ⟨_,_,slot,_,upd,rfl⟩ := observed hit
    exact ⟨rfl,by simp [slotAfter,slot,upd],(List.append_nil _).symm⟩
  | settle =>
    obtain ⟨r,has,_,same,log,empty⟩ := payment hit
    exact ⟨same,empty,by simp [debit,has,log]⟩
  | branch =>
    simp [attempt,install] at hit
    obtain ⟨⟨idle,_⟩,rfl⟩ := hit
    exact ⟨rfl,idle.symm,(List.append_nil _).symm⟩

@[coder_level 2] theorem grant (step : (machine sel).step s e t) :
    authority t.selection = match e with
      | (.rotate policy,true) => policy.map fun v => ⟨s.selection.binding,s.selection.epoch+1,v.1,v.2⟩
      | (.branch ..,true) => none
      | _ => authority s.selection := by
  rw [(components step).1]
  rcases e with ⟨a,_|_⟩ <;> cases a <;> rfl

-- A successful switch changes owner. It is neither a stuttering goal nor
-- a disguised command, even when the old goal happened to be absent.
@[coder_level 3] theorem distinct (ok : Coherent s) {b : Binding} {g : Nat}
    (step : (machine sel).step s (.branch b g,true) t) :
    t.goal ≠ s.goal ∧ ∀ p, t.goal ≠ AccountedGoal.advance s.goal p := by
  obtain ⟨_,apart,_,installed,_⟩ := simulate step
  have different : t.goal.localState.owner ≠ s.selection.binding.root.record := by
    rw [installed]; exact Ne.symm apart.2.2.1
  constructor
  · intro eq; rw [eq] at different; exact different ok.1.1.1
  · intro p eq; rw [eq] at different; exact different (AccountedGoal.preserve ok.1 p).1.1

-- Refine participation to the exact component verdict. Only the paid
-- case needs coherence to rule out a stale lifecycle reply.
@[coder_level 3] theorem dispatched {cap : Option Nat} {q : Question}
    (step : (machine sel).step s (.reserve cap q,true) t) :
    (AccountedGoal.system s.selection.binding.root.record).step s.goal (propose cap,.sent) t.goal := by
  have hit := processed step
  simp only [attempt,issue] at hit
  split at hit <;> cases hit
  rename_i test
  simp only [Bool.and_eq_true,beq_iff_eq] at test
  exact ⟨test.1.1.1.2,rfl⟩

@[coder_level 3] theorem settled (ok : Coherent s) (step : (machine sel).step s (.settle,true) t) :
    ∃ r, debit s (.settle,true) = some r ∧ t.journal = s.journal ++ [r] ∧
      (AccountedGoal.system s.selection.binding.root.record).step s.goal (entry r,.settled) t.goal ∧
      AccountedGoal.impact s.goal.localState (AccountedGoal.authorize s.goal.meter (entry r)) =
        .goal r.payload := by
  obtain ⟨p,r,slot,ch,_,_,key⟩ := (accepted ok (processed step)).1
  have busy := (linked ok slot).2.1
  have has : due s = some r := by simp [due,slot,ch]
  obtain ⟨r',same,advance,_,log,_⟩ := payment (processed step)
  rw [has] at same; cases same
  refine ⟨r,has,log,⟨?_,advance⟩,?_⟩
  · simp [AccountedGoal.result,entry,AccountedGoal.authorize,Lifecycle.apply,Lifecycle.receive,busy,key]
  · simp [AccountedGoal.impact,AccountedGoal.authorize,entry,busy,key]

-- An independent permission test does not check the offered answer.
-- In a coherent waiting slot the actual guard still rejects substitution
-- and reuse of a booked stamp. Even malformed proposals are observable.
@[coder_level 3] theorem paidGate (ok : Coherent s) {p : Open} {x : Exchange}
    (slot : s.outstanding = some p) (wait : p.channel = .waiting x) (r : Answer) :
    let act := Action.response x (.paid r)
    Permit s act ∧ ((attempt s act).isSome = true ↔
      r.source = x ∧ r.stamp ∉ s.journal.map Answer.stamp) ∧
    (r.source ≠ x ∨ r.stamp ∈ s.journal.map Answer.stamp → next s act = s) := by
  intro act
  have cur := (linked ok slot).2.2.2.2.2
  rw [wait] at cur
  refine ⟨⟨p,slot,wait,cur⟩,?_,?_⟩
  · simp [act,attempt,observe,slot,wait,update]
    split <;> simp_all
  · rintro (bad|old)
    · simp [next,act,attempt,observe,slot,wait,update,bad]
    · simp [next,act,attempt,observe,slot,wait,update,old]

end Coder.System.OwnerFrames
