import Coder.System.HandoffOpen
import Coder.System.PermissionHistory

/-! One ordinary text submission on a newly installed external connection.
No intervening model selection. Text atoms have a fixed normalized form.
Explicit recall denotes a user-selected earlier draft carried to this editor,
not a query from the external agent. No return-to-native transition here. -/
namespace Coder.System.HandoffPrompt
open HandoffOpen (Attempt Live)
open PermissionLoop (Event State Route Packet)

@[coder_level 0] inductive Origin where
  | draft | queued | shell | context | followup
  deriving DecidableEq

@[coder_level 0] inductive Form where
  | ordinary | blank | bang | slash
  deriving DecidableEq

@[coder_level 1] inductive Draft where
  | typed (text : Nat)
  | recalled (position : Nat)

@[coder_level 1] def resolve (native : List Nat) : Draft → Option Nat
  | .typed t => some t
  | .recalled i => native[i]?

-- Only normalized, successfully decoded model updates pending at prepare;
-- the next poll after this list is empty. No idle permission traffic here.
@[coder_level 1] structure Update where
  session : Nat
  models : List Nat
  current : Option Nat

@[coder_level 1] def applyUpdate (p : Live) (u : Update) : Live :=
  if u.session = p.session then {p with offered := u.models,current := u.current} else p

@[coder_level 1] theorem retained (p : Live) (xs : List Update) :
    (xs.foldl applyUpdate p).session = p.session := by
  induction xs generalizing p with
  | nil => rfl
  | cons u xs ih => rw [List.foldl_cons,ih]; unfold applyUpdate; split <;> rfl

@[coder_level 2] structure Input where
  form : Nat → Form
  enter : Bool
  busy : Bool
  origin : Origin
  drops : List Nat
  picking : Bool
  revision : Nat
  cap : Option Nat
  pending : List Update

@[coder_level 1] def ordinary (x : Input) (t : Nat) : Bool :=
  decide (x.enter = true ∧ x.busy = false ∧ x.origin = .draft ∧ x.drops = [] ∧
    x.picking = false ∧ x.form t = .ordinary)

-- No new session is selected by model name. Start with the peer reply
-- already checked by HandoffOpen and apply only updates for that session.
@[coder_level 2] def prepared (a : Attempt) (model : Nat) (xs : List Update) : Bool :=
  match a.opening with
  | .reply p => decide (xs.length < 128) && HandoffOpen.agrees model (xs.foldl applyUpdate p)
  | _ => false

@[coder_level 1] inductive Verdict where
  | editor | stale | capped | disconnected | prompt (model session text : Nat)
  deriving DecidableEq

-- Cases outside the ordinary editor slice are not delegated as ordinary
-- prompts. This does not assign semantics to commands such as /usage.
@[coder_level 3] def judge (a : Attempt) (r : Route) (x : Input) : Option Nat → Verdict
  | none => .editor
  | some t =>
    if !ordinary x t then .editor
    else if a.row.1.2 ≠ x.revision then .stale
    else if x.cap.isSome then .capped
    else if !prepared a r.model x.pending then .disconnected
    else .prompt r.model r.session t

-- Independent statement of all the ordinary-input and preparation guards.
@[coder_level 3] def Authorized (a : Attempt) (x : Input) (sid t : Nat) : Prop :=
  HandoffOpen.Ready a sid ∧ a.row.1.2 = a.after.revision ∧ a.row.2 ∈ a.after.models ∧
  x.enter = true ∧ x.busy = false ∧ x.origin = .draft ∧ x.drops = [] ∧
  x.picking = false ∧ x.form t = .ordinary ∧ a.row.1.2 = x.revision ∧ x.cap = none ∧
  x.pending.length < 128 ∧ ∃ p, a.opening = .reply p ∧ p.session = sid ∧
    (x.pending.foldl applyUpdate p).session = sid ∧
    a.row.2 ∈ (x.pending.foldl applyUpdate p).offered ∧
    (x.pending.foldl applyUpdate p).current = some a.row.2

@[coder_level 1] def callback : Event → Bool
  | .prompt _ => false
  | _ => true

@[coder_level 3] structure Result where
  verdict : Verdict
  state : State

-- A guard refusal consumes no permission events. A prepare failure detaches
-- the selected agent. None denotes no installation or an invalid schedule,
-- not a rollback of exposure or an authorization to retry natively.
@[coder_level 3] def finish (r : Route) (s : State) (v : Verdict) (es : List Event) : Option Result :=
  match v with
  | .prompt _ _ t =>
    if es.all callback then (PermissionLoop.run r s (.prompt t :: es)).map (Result.mk v)
    else none
  | _ => if es.isEmpty then
      some ⟨v,if v = .disconnected then {s with phase := .offline} else s⟩ else none

@[coder_level 3] def run (a : Attempt) (n : List Nat) (x : Input) (d : Draft) (es : List Event) :=
  (HandoffOpen.access a n).bind fun (r,s) => finish r s (judge a r x (resolve n d)) es

variable {a : Attempt} {x : Input} {n : List Nat} {d : Draft} {es : List Event}
  {t sid model : Nat} {s : State} {r : Route}

@[coder_level 3] theorem guards (acc : HandoffOpen.access a n = some (r,s)) :
    judge a r x (resolve n d) = .prompt model sid t ↔
    model = a.row.2 ∧ sid = r.session ∧ resolve n d = some t ∧ Authorized a x sid t := by
  obtain ⟨hit,_,row,_⟩ := HandoffOpen.selected.mp acc
  obtain ⟨live,rev,mem⟩ := (HandoffOpen.installed a _).mp hit
  obtain ⟨_,p,peer,owner,_⟩ := (HandoffOpen.ready _ _).mp live
  cases txt : resolve n d with
  | none => simp [judge]
  | some u =>
    have ok : judge a r x (some u) = .prompt model sid t ↔
        r.model = model ∧ r.session = sid ∧ u = t ∧ ordinary x u = true ∧
        a.row.1.2 = x.revision ∧ x.cap = none ∧ prepared a r.model x.pending = true := by
      cases e : ordinary x u <;> by_cases eq : a.row.1.2 = x.revision <;>
        cases c : x.cap <;> cases b : prepared a r.model x.pending <;> simp [judge,e,eq,c,b]
    rw [ok,row]
    by_cases same : r.session = sid
    · subst sid
      by_cases same : u = t
      · subst u
        simp [Authorized,live,rev,mem,ordinary,prepared,peer,owner,retained,
          HandoffOpen.agrees,and_assoc] <;> grind
      · simp [same]
    · simp [same,Ne.symm same]

@[coder_level 3] theorem delegated :
    run a n x d es = some ⟨.prompt model sid t,s⟩ ↔
    model = a.row.2 ∧ resolve n d = some t ∧ Authorized a x sid t ∧
    es.all callback = true ∧ HandoffOpen.resume a n (.prompt t :: es) = some s := by
  cases acc : HandoffOpen.access a n with
  | none => simp [run,HandoffOpen.resume,acc]
  | some rs =>
    rcases rs with ⟨r,u⟩
    have h := guards (x := x) (d := d) (model := model) (sid := sid) (t := t) acc
    have id : Authorized a x sid t → sid = r.session := by
      intro good
      have hit := (HandoffOpen.installed a sid).mpr ⟨good.1,good.2.1,good.2.2.1⟩
      exact HandoffOpen.Outcome.installed.inj (hit.symm.trans (HandoffOpen.selected.mp acc).1)
    have iff : judge a r x (resolve n d) = .prompt model sid t ↔
        model = a.row.2 ∧ resolve n d = some t ∧ Authorized a x sid t := by
      rw [h]; exact ⟨fun a => ⟨a.1,a.2.2⟩,fun a => ⟨a.1,id a.2.2,a.2⟩⟩
    simp only [run,HandoffOpen.resume,acc,Option.bind_some]
    have group (A B C D E : Prop) : (A ∧ B ∧ C ∧ D ∧ E) ↔ (A ∧ B ∧ C) ∧ D ∧ E := by simp only [and_assoc]
    rw [group,← iff]
    cases v : judge a r x (resolve n d) with
    | prompt i j t' =>
      cases b : es.all callback <;> simp [finish,b,Option.map_eq_some_iff] <;> grind
    | _ => cases es <;> simp [finish]

-- After the single ordinary submission no other prompt is admitted, even
-- if a report is consumed and the loop returns to the ready phase.
@[coder_level 2] theorem unchanged {u : State} (only : es.all callback = true)
    (path : PermissionLoop.run r s es = some u) : u.picker = s.picker := by
  induction es generalizing s with
  | nil => cases path; rfl
  | cons e es ih =>
    simp only [List.all_cons,Bool.and_eq_true] at only
    obtain ⟨ev,rest⟩ := only
    cases step : PermissionLoop.next r s e with
    | none => simp [PermissionLoop.run,step] at path
    | some v =>
      rw [ih rest (s := v) (by simpa [PermissionLoop.run,step] using path)]
      cases e with
      | prompt => contradiction
      | _ =>
        simp only [PermissionLoop.next] at step
        repeat' split at step
        all_goals cases step <;> rfl

@[coder_level 3] theorem single (path : run a n x d es = some ⟨.prompt model sid t,s⟩) :
    s.picker.native = n ∧ s.picker.agent = some model ∧ s.picker.prompts = [t] ∧
      (HandoffOpen.run a).outcome = .installed sid ∧
      PermissionLoop.Valid (HandoffOpen.route a n sid) s := by
  obtain ⟨rfl,_,ok,only,h⟩ := delegated.mp path
  have hit := (HandoffOpen.installed a sid).mpr ⟨ok.1,ok.2.1,ok.2.2.1⟩
  rw [HandoffOpen.resume,(HandoffOpen.bridge hit n).2.2] at h
  let start := PermissionLoop.initial (HandoffOpen.route a n sid)
  let active := {start with phase := PermissionLoop.Phase.live, picker := AgentPicker.send start.picker t}
  change PermissionLoop.run (HandoffOpen.route a n sid) start (.prompt t :: es) = some s at h
  have valid := (PermissionLoop.safe _).reachable ((PermissionLoop.execution h).reachable (.start rfl))
  have fixed := unchanged only (r := HandoffOpen.route a n sid) (s := active) (u := s) h
  exact ⟨valid.1,valid.2.1,by rw [fixed]; simp [active,start,PermissionLoop.initial,AgentPicker.start,AgentPicker.send],hit,valid⟩

-- Revision failure precedes prepare. It keeps the actual selected session,
-- leaves both histories untouched and does not fall through to native send.
@[coder_level 3] theorem stale (hit : (HandoffOpen.run a).outcome = .installed sid)
    (txt : resolve n d = some t) (draft : ordinary x t = true) (bad : a.row.1.2 ≠ x.revision) :
    let base := PermissionLoop.initial (HandoffOpen.route a n sid)
    run a n x d [] = some ⟨.stale,base⟩ ∧ base.picker.native = n ∧
    base.picker.agent = some a.row.2 ∧ base.picker.prompts = [] ∧ PermissionLoop.accepted base = [] := by
  intro base
  refine ⟨?_,?_⟩
  · simp [run,(HandoffOpen.bridge hit n).2.2,txt,judge,draft,bad,finish,base]
  simp [base,PermissionLoop.initial,HandoffOpen.route,AgentPicker.start,PermissionLoop.accepted]

-- Change exactly the parked list. In particular the whole ordered permission
-- queue, peer read list, pending question, external text and phase are retained.
@[coder_level 2] def replace (m : List Nat) (u : State) : State :=
  {u with picker := {u.picker with native := m}}

@[coder_level 2] theorem commute (m : List Nat) (e : Event) (pass : callback e = true) :
    PermissionLoop.next {r with native := m} (replace m s) e =
      (PermissionLoop.next r s e).map (replace m) := by
  cases e with
  | prompt => contradiction
  | fault => cases h : s.phase <;> simp [PermissionLoop.next,replace,h]
  | _ =>
    simp only [PermissionLoop.next,replace]
    repeat' split
    all_goals first | rfl | (rename_i h; simp only [h,↓reduceIte] <;> rfl)

@[coder_level 2] theorem stream (m : List Nat) (only : es.all callback = true) :
    PermissionLoop.run {r with native := m} (replace m s) es =
      (PermissionLoop.run r s es).map (replace m) := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    simp only [List.all_cons,Bool.and_eq_true] at only
    rw [PermissionLoop.run,commute m e only.1,PermissionLoop.run]
    cases PermissionLoop.next r s e with
    | none => rfl
    | some u => exact ih (s := u) only.2

@[coder_level 3] def repark (m : List Nat) (z : Result) : Result :=
  {z with state := replace m z.state}

-- The base is identified by bridge, not an independently chosen route.
@[coder_level 3] theorem liftFinish (m : List Nat) (v : Verdict) (es : List Event) :
    finish {r with native := m} (PermissionLoop.initial {r with native := m}) v es =
    (finish r (PermissionLoop.initial r) v es).map (repark m) := by
  cases v with
  | prompt i j t =>
    let u : State := {picker := ⟨r.native,some r.model,2,[t]⟩,phase := .live}
    have first (route : Route) : PermissionLoop.run route (PermissionLoop.initial route) (.prompt t :: es) =
        PermissionLoop.run route {picker := ⟨route.native,some route.model,2,[t]⟩,phase := .live} es := by
      simp [PermissionLoop.run,PermissionLoop.initial,PermissionLoop.next,AgentPicker.send,AgentPicker.start]
    cases b : es.all callback with
    | false => simp [finish,b]
    | true =>
      simp only [finish,b,↓reduceIte,first]
      have eq := stream (r := r) (s := u) m b
      change (PermissionLoop.run {r with native := m} (replace m u) es).map _ =
          ((PermissionLoop.run r u es).map _).map _
      rw [eq]; cases PermissionLoop.run r u es <;> rfl
  | _ => cases es <;> simp [finish,PermissionLoop.initial,AgentPicker.start,repark,replace]

-- Equality is at resolved explicit text, not at raw recall position. All
-- other inputs, including peer events and user decisions, are coupled.
@[coder_level 3] theorem noninterference (a : Attempt) (x : Input) (es : List Event)
    {m : List Nat} {other : Draft} (eq : resolve n d = resolve m other) :
    run a m x other es = (run a n x d es).map (repark m) := by
  by_cases ok : ∃ i, (HandoffOpen.run a).outcome = .installed i
  · obtain ⟨i,hit⟩ := ok
    simp only [run,(HandoffOpen.bridge hit m).2.2,(HandoffOpen.bridge hit n).2.2,Option.bind_some,eq]
    have same : judge a (HandoffOpen.route a m i) x (resolve m other) =
        judge a (HandoffOpen.route a n i) x (resolve m other) := by cases resolve m other <;> rfl
    rw [same]
    exact liftFinish (r := HandoffOpen.route a n i) m _ es
  · have no := not_exists.mp ok
    simp [run,(HandoffOpen.denied no m).2,(HandoffOpen.denied no n).2]

-- Every accepted packet, queued or already read, has an issue and answer
-- in the suffix. Ownership is evaluated against the installed session, not
-- the RPC id or a session supplied by the permission question itself.
@[coder_level 3] theorem packet {p : Packet} (i : Nat)
    (path : run a n x d es = some ⟨.prompt model sid t,s⟩)
    (mem : p ∈ PermissionLoop.accepted s) :
    (HandoffOpen.run a).outcome = .installed sid ∧ p.echo = p.question.id ∧
    (p.decision = .selected .allow i ↔ p.question.session = .valid sid ∧
      p.prompt = some 1 ∧ PermissionChoice.Offered p.question.request .allow i ∧ p.yes = true) ∧
    ∃ pre post u, es = pre ++ .answer p.yes :: post ∧
      HandoffOpen.resume a n (.prompt t :: pre) = some u ∧
      u.pending = some p.question ∧ u.picker.prompts = [t] ∧
      (∃ xs mid v, pre = xs ++ .issue p.question :: mid ∧
        HandoffOpen.resume a n (.prompt t :: xs) = some v ∧ v.pending = none) ∧
      p = PermissionLoop.make (HandoffOpen.route a n sid) u p.question p.yes := by
  obtain ⟨_,_,_,hit,valid⟩ := single path
  obtain ⟨_,_,_,only,h⟩ := delegated.mp path
  let route := HandoffOpen.route a n sid
  let start := PermissionLoop.initial route
  let active := {start with phase := PermissionLoop.Phase.live, picker := AgentPicker.send start.picker t}
  rw [HandoffOpen.resume,(HandoffOpen.bridge hit n).2.2] at h
  change PermissionLoop.run route active es = some s at h
  have prov := PermissionLoop.provenance (valid.2.2.2.1 p mem) i
  rcases PermissionLoop.emitted h mem with old | ⟨pre,post,u,q,yes,cut,prior,pend,eq⟩
  · simp [PermissionLoop.accepted,active,start,PermissionLoop.initial] at old
  have pass : pre.all callback = true := by
    rw [cut,List.all_append,Bool.and_eq_true] at only; exact only.1
  have one : u.picker.prompts = [t] := by
    rw [unchanged pass prior]
    simp [active,start,PermissionLoop.initial,AgentPicker.start,AgentPicker.send]
  have stamp : p.prompt.isSome = true ↔ p.prompt = some 1 := by
    rw [eq]; cases g : PermissionLoop.processing u.phase <;> simp [PermissionLoop.make,g,one]
  refine ⟨hit,prov.1,?_,pre,post,u,?_,?_,?_,one,?_,?_⟩
  · rw [prov.2,stamp]; rfl
  · rw [cut,eq]; rfl
  · rw [HandoffOpen.resume,(HandoffOpen.bridge hit n).2.2]; exact prior
  · rw [eq]; exact pend
  · rcases PermissionLoop.pending_source prior pend with old|⟨xs,mid,v,issued,earlier,free⟩
    · contradiction
    refine ⟨xs,mid,v,?_,?_,free⟩
    · rw [eq]; exact issued
    · rw [HandoffOpen.resume,(HandoffOpen.bridge hit n).2.2]; exact earlier
  · rw [eq]; rfl

-- A stale prepare disconnects the child, distinct from the revision check.
@[coder_level 3] theorem mismatch (hit : (HandoffOpen.run a).outcome = .installed sid)
    (txt : resolve n d = some t) (draft : ordinary x t = true) (rev : a.row.1.2 = x.revision)
    (free : x.cap = none) (bad : prepared a a.row.2 x.pending = false) :
    let base := PermissionLoop.initial (HandoffOpen.route a n sid)
    run a n x d [] = some ⟨.disconnected,{base with phase := .offline}⟩ ∧
    base.picker.native = n ∧ base.picker.agent = some a.row.2 ∧ base.picker.prompts = [] := by
  intro base
  refine ⟨?_,?_⟩
  · simp [run,(HandoffOpen.bridge hit n).2.2,txt,judge,draft,rev,free,finish,base,HandoffOpen.route,bad]
  · simp [base,PermissionLoop.initial,HandoffOpen.route,AgentPicker.start]

-- Preserve both histories on every pre-send refusal. A failed permission
-- trace is not silently truncated to the last good prefix.
@[coder_invariant, coder_level 3] def Framed (a : Attempt) (n : List Nat) (z : Result) : Prop :=
  z.state.picker.native = n ∧ z.state.picker.agent = some a.row.2 ∧
  match z.verdict with
  | .prompt model sid text => model = a.row.2 ∧ (HandoffOpen.run a).outcome = .installed sid ∧
      z.state.picker.prompts = [text]
  | _ => z.state.picker.prompts = [] ∧ PermissionLoop.accepted z.state = []

@[coder_level 3] theorem framed {z : Result} (h : run a n x d es = some z) : Framed a n z := by
  rcases z with ⟨v,s⟩
  by_cases hit : ∃ i j t, v = .prompt i j t
  · obtain ⟨i,j,u,rfl⟩ := hit
    obtain ⟨native,agent,one,install,_⟩ := single h
    have model := (delegated.mp h).1
    exact ⟨native,agent.trans (congrArg some model),model,install,one⟩
  · cases acc : HandoffOpen.access a n with
    | none => simp [run,acc] at h
    | some rs =>
      rcases rs with ⟨r,b⟩
      obtain ⟨_,park,model,rfl⟩ := HandoffOpen.selected.mp acc
      simp only [run,acc,Option.bind_some] at h
      cases g : judge a r x (resolve n d) with
      | prompt i j t =>
        rw [g] at h
        simp only [finish] at h
        split at h
        · obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp h
          cases eq; exact (hit ⟨i,j,t,rfl⟩).elim
        · contradiction
      | _ =>
        rw [g] at h
        cases es <;> simp [finish] at h
        obtain ⟨rfl,rfl⟩ := h
        simp [Framed,PermissionLoop.initial,AgentPicker.start,PermissionLoop.accepted,park,model]

-- Hide exactly one field, not the callback packets, phase or pending state.
@[coder_level 3] theorem visible (a : Attempt) (x : Input) (es : List Event)
    {m : List Nat} {other : Draft} (eq : resolve n d = resolve m other) :
    (run a n x d es).map (repark []) = (run a m x other es).map (repark []) := by
  rw [noninterference a x es eq]
  cases run a n x d es <;> rfl

namespace Controls
open HandoffOpen.Controls (choice)

@[coder_level 2] def edit : Input :=
  ⟨fun t => if t = 0 then .blank else if t = 1 then .bang else if t = 2 then .slash else .ordinary,
   true,false,.draft,[],false,8,none,[]⟩

@[coder_level 1] def question (session : Nat) : PermissionLoop.Question :=
  ⟨6,.valid session,⟨.valid 42,some [⟨.always .allow,.valid 8⟩,⟨.once .allow,.valid 9⟩,
    ⟨.once .reject,.valid 10⟩]⟩⟩

-- Same RPC id. The first question uses the model label rather than session;
-- the next belongs to the actual session. The peer reports a stop before yes.
@[coder_level 2] def replies : List Event :=
  [.issue (question 3),.answer true,.receive,.issue (question 17),.report true,.answer true,.receive,.finish]

@[coder_level 3] theorem owned :
    let z := run choice [20,21] edit (.typed 30) replies
    z.map (fun u => (u.verdict,u.state.picker.native,u.state.picker.prompts,u.state.phase)) =
      some (.prompt 3 17 30,[20,21],[30],.offline) ∧
    z.map (fun u => u.state.read.map fun p => (p.occurrence,p.echo,p.prompt,p.decision)) =
      some [(0,6,some 1,.cancelled),(1,6,some 1,.selected .allow 9)] ∧
    run choice [20,21] edit (.typed 30) [.report false,.finish,.prompt 31] = none ∧
    run {choice with after := ⟨9,[3]⟩} [20] edit (.typed 30) [] = none := by
  exact ⟨rfl,rfl,rfl,rfl⟩

-- An explicitly submitted recalled draft may equal a parked label. Holding
-- just the index fixed instead of the submitted text is insufficient.
@[coder_level 3] theorem recalled :
    let z := run choice [20,21] edit (.recalled 1) replies
    z.map (repark []) = (run choice [44] edit (.typed 21) replies).map (repark []) ∧
    z.map (fun u => u.state.picker.prompts) = some [21] ∧
    (run choice [20,22] edit (.recalled 1) replies).map (fun u => u.state.picker.prompts) = some [22] ∧
    (run choice [20,21] {edit with enter := false} (.recalled 1) []).map Result.verdict = some .editor ∧
    (run choice [20,21] edit (.recalled 2) []).map Result.verdict = some .editor := by
  exact ⟨visible _ _ _ rfl,rfl,rfl,rfl,rfl⟩

@[coder_level 3] theorem refusals :
    let outcome := fun x t => (run choice [20,21] x (.typed t) []).map Result.verdict
    let lost : Update := ⟨17,[5],some 5⟩
    outcome {edit with revision := 9} 30 = some .stale ∧
    outcome {edit with cap := some 4} 30 = some .capped ∧
    outcome {edit with origin := .queued} 30 = some .editor ∧
    outcome {edit with busy := true} 30 = some .editor ∧
    outcome {edit with picking := true} 30 = some .editor ∧
    outcome {edit with drops := [1]} 30 = some .editor ∧
    outcome edit 0 = some .editor ∧ outcome edit 1 = some .editor ∧ outcome edit 2 = some .editor ∧
    outcome {edit with pending := [lost]} 30 = some .disconnected ∧
    outcome {edit with pending := [{lost with session := 3}]} 30 = some (.prompt 3 17 30) ∧
    outcome {edit with pending := [{lost with current := some 3}]} 30 = some .disconnected ∧
    outcome {edit with pending := [{lost with models := [3,5]}]} 30 = some .disconnected ∧
    outcome {edit with pending := [lost,⟨17,[3],some 3⟩]} 30 = some (.prompt 3 17 30) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- The missing empty poll after 128 harmless updates still disconnects.
@[coder_level 3] theorem bound :
    let schedule := fun k => {edit with pending := List.replicate k ⟨17,[3],some 3⟩}
    (run choice [] (schedule 127) (.typed 30) []).map Result.verdict = some (.prompt 3 17 30) ∧
    (run choice [] (schedule 128) (.typed 30) []).map Result.verdict = some .disconnected := by
  intro schedule
  let p : Live := ⟨17,[3],some 3⟩
  let update : Update := ⟨17,[3],some 3⟩
  have stable (k : Nat) : (List.replicate k update).foldl applyUpdate p = p := by
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ,List.foldl_cons]; exact ih
  have test (k : Nat) : prepared choice 3 (schedule k).pending = decide (k < 128) := by
    change (decide ((List.replicate k update).length < 128) && HandoffOpen.agrees 3
      ((List.replicate k update).foldl applyUpdate ⟨17,[5,3],some 3⟩)) = _
    cases k with
    | zero => rfl
    | succ k =>
      rw [List.length_replicate,List.replicate_succ,List.foldl_cons]
      change (decide (k+1 < 128) && HandoffOpen.agrees 3 ((List.replicate k update).foldl applyUpdate p)) = _
      rw [stable,Bool.and_eq_left_iff_imp.mpr (by intro _; rfl)]
  have hit : (HandoffOpen.run choice).outcome = .installed 17 := rfl
  have check (k : Nat) : judge choice (HandoffOpen.route choice [] 17) (schedule k) (some 30) =
      if k < 128 then .prompt 3 17 30 else .disconnected := by
    change (if !prepared choice 3 (schedule k).pending then Verdict.disconnected else .prompt 3 17 30) = _
    rw [test]; by_cases small : k < 128 <;> simp [small]
  simp only [run,(HandoffOpen.bridge hit []).2.2,Option.bind_some,resolve,check]
  exact ⟨rfl,rfl⟩

-- A faulty encoder prepending the parked list could preserve it in memory.
-- It is caught by the two-run projection even at identical explicit text.
@[coder_level 3] theorem copyDetected :
    let sent := fun n => (run choice n edit (.typed 30) replies).map (fun u => u.state.picker.prompts)
    let copy := fun n => (run choice n edit (.typed 30) replies).map
      (fun u => u.state.picker.native ++ u.state.picker.prompts)
    sent [20] = sent [21] ∧ copy [20] ≠ copy [21] := by
  exact ⟨rfl,by decide⟩

end Controls
end Coder.System.HandoffPrompt
