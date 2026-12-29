import Coder.System.KeyHistory

/-! Direct saved explicit-plan /provider, not alternate model picking.
The final successful credential check precedes a separate label read and
an answer. Only account edits interleave; the chat and destination stay
fixed. Assume valid local settings, normalized slot and text preservation, and successful storage. -/
namespace Coder.System.PendingDestination
open KeyHistory (Store Edit select update plan converted)

@[coder_level 1] structure Context where
  resumed : Bool := false
  titled : Bool := false
  messages : Bool := false

@[coder_level 1] def fresh (m : Context) (c : Connection.State) :=
  !m.resumed && c.items.isEmpty && !m.titled && !m.messages

-- sampled is ghost evidence of the successful check, NOT in the label,
-- destination grant, or request pin. No token is minted by this check.
@[coder_level 2] structure Pending where
  sampled : Nat
  chat : Connection.State
  live : Store

-- None means no pending dialog in this slice; fresh setup, a compatible
-- notice, and failed preflight are not the same operation.
@[coder_level 3] def beginDialog (m : Context) (s : KeyHistory.State) : Option Pending := do
  let id ← select s.auth
  if s.chat.route.identity = plan.identity ∨ fresh m s.chat then none
  else some ⟨id,s.chat,s.auth⟩

@[coder_level 3] theorem begin_iff (m : Context) (s : KeyHistory.State) (p : Pending) :
    beginDialog m s = some p ↔ select s.auth = some p.sampled ∧
      s.chat.route.identity ≠ plan.identity ∧ fresh m s.chat = false ∧
      p.chat = s.chat ∧ p.live = s.auth := by
  cases p with | mk i c a =>
    cases h : select s.auth <;> simp [beginDialog,h] <;> grind

@[coder_level 2] def wait (p : Pending) (es : List Edit) : Pending :=
  {p with live := es.foldl update p.live}

@[coder_level 3, coder_invariant] def Frozen (m : Context) (s : KeyHistory.State)
    (es : List Edit) (p : Pending) : Prop :=
  select s.auth = some p.sampled ∧ s.chat.route.identity ≠ plan.identity ∧
  fresh m s.chat = false ∧ p.chat = s.chat ∧ p.live = es.foldl update s.auth

variable {m : Context} {s : KeyHistory.State} {p : Pending}

@[coder_level 3] theorem frozen (h : beginDialog m s = some p) (es : List Edit) :
    Frozen m s es (wait p es) := by
  obtain ⟨ready,other,used,chat,auth⟩ := (begin_iff _ _ _).mp h
  exact ⟨ready,other,used,chat,congrArg (es.foldl update) auth⟩

@[coder_level 3] theorem extend {xs : List Edit} (ok : Frozen m s xs p) (ys : List Edit) :
    Frozen m s (xs ++ ys) (wait p ys) := by
  obtain ⟨ready,other,used,chat,auth⟩ := ok
  exact ⟨ready,other,used,chat,by simp [wait,auth]⟩

@[coder_level 0] inductive Label | planMethod | notSignedIn deriving DecidableEq
@[coder_level 0] inductive Answer | keep | dismiss | switch deriving DecidableEq

@[coder_level 2] structure Dialog where
  label : Label
  pending : Pending

@[coder_level 2] def showAt (p : Pending) (before during : List Edit) : Dialog :=
  let q := wait p before
  ⟨if (select q.live).isSome then .planMethod else .notSignedIn,wait q during⟩

@[coder_level 3] theorem displayed (h : beginDialog m s = some p) (before during : List Edit) :
    let d := showAt p before during
    Frozen m s (before ++ during) d.pending ∧
    (d.label = .planMethod ↔ ∃ i, select (before.foldl update s.auth) = some i) := by
  have pre := frozen h before
  refine ⟨extend pre during,?_⟩
  simp only [showAt,pre.2.2.2.2]
  cases select (before.foldl update s.auth) <;> simp

-- In this normalized slice, the candidate is the exact portable subsequence.
-- The concrete preservation guard additionally rules out erasing the last
-- item of a nonempty conversation. Empty but nonfresh is a separate case.
@[coder_level 1] def carries (c : Connection.State) :=
  c.items.isEmpty || !(Connection.convert c.items).isEmpty

@[coder_level 0] inductive Outcome | unchanged | preservationError | adopted
  deriving DecidableEq

@[coder_level 2] def outcome (d : Dialog) (answer : Answer) : Outcome :=
  match answer with
  | .switch => if carries d.pending.chat then .adopted else .preservationError
  | .dismiss | .keep => .unchanged

-- Neither label nor subject at answer time participates in local conversion.
@[coder_level 3] def finish (d : Dialog) (answer : Answer) : KeyHistory.State :=
  ⟨d.pending.live,if outcome d answer = .adopted then converted d.pending.chat else d.pending.chat⟩

@[coder_level 2] def attempt (s : KeyHistory.State) (answer : Answer) : Connection.Attempt :=
  ⟨plan,if answer = .switch then .confirmed else .keep,(select s.auth).isSome,carries s.chat⟩

variable {d : Dialog} {es : List Edit}

-- Readiness belongs to the opening snapshot; current account writes survive
-- every answer. Equality is of the final state, not of event order.
@[coder_level 3] theorem projects (ok : Frozen m s es d.pending) (a : Answer) :
    finish d a = ⟨es.foldl update s.auth,Connection.step s.chat (attempt s a)⟩ ∧
    (carries s.chat → finish d a =
      KeyHistory.later (KeyHistory.advance s (.switch (decide (a = .switch)))) s.auth es) := by
  obtain ⟨ready,other,_,chat,auth⟩ := ok
  have agree : finish d a = ⟨es.foldl update s.auth,Connection.step s.chat (attempt s a)⟩ := by
    cases a <;> cases valid : carries s.chat <;>
      simp [finish,outcome,auth,chat,attempt,Connection.step,Connection.authorized,ready,
        converted,Ne.symm other,valid]
  refine ⟨agree,fun valid => ?_⟩
  rw [agree]
  cases a <;> simp only [attempt,valid] <;> rfl

@[coder_level 3] theorem changes (ok : Frozen m s es d.pending) (a : Answer) :
    ((finish d a).chat.route.identity ≠ s.chat.route.identity ↔ a = .switch ∧ carries s.chat) ∧
    (outcome d a ≠ .adopted → finish d a = ⟨es.foldl update s.auth,s.chat⟩) := by
  obtain ⟨_,other,_,chat,auth⟩ := ok
  cases a <;> cases valid : carries s.chat <;>
    simp [finish,outcome,auth,chat,converted,Ne.symm other,valid]

-- Testing readiness at commit instead disagrees precisely when an affirmative
-- answer survives loss of eligibility. It need not notice replacement at all.
@[coder_level 3] theorem resample_iff (ok : Frozen m s es d.pending) (valid : carries s.chat)
    (a : Answer) :
    let now : KeyHistory.State := ⟨d.pending.live,s.chat⟩
    (finish d a).chat = (KeyHistory.advance now (.switch (decide (a = .switch)))).chat ↔
      a ≠ .switch ∨ (select d.pending.live).isSome := by
  intro now
  rw [KeyHistory.switch_rule]
  have other := ok.2.1
  have diff : converted s.chat ≠ s.chat := fun eq => other (congrArg (fun c => c.route.identity) eq.symm)
  cases a <;> cases select d.pending.live <;>
    simp [finish,outcome,now,ok.2.2.2.1,valid,Ne.symm other,diff]

@[coder_level 3] theorem portable (ok : Frozen m s es d.pending) (valid : carries s.chat) (id : Nat) :
    let c := (finish d .switch).chat
    c.route = plan ∧ c.epoch = s.chat.epoch + 1 ∧ c.calls = s.chat.calls ∧
    c.draft = s.chat.draft ∧ c.items = Connection.convert s.chat.items ∧
    Connection.Item.privateReasoning ∉ c.items ∧ Connection.Item.opaqueState ∉ c.items ∧
    Connection.events id c.items = Connection.events id s.chat.items ∧
    (Pairs.scan (Connection.events id c.items)).slots = (Pairs.scan (Connection.events id s.chat.items)).slots := by
  simp only [finish,outcome,ok.2.2.2.1,valid,↓reduceIte,converted]
  exact ⟨trivial,trivial,trivial,trivial,trivial,(Connection.portable _).1,Connection.no_opaque _,
    Connection.slots _ _,Connection.same_recovery _ _⟩

-- One outer invocation. Each additional step requires external retry
-- authorization. No inner 401 loop or retry-budget policy is asserted.
@[coder_level 2] structure Cursor where
  world : KeyHistory.State
  gate : RequestPin.State

@[coder_level 1] structure Outer where
  before : List Edit
  gap : List Edit
  now : Nat
  reply : KeyHistory.Reply

@[coder_level 2] def start (d : Dialog) (a : Answer) : Cursor := ⟨finish d a,{}⟩

@[coder_level 2] def atSelection (u : Cursor) (x : Outer) : KeyHistory.State :=
  KeyHistory.later u.world u.world.auth x.before

@[coder_level 1] def demand (x : Outer) : KeyHistory.Demand := ⟨x.now,none,x.reply⟩

-- Do not reconstruct an open request from a refused pin. The explicit
-- plan adapter is not a model of requests on the original other route.
@[coder_level 3] def step (u : Cursor) (x : Outer) : Option (Cursor × RequestPin.Effect) :=
  if u.gate.closed ∨ u.world.chat.route.identity ≠ plan.identity then none else
  let checked := KeyHistory.request (atSelection u x) u.gate.pin x.gap (demand x)
  checked.2.map fun out => (⟨{u.world with auth := checked.1},out.1⟩,out.2)

variable {u v w : Cursor} {x y : Outer} {e : RequestPin.Effect}

@[coder_level 3] theorem unpack (hit : step u x = some (v,e)) :
    let raw := KeyHistory.request (atSelection u x) u.gate.pin x.gap (demand x)
    u.gate.closed = false ∧ u.world.chat.route.identity = plan.identity ∧
    v.world.chat = u.world.chat ∧ v.world.auth = raw.1 ∧ raw.2 = some (v.gate,e) := by
  simp only [step] at hit
  split at hit
  · contradiction
  · rename_i ready
    obtain ⟨⟨g,f⟩,raw,h⟩ := Option.map_eq_some_iff.mp hit
    cases h
    exact ⟨by grind,by grind,rfl,rfl,raw⟩

@[coder_level 3] theorem projectsPin (hit : step u x = some (v,e)) :
    ∃ sample, sample.selected = (select (atSelection u x).auth).map RequestPin.Source.plan ∧
      RequestPin.step u.gate sample = some (v.gate,e) := by
  obtain ⟨alive,route,_,_,raw⟩ := unpack hit
  have gate : u.gate = ⟨u.gate.pin,false⟩ := by rw [← alive]
  have src : KeyHistory.source (atSelection u x) = select (atSelection u x).auth := by
    simp [KeyHistory.source,atSelection,KeyHistory.later,route]
  simp only [KeyHistory.request,src] at raw
  rw [gate]
  exact ⟨_,rfl,raw⟩

@[coder_level 3] theorem terminal {why : RequestPin.Reason}
    (hit : step u x = some (v,.refuse why)) :
    v.gate.closed = true ∧ ∀ next, step v next = none := by
  obtain ⟨_,_,raw⟩ := projectsPin hit
  have closed := (RequestPin.refusal raw).1
  exact ⟨closed,fun next => by simp [step,closed]⟩

@[coder_level 3] theorem dispatched {c : RequestPin.Source} {k : Option Nat}
    (hit : step u x = some (v,.dispatch c k)) :
    ∃ id pair, select (atSelection u x).auth = some id ∧
      (u.gate.pin = none ∨ u.gate.pin = some (.plan id)) ∧
      select (x.gap.foldl update (atSelection u x).auth) = some id ∧
      c = .plan id ∧ k = some pair.access ∧ v.gate = ⟨some (.plan id),false⟩ ∧
      v.world.auth.saved id = some (pair,true) ∧ select v.world.auth = some id := by
  obtain ⟨_,_,_,post,raw⟩ := unpack hit
  obtain ⟨id,pair,_,sel,allowed,minted,src,tok,g,stored,active⟩ :=
    KeyHistory.dispatch _ _ _ _ _ _ _ raw
  rw [post]
  exact ⟨id,pair,sel,allowed,minted,src,tok,g,stored,active⟩

-- Only actual successors of the same invocation can appear here.
@[coder_level 2] inductive Chain : Cursor → List Outer → Cursor → Prop where
  | nil {a} : Chain a [] a
  | cons {a b c x xs e} : step a x = some (b,e) → Chain b xs c → Chain a (x::xs) c

@[coder_level 3, coder_invariant] def Retains (a b : Cursor) : Prop :=
  b.world.chat = a.world.chat ∧ (∀ c, a.gate.pin = some c → b.gate.pin = some c) ∧
  (a.gate.closed → b = a)

@[coder_level 3] theorem retained {xs} (chain : Chain u xs v) : Retains u v := by
  induction chain with
  | nil => exact ⟨rfl,fun _ eq => eq,fun _ => rfl⟩
  | cons hit _ ih =>
    obtain ⟨alive,_,same,_⟩ := unpack hit
    obtain ⟨_,_,raw⟩ := projectsPin hit
    exact ⟨ih.1.trans same,fun c pin => ih.2.1 c (RequestPin.pinned raw pin),by simp [alive]⟩

@[coder_level 3] theorem same {xs : List Outer} {last : Cursor} {c c' : RequestPin.Source}
    {t t' : Option Nat} (first : step u x = some (v,.dispatch c t)) (mid : Chain v xs w)
    (again : step w y = some (last,.dispatch c' t')) :
    c = c' ∧ last.gate = v.gate ∧ last.world.chat = u.world.chat := by
  obtain ⟨i,_,_,_,_,rfl,_,pin,_⟩ := dispatched first
  obtain ⟨j,_,_,allowed,_,rfl,_,pin',_⟩ := dispatched again
  have frame := retained mid
  rw [frame.2.1 _ (by rw [pin])] at allowed
  simp only [reduceCtorEq,false_or,Option.some.injEq,RequestPin.Source.plan.injEq] at allowed
  subst j
  exact ⟨rfl,pin'.trans pin.symm,(unpack again).2.2.1.trans
    (frame.1.trans (unpack first).2.2.1)⟩

-- Account-only replay for provenance. Its chat is a frame, not a claim that
-- the conversion event occurred before the intervening account edits.
@[coder_level 2] theorem account_frame (s : KeyHistory.State) (xs : List Edit) :
    (xs.map KeyHistory.Event.account).foldl KeyHistory.advance s =
      ⟨xs.foldl update s.auth,s.chat⟩ := by
  induction xs generalizing s with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons,List.foldl_cons,ih]
    rfl

@[coder_level 3] theorem replacement_origin (s : KeyHistory.State) (xs : List Edit) (a b : Nat)
    (pre : select s.auth = some a) (post : select (xs.foldl update s.auth) = some b)
    (changed : a ≠ b) : KeyHistory.Signed s (xs.map KeyHistory.Event.account) b := by
  have hit : select ((xs.map KeyHistory.Event.account).foldl KeyHistory.advance s).auth = some b := by
    rw [account_frame]; exact post
  rcases KeyHistory.origin _ _ _ hit with held|sign
  · exact (changed (Option.some.inj (pre.symm.trans (KeyHistory.held_start held)))).elim
  · exact sign

-- Admission of the *first* request proves that the local switch succeeded,
-- not that the request is on behalf of the account sampled before the dialog.
@[coder_level 4] theorem first {a : Answer} {c : RequestPin.Source} {k : Option Nat}
    (ok : Frozen m s es d.pending) (hit : step (start d a) x = some (v,.dispatch c k)) :
    a = .switch ∧ carries s.chat ∧ select s.auth = some d.pending.sampled ∧
    v.world.chat = converted s.chat ∧
    ∃ id pair, c = .plan id ∧ v.gate = ⟨some c,false⟩ ∧
      select ((es ++ x.before).foldl update s.auth) = some id ∧
      select ((es ++ x.before ++ x.gap).foldl update s.auth) = some id ∧
      v.world.auth.saved id = some (pair,true) ∧ k = some pair.access ∧
      (d.pending.sampled ≠ id →
        KeyHistory.Signed s ((es ++ x.before).map KeyHistory.Event.account) id) := by
  obtain ⟨_,route,chat,_⟩ := unpack hit
  have moved : (finish d a).chat.route.identity ≠ s.chat.route.identity :=
    fun eq => ok.2.1 (eq.symm.trans route)
  obtain ⟨rfl,valid⟩ := (changes ok a).1.mp moved
  obtain ⟨id,pair,sel,_,live,rfl,tok,g,save,_⟩ := dispatched hit
  have frame : v.world.chat = converted s.chat := by
    rw [chat]; simp [start,finish,outcome,ok.2.2.2.1,valid]
  have store : (atSelection (start d .switch) x).auth = (es ++ x.before).foldl update s.auth := by
    simp [atSelection,start,finish,KeyHistory.later,ok.2.2.2.2]
  rw [store] at sel live
  exact ⟨rfl,valid,ok.1,frame,id,pair,rfl,g,sel,by rw [List.foldl_append]; exact live,
    save,tok,replacement_origin s _ _ _ ok.1 sel⟩

-- Both directions, using actual locked token resolution. An affirmative
-- answer and a ready snapshot alone do not imply an eligible first request.
@[coder_level 4] theorem first_iff (ok : Frozen m s es d.pending) (a : Answer)
    (x : Outer) (id k : Nat) :
    let picked := (es ++ x.before).foldl update s.auth
    let live := x.gap.foldl update picked
    (∃ v, step (start d a) x = some (v,.dispatch (.plan id) (some k))) ↔
      a = .switch ∧ carries s.chat ∧ select picked = some id ∧
      (KeyHistory.token live id (demand x)).2 = some k := by
  intro picked live
  have raw (yes : a = .switch) (valid : carries s.chat) (sel : select picked = some id) :
      let result := KeyHistory.token live id (demand x)
      step (start d a) x = some (⟨⟨result.1,converted s.chat⟩,⟨some (.plan id),result.2.isNone⟩⟩,
        match result.2 with
        | some t => RequestPin.Effect.dispatch (.plan id) (some t)
        | none => .refuse .unavailable) := by
    subst a
    have world : (start d .switch).world = ⟨es.foldl update s.auth,converted s.chat⟩ := by
      simp [start,finish,outcome,ok.2.2.2.1,ok.2.2.2.2,valid]
    have eq : atSelection (start d .switch) x = ⟨picked,converted s.chat⟩ := by
      simp [atSelection,world,picked,KeyHistory.later]
    have src : KeyHistory.source (atSelection (start d .switch) x) = some id := by
      rw [eq]; exact sel
    have gate : (start d .switch).gate = {} := rfl
    simp only [step,gate,world,KeyHistory.request,src]
    simp only [eq,live,converted,true_or,↓reduceIte]
    cases t : (KeyHistory.token (x.gap.foldl update picked) id (demand x)).2 <;> rfl
  constructor
  · rintro ⟨v,hit⟩
    obtain ⟨yes,valid,_,_,j,_,eq,_,sel,_⟩ := first ok hit
    cases eq
    refine ⟨yes,valid,sel,?_⟩
    rw [raw yes valid sel] at hit
    cases t : (KeyHistory.token live id (demand x)).2 <;> simp [t] at hit ⊢
    exact hit.2
  · rintro ⟨yes,valid,sel,mint⟩
    rw [raw yes valid sel]
    simp [mint]

-- Separate missing/changed at selection from loss after that read.
@[coder_level 3] theorem absent (alive : u.gate.closed = false)
    (route : u.world.chat.route.identity = plan.identity) (noneHere : select (atSelection u x).auth = none) :
    step u x = some (⟨KeyHistory.later u.world (atSelection u x).auth x.gap,
      ⟨u.gate.pin,true⟩⟩,.refuse .missing) := by
  have no : KeyHistory.source (atSelection u x) = none := by
    simp only [KeyHistory.source,noneHere,ite_self]
  simp [step,route,alive,KeyHistory.request,no,RequestPin.step,RequestPin.check,KeyHistory.later]

@[coder_level 3] theorem changed {i j : Nat} (alive : u.gate.closed = false)
    (route : u.world.chat.route.identity = plan.identity) (pin : u.gate.pin = some (.plan i))
    (sel : select (atSelection u x).auth = some j) (diff : i ≠ j) :
    step u x = some (⟨KeyHistory.later u.world (atSelection u x).auth x.gap,
      ⟨u.gate.pin,true⟩⟩,.refuse .changed) := by
  have now : KeyHistory.source (atSelection u x) = some j := by
    rw [KeyHistory.source,sel,ite_eq_left (show (atSelection u x).chat.route.identity = _ from route)]
  simp [step,route,alive,KeyHistory.request,now,pin,diff,RequestPin.step,RequestPin.check,KeyHistory.later]

@[coder_level 3] theorem lost {i : Nat} (alive : u.gate.closed = false)
    (route : u.world.chat.route.identity = plan.identity)
    (pin : u.gate.pin = none ∨ u.gate.pin = some (.plan i))
    (sel : select (atSelection u x).auth = some i)
    (off : select (x.gap.foldl update (atSelection u x).auth) ≠ some i) :
    step u x = some (⟨KeyHistory.later u.world (atSelection u x).auth x.gap,
      ⟨some (.plan i),true⟩⟩,.refuse .unavailable) := by
  have now : KeyHistory.source (atSelection u x) = some i := by
    rw [KeyHistory.source,sel,ite_eq_left (show (atSelection u x).chat.route.identity = _ from route)]
  simp [step,route,alive,KeyHistory.lost _ _ _ (demand x) _ now pin off,KeyHistory.later]

-- Even if the live store is supplied by a richer account interleaving
-- than Edit, local adoption never rolls it back or tests its subject.
@[coder_level 3] theorem independent (h : beginDialog m s = some p) (latest : Store)
    (label : Label) (a : Answer) :
    finish ⟨label,{p with live := latest}⟩ a =
      ⟨latest,Connection.step s.chat (attempt s a)⟩ := by
  let base : Dialog := ⟨label,p⟩
  have proj := (projects (d := base) (frozen h []) a).1
  exact congrArg (fun z : KeyHistory.State => {z with auth := latest}) proj

-- No suitable account at request selection: local adoption survives,
-- but even restoration during the later mint gap cannot create a dispatch.
@[coder_level 3] theorem logout (h : beginDialog m s = some p) (valid : carries s.chat)
    (before during : List Edit) (x : Outer) (immediate : x.before = []) :
    let q := showAt p before (during ++ [.logout])
    let u := start q .switch
    u.world.chat = converted s.chat ∧ select u.world.auth = none ∧
    ∃ v, step u x = some (v,.refuse .missing) ∧ ∀ y, step v y = none := by
  intro q u
  have chat : u.world.chat = converted s.chat := by
    simp [u,start,q,showAt,wait,finish,outcome,((begin_iff _ _ _).mp h).2.2.2.1,valid]
  have cleared : select u.world.auth = none := by
    simp only [u,start,q,showAt,finish,wait,List.foldl_append,List.foldl_cons,List.foldl_nil]
    exact (KeyHistory.cleared _).2.1
  have miss := absent (u := u) (x := x) rfl (by rw [chat]; rfl)
    (by simp [atSelection,KeyHistory.later,immediate,cleared])
  exact ⟨chat,cleared,_,miss,(terminal miss).2⟩

namespace Controls

@[coder_level 2] def ready : KeyHistory.State :=
  KeyHistory.advance KeyHistory.Controls.start (.account (.login KeyHistory.Controls.first))

@[coder_level 2] def opened : Pending := ⟨1,ready.chat,ready.auth⟩

@[coder_level 1] def probe : Outer := ⟨[],[],0,.transient⟩

@[coder_level 1] def back : Edit := .login {KeyHistory.Controls.first with replace := true}

@[coder_level 3] theorem opening :
    let blank := {ready with chat := {ready.chat with items := []}}
    let prompt := some {opened with chat := blank.chat}
    let hidden := {ready with chat := {ready.chat with items := [.privateReasoning,.opaqueState]}}
    let hiddenPending := {opened with chat := hidden.chat}
    let q := showAt hiddenPending [] []
    beginDialog {} KeyHistory.Controls.start = none ∧
    beginDialog {} ready = some opened ∧
    beginDialog {} {ready with chat := converted ready.chat} = none ∧
    beginDialog {} blank = none ∧
    beginDialog {resumed := true} blank = prompt ∧
    beginDialog {titled := true} blank = prompt ∧
    beginDialog {messages := true} blank = prompt ∧
    beginDialog {} hidden = some hiddenPending ∧
    outcome q .switch = .preservationError ∧ (finish q .switch).chat = hidden.chat ∧
    step (start q .switch) probe = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

@[coder_level 4] theorem interrupted :
    let q := showAt opened [] [.logout]
    let early := showAt opened [.logout] []
    let now := finish q .switch
    let blocked : Cursor := ⟨now,⟨none,true⟩⟩
    let restore := {probe with before := [back]}
    beginDialog {resumed := true,messages := true} ready = some opened ∧ q.pending.sampled = 1 ∧
    q.label = .planMethod ∧ early.label = .notSignedIn ∧ finish early .switch = now ∧
    now.chat = converted ready.chat ∧ select now.auth = none ∧
    (KeyHistory.advance ⟨now.auth,ready.chat⟩ (.switch true)).chat = ready.chat ∧
    finish q .dismiss = ⟨now.auth,ready.chat⟩ ∧ finish q .keep = ⟨now.auth,ready.chat⟩ ∧
    step (start q .switch) probe = some (blocked,.refuse .missing) ∧
    step blocked restore = none ∧
    (step ⟨blocked.world,{}⟩ restore).map Prod.snd = some (.dispatch (.plan 1) (some 10)) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- Replacement *before* the answer is not a change of an existing request
-- pin. Only the later request sets a pin. Retry and locked mint differ.
@[coder_level 4] theorem replaced :
    let swap := Edit.login KeyHistory.Controls.second
    let q := showAt opened [] [swap]
    let laterLabel := showAt opened [swap] []
    let u := start q .switch
    let issued : Cursor := ⟨u.world,⟨some (.plan 2),false⟩⟩
    let after := KeyHistory.later issued.world issued.world.auth [back]
    let closed : Cursor := ⟨after,⟨some (.plan 2),true⟩⟩
    beginDialog {resumed := true,messages := true} ready = some opened ∧ q.pending.sampled = 1 ∧
    q.label = .planMethod ∧ q.label = laterLabel.label ∧
    u.world.chat.items = [.user 1,.call 7,.result 7,.answer 2,.image] ∧
    u.world.chat.draft = some 8 ∧ u.world.chat.calls = 3 ∧
    select u.world.auth = some 2 ∧ select (finish q .dismiss).auth = some 2 ∧
    u.gate.pin = none ∧ step u probe = some (issued,.dispatch (.plan 2) (some 20)) ∧
    step issued {probe with before := [back]} = some (closed,.refuse .changed) ∧
    step issued {probe with gap := [back]} = some (closed,.refuse .unavailable) ∧
    step closed probe = none ∧
    (step ⟨closed.world,{}⟩ probe).map Prod.snd = some (.dispatch (.plan 1) (some 10)) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- Same-subject refresh between outer samples replaces the bearer, not the
-- pin. Scope loss while the dialog is open instead removes eligibility.
@[coder_level 4] theorem rotated :
    let q := showAt opened [] []
    let a := start q .switch
    let firstGate : Cursor := ⟨a.world,⟨some (.plan 1),false⟩⟩
    let refreshed := {probe with now := 101,before := [.renew 1 KeyHistory.Controls.due]}
    let noPlan := {KeyHistory.Controls.due with reply := .rotated ⟨12,13,800⟩ (some false)}
    let expired := showAt opened [] [.renew 1 noPlan]
    beginDialog {resumed := true,messages := true} ready = some opened ∧
    step a probe = some (firstGate,.dispatch (.plan 1) (some 10)) ∧
    (step firstGate refreshed).map (fun pair => (pair.1.gate,pair.2)) =
      some (firstGate.gate,.dispatch (.plan 1) (some 12)) ∧
    (finish expired .switch).chat = a.world.chat ∧
    (finish expired .switch).auth.saved 1 = some (⟨12,13,800⟩,false) ∧
    (step (start expired .switch) probe).map Prod.snd = some (.refuse .missing) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Controls
end Coder.System.PendingDestination
