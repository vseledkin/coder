import Coder.System.HandoffPrompt

/-! A fresh nonlegacy session/new and a conditional set_config_option reply.
Each supplied option group is already decoded and model-bearing. The local
listing, new-session offers, and post-selection offers are distinct samples.
No intervening model switch. The set reply has no power to change session. -/
namespace Coder.System.HandoffOptions
open HandoffOpen (Live Listing Attempt Report)
open HandoffPrompt (Update Input Draft Result)
open PermissionLoop (Event)

@[coder_level 1] structure Options where
  offered : List Nat
  current : Nat

-- All peer data are conditional on reaching the corresponding request.
@[coder_level 2] structure Case where
  row : Discovery.Row
  project : Nat
  eligible : Bool
  selection : Listing
  yes : Bool
  dialog : Listing
  sid : Nat
  initial : Options
  reply : Options
  after : Listing

@[coder_level 1] structure Selection where
  call : Option (Nat × Nat) -- sessionId, value; configId fixed to model
  final : Options
  ok : Bool

-- The first branch matters even when current already equals the target.
-- In the RPC branch options replaces the entire normalized model snapshot.
@[coder_level 1] def select (sid model : Nat) (start answer : Options) : Selection :=
  if model ∉ start.offered then ⟨none,start,false⟩
  else if start.current = model then ⟨none,start,true⟩
  else ⟨some (sid,model),answer,decide (answer.current = model)⟩

@[coder_level 1] def pick (c : Case) := select c.sid c.row.2 c.initial c.reply

-- The acceptance test is NOT agreement on a single final snapshot.
@[coder_level 1] theorem selected (c : Case) :
    (pick c).ok = true ↔ c.row.2 ∈ c.initial.offered ∧ (pick c).final.current = c.row.2 := by
  unfold pick select; split
  · rename_i h; simp [h]
  · split
    · rename_i h; simp_all
    · simp_all

@[coder_level 2] def view (c : Case) (offers : List Nat) : Attempt :=
  ⟨c.row,c.project,c.eligible,c.selection,c.yes,c.dialog,
    .reply ⟨c.sid,offers,some (pick c).final.current⟩,c.after⟩

-- Evidence projection for HandoffOpen: membership at select entry and
-- current at confirmation. Do not use this as the cache for prepare.
@[coder_level 2] def evidence (c : Case) := view c c.initial.offered

-- Actual live cache at prepare entry. Do not rerun installation on this.
@[coder_level 2] def cache (c : Case) := view c (pick c).final.offered

@[coder_level 2] def request (c : Case) : Option (Nat × Nat) :=
  if (HandoffOpen.guard (evidence c)).isNone then (pick c).call else none

@[coder_level 2] theorem sent (c : Case) (sid model : Nat) : request c = some (sid,model) ↔
    HandoffOpen.guard (evidence c) = none ∧ c.row.2 ∈ c.initial.offered ∧
    c.initial.current ≠ c.row.2 ∧ c.sid = sid ∧ c.row.2 = model := by
  cases g : HandoffOpen.guard (evidence c) with
  | some why => simp [request,g]
  | none =>
    by_cases m : c.row.2 ∈ c.initial.offered <;> by_cases k : c.initial.current = c.row.2 <;>
      simp [request,g,pick,select,m,k]

-- Operational check: guard, valid new session, select, final local listing.
-- The two exposure labels have HandoffOpen's projection, not an RPC count.
@[coder_level 2] def report (c : Case) : Report :=
  match HandoffOpen.guard (evidence c) with
  | some why => ⟨.blocked why,[]⟩
  | none =>
    let out := if !(pick c).ok then HandoffOpen.Outcome.mismatch c.sid
      else if !HandoffOpen.fresh c.row c.after then .stale c.sid else .installed c.sid
    ⟨out,HandoffOpen.both (evidence c)⟩

@[coder_level 2] theorem opening (c : Case) : report c = HandoffOpen.run (evidence c) := by
  have eq : (pick c).ok = HandoffOpen.agrees c.row.2
      ⟨c.sid,c.initial.offered,some (pick c).final.current⟩ := by
    apply Bool.eq_iff_iff.mpr; simp [selected,HandoffOpen.agrees]
  unfold report HandoffOpen.run
  cases g : HandoffOpen.guard (evidence c) with
  | some why => rfl
  | none =>
    cases h : (pick c).ok <;> cases k : HandoffOpen.fresh c.row c.after <;>
      simp [evidence,view,← eq,h,k]

@[coder_level 2] theorem installed (c : Case) (sid : Nat) :
    (report c).outcome = .installed sid ↔ HandoffOpen.guard (evidence c) = none ∧
      c.row.2 ∈ c.initial.offered ∧ (pick c).final.current = c.row.2 ∧
      c.sid = sid ∧ HandoffOpen.fresh c.row c.after = true := by
  rw [opening,HandoffOpen.installed,HandoffOpen.ready]
  simp [evidence,view,HandoffOpen.fresh,HandoffOpen.agrees,and_assoc] <;> grind

-- Source of the route and picker is the installed evidence projection.
-- Source of ALL prepare data is the live cache; no synthetic update, budget
-- debit, re-selection, or synthetic route is needed to join the two.
@[coder_level 3] def run (c : Case) (n : List Nat) (x : Input) (d : Draft) (es : List Event) :=
  (HandoffOpen.access (evidence c) n).bind fun (r,s) =>
    HandoffPrompt.finish r s (HandoffPrompt.judge (cache c) r x (HandoffPrompt.resolve n d)) es

-- The session/new and select snapshots may be permuted, not list-equal.
@[coder_level 2] def Stable (c : Case) : Prop :=
  ∀ m, m ∈ c.initial.offered ↔ m ∈ (pick c).final.offered

-- Membership stability at the one chosen label suffices for opening.
@[coder_level 2] theorem sameReport (c : Case)
    (same : c.row.2 ∈ c.initial.offered ↔ c.row.2 ∈ (pick c).final.offered) :
    report c = HandoffOpen.run (cache c) := by
  rw [opening]
  have eq : HandoffOpen.agrees c.row.2 ⟨c.sid,c.initial.offered,some (pick c).final.current⟩ =
      HandoffOpen.agrees c.row.2 ⟨c.sid,(pick c).final.offered,some (pick c).final.current⟩ := by
    simp [HandoffOpen.agrees,same]
  have g : HandoffOpen.guard (evidence c) = HandoffOpen.guard (cache c) := rfl
  unfold HandoffOpen.run
  rw [g]
  cases HandoffOpen.guard (cache c) with
  | some why => rfl
  | none =>
    simp only [evidence,cache,view,eq,HandoffOpen.both]
    rfl

-- A foreign update preserves the relation. The first owned update replaces
-- both lists outright. Equality of offer order is unnecessary throughout.
@[coder_level 2] theorem drain (sid model : Nat) (cur : Option Nat) (xs : List Update)
    {left right : List Nat} (same : model ∈ left ↔ model ∈ right) :
    HandoffOpen.agrees model (xs.foldl HandoffPrompt.applyUpdate ⟨sid,left,cur⟩) =
    HandoffOpen.agrees model (xs.foldl HandoffPrompt.applyUpdate ⟨sid,right,cur⟩) := by
  induction xs with
  | nil =>
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro h; exact decide_eq_true ⟨same.mp (of_decide_eq_true h).1,(of_decide_eq_true h).2⟩
    · intro h; exact decide_eq_true ⟨same.mpr (of_decide_eq_true h).1,(of_decide_eq_true h).2⟩
  | cons u xs ih =>
    by_cases owned : u.session = sid
    · simp [HandoffPrompt.applyUpdate,owned]
    · simpa [HandoffPrompt.applyUpdate,owned] using ih

@[coder_level 2] theorem samePrepare (c : Case) (xs : List Update) (model : Nat)
    (same : model ∈ c.initial.offered ↔ model ∈ (pick c).final.offered) :
    HandoffPrompt.prepared (evidence c) model xs = HandoffPrompt.prepared (cache c) model xs := by
  simp only [HandoffPrompt.prepared,evidence,cache,view,drain c.sid model _ xs same]

@[coder_level 3] theorem sameAccess (c : Case) (n : List Nat)
    (same : c.row.2 ∈ c.initial.offered ↔ c.row.2 ∈ (pick c).final.offered) :
    HandoffOpen.access (evidence c) n = HandoffOpen.access (cache c) n := by
  have eq := (opening c).symm.trans (sameReport c same)
  simp only [HandoffOpen.access,HandoffOpen.picker,eq]
  rfl

-- Equality of entire optional permission results, not merely verdicts.
@[coder_level 3] theorem correspondence (c : Case) (n : List Nat) (x : Input) (d : Draft)
    (es : List Event) (stable : Stable c) :
    report c = HandoffOpen.run (cache c) ∧
    run c n x d es = HandoffPrompt.run (cache c) n x d es ∧
    run c n x d es = HandoffPrompt.run (evidence c) n x d es := by
  refine ⟨sameReport c (stable _),?_,?_⟩
  · unfold run HandoffPrompt.run; rw [sameAccess c n (stable _)]
  · have judge (r : PermissionLoop.Route) (t : Option Nat) :
        HandoffPrompt.judge (evidence c) r x t = HandoffPrompt.judge (cache c) r x t := by
      cases t with
      | none => rfl
      | some u =>
        simp only [HandoffPrompt.judge,samePrepare c x.pending r.model (stable r.model)]
        rfl
    simp only [run,HandoffPrompt.run,judge]

-- Exact discrepancy at an installation, rather than just one example.
@[coder_level 2] def Dropped (c : Case) : Prop :=
  request c = some (c.sid,c.row.2) ∧ c.reply.current = c.row.2 ∧
    c.row.2 ∉ c.reply.offered ∧ HandoffOpen.fresh c.row c.after = true

@[coder_level 2] theorem loss (c : Case) : Dropped c ↔
    (report c).outcome = .installed c.sid ∧ c.row.2 ∉ (pick c).final.offered := by
  rw [Dropped,sent,installed]
  by_cases mem : c.row.2 ∈ c.initial.offered <;> by_cases cur : c.initial.current = c.row.2 <;>
    simp [pick,select,mem,cur] <;> grind

@[coder_level 2] theorem discrepancy (c : Case) : Dropped c ↔
    (report c).outcome = .installed c.sid ∧
      (HandoffOpen.run (cache c)).outcome = .mismatch c.sid := by
  rw [loss]
  by_cases hit : (report c).outcome = .installed c.sid
  · obtain ⟨g,_,cur,_,last⟩ := (installed c c.sid).mp hit
    have cg : HandoffOpen.guard (cache c) = none := g
    rw [HandoffOpen.run,cg]
    by_cases mem : c.row.2 ∈ (pick c).final.offered <;>
      simp [cache,view,HandoffOpen.agrees,cur,last,mem,hit]
  · simp [hit]

-- On the broad domain no one snapshot can justify both old projections:
-- every old installation passes empty preparation on its own snapshot.
@[coder_level 2] theorem oldEmpty {a : Attempt} {sid : Nat}
    (hit : (HandoffOpen.run a).outcome = .installed sid) :
    HandoffPrompt.prepared a a.row.2 [] = true := by
  obtain ⟨_,p,peer,_,ok⟩ := (HandoffOpen.ready _ _).mp ((HandoffOpen.installed _ _).mp hit).1
  simp [HandoffPrompt.prepared,peer,ok]

@[coder_level 2] theorem separation (c : Case) (lost : Dropped c) :
    HandoffPrompt.prepared (evidence c) c.row.2 [] = true ∧
    HandoffPrompt.prepared (cache c) c.row.2 [] = false ∧
    ¬ ∃ a : Attempt, a.row.2 = c.row.2 ∧ HandoffOpen.run a = report c ∧
      HandoffPrompt.prepared a c.row.2 [] = HandoffPrompt.prepared (cache c) c.row.2 [] := by
  obtain ⟨hit,missing⟩ := (loss c).mp lost
  have bad : HandoffPrompt.prepared (cache c) c.row.2 [] = false := by
    simp [HandoffPrompt.prepared,cache,view,HandoffOpen.agrees,missing]
  refine ⟨oldEmpty (a := evidence c) (sid := c.sid) (by rw [← opening]; exact hit),bad,?_⟩
  rintro ⟨a,row,same,prep⟩
  have good := oldEmpty (a := a) (sid := c.sid) (by rw [same]; exact hit)
  rw [row,prep,bad] at good; contradiction

-- Last matching update, not necessarily the last pending message.
@[coder_level 1] def latest (sid : Nat) : List Update → Option Update
  | [] => none
  | u :: us => match latest sid us with
    | some newer => some newer
    | none => if u.session = sid then some u else none

@[coder_level 1] theorem foreign (sid : Nat) (xs : List Update) :
    latest sid xs = none ↔ ∀ u ∈ xs, u.session ≠ sid := by
  induction xs with
  | nil => simp [latest]
  | cons u xs ih =>
    rw [latest,List.forall_mem_cons,← ih]
    cases z : latest sid xs <;> simp

@[coder_level 1] theorem lastOwned (sid : Nat) (xs : List Update) (u : Update) :
    latest sid xs = some u ↔ u.session = sid ∧ ∃ pre post, xs = pre ++ u :: post ∧
      ∀ v ∈ post, v.session ≠ sid := by
  constructor
  · induction xs with
    | nil => simp [latest]
    | cons v xs ih =>
      rw [latest]
      cases z : latest sid xs with
      | some w =>
        intro h
        obtain ⟨own,pre,post,cut,rest⟩ := ih (z.trans h)
        exact ⟨own,v :: pre,post,by rw [cut]; rfl,rest⟩
      | none =>
        by_cases own : v.session = sid
        · simp [own]; intro eq; subst u
          exact ⟨own,[],xs,rfl,(foreign sid xs).mp z⟩
        · simp [own]
  · rintro ⟨own,pre,post,rfl,rest⟩
    induction pre with
    | nil => simp [latest,(foreign sid post).mpr rest,own]
    | cons v pre ih => simp [latest,ih]

@[coder_level 2] theorem lastState (p : Live) (xs : List Update) :
    xs.foldl HandoffPrompt.applyUpdate p = match latest p.session xs with
    | none => p
    | some u => ⟨p.session,u.models,u.current⟩ := by
  induction xs generalizing p with
  | nil => rfl
  | cons u xs ih =>
    rw [List.foldl_cons,ih,latest]
    by_cases own : u.session = p.session <;> cases h : latest p.session xs <;>
      simp [HandoffPrompt.applyUpdate,own,h]

-- A later update can repair an absent offer only before the first empty
-- poll and only if the last owned snapshot has BOTH pieces of agreement.
@[coder_level 2] def Restores (c : Case) (xs : List Update) : Prop :=
  xs.length < 128 ∧ ∃ u, latest c.sid xs = some u ∧ c.row.2 ∈ u.models ∧ u.current = some c.row.2

@[coder_level 2] theorem repair (c : Case) (lost : Dropped c) (xs : List Update) :
    HandoffPrompt.prepared (cache c) c.row.2 xs = true ↔ Restores c xs := by
  have missing := ((loss c).mp lost).2
  simp only [cache,view,HandoffPrompt.prepared,lastState,Restores]
  cases h : latest c.sid xs <;> simp [HandoffOpen.agrees,missing]

-- An owned update synchronizes the two caches, even if its contents make
-- preparation fail. This also covers arbitrarily many foreign updates.
@[coder_level 3] theorem converge (c : Case) (n : List Nat) (x : Input) (d : Draft)
    (es : List Event) {u : Update} (last : latest c.sid x.pending = some u) :
    run c n x d es = HandoffPrompt.run (evidence c) n x d es := by
  have prepare (m : Nat) : HandoffPrompt.prepared (cache c) m x.pending =
      HandoffPrompt.prepared (evidence c) m x.pending := by
    simp only [HandoffPrompt.prepared,evidence,cache,view,lastState,last]
  have judge (r : PermissionLoop.Route) (t : Option Nat) :
      HandoffPrompt.judge (cache c) r x t = HandoffPrompt.judge (evidence c) r x t := by
    cases t with
    | none => rfl
    | some v => simp only [HandoffPrompt.judge,prepare]; rfl
  simp only [run,HandoffPrompt.run,judge]

-- Conditions at the ordinary editor boundary BEFORE prepare, not a
-- precondition that the model is still offered or that send succeeds.
@[coder_level 2] def Ordinary (c : Case) (n : List Nat) (x : Input) (d : Draft) (t : Nat) : Prop :=
  HandoffPrompt.resolve n d = some t ∧ HandoffPrompt.ordinary x t = true ∧
    c.row.1.2 = x.revision ∧ x.cap = none

variable {c : Case} {n : List Nat} {x : Input} {d : Draft} {t : Nat}

@[coder_level 3] theorem dispatch (hit : (report c).outcome = .installed c.sid)
    (input : Ordinary c n x d t) (es : List Event) :
    let r := HandoffOpen.route (evidence c) n c.sid
    let v := if HandoffPrompt.prepared (cache c) c.row.2 x.pending then
        HandoffPrompt.Verdict.prompt c.row.2 c.sid t else .disconnected
    run c n x d es = HandoffPrompt.finish r (PermissionLoop.initial r) v es := by
  obtain ⟨txt,ordinary,rev,free⟩ := input
  rw [opening] at hit
  simp only [run,(HandoffOpen.bridge hit n).2.2,Option.bind_some,txt,HandoffPrompt.judge]
  have row : (cache c).row.1.2 = x.revision := rev
  have model : (HandoffOpen.route (evidence c) n c.sid).model = c.row.2 := rfl
  cases b : HandoffPrompt.prepared (cache c) c.row.2 x.pending <;>
    simp [ordinary,row,free,model,b] <;> rfl

-- Exact first-prompt outcomes for all pending update lists on a dropped
-- offer. The two branches start with the SAME genuine installation.
@[coder_level 3] theorem first (lost : Dropped c) (input : Ordinary c n x d t) :
    let r := HandoffOpen.route (evidence c) n c.sid
    let s := PermissionLoop.initial r
    (Restores c x.pending ↔ run c n x d [] = some ⟨.prompt c.row.2 c.sid t,
      {s with picker := AgentPicker.send s.picker t,phase := .live}⟩) ∧
    (¬ Restores c x.pending ↔ run c n x d [] = some ⟨.disconnected,{s with phase := .offline}⟩) := by
  intro r s
  rw [dispatch ((loss c).mp lost).1 input [],← repair c lost x.pending]
  cases b : HandoffPrompt.prepared (cache c) c.row.2 x.pending <;>
    simp [HandoffPrompt.finish,PermissionLoop.run,PermissionLoop.next,s,r,PermissionLoop.initial]

@[coder_level 3] theorem noFallback (lost : Dropped c) (input : Ordinary c n x d t)
    (no : ¬ Restores c x.pending) :
    (report c).outcome = .installed c.sid ∧
    (run c n x d []).map (fun z => (z.verdict,z.state.phase,z.state.picker.agent,
      z.state.picker.native,z.state.picker.prompts,PermissionLoop.accepted z.state)) =
      some (.disconnected,.offline,some c.row.2,n,[],[]) := by
  refine ⟨((loss c).mp lost).1,?_⟩
  rw [((first lost input).2.mp no)]
  simp [PermissionLoop.initial,PermissionLoop.accepted,HandoffOpen.route,AgentPicker.start,evidence,view]

-- After installation only one direction of disagreement is possible.
-- The old evidence-only cache can incorrectly admit a missing offer while
-- no owned replacement has been seen. Budget exhaustion masks that error.
@[coder_level 2] theorem prepareGap (hit : (report c).outcome = .installed c.sid)
    (xs : List Update) :
    (HandoffPrompt.prepared (evidence c) c.row.2 xs = true ∧
      HandoffPrompt.prepared (cache c) c.row.2 xs = false) ↔
    Dropped c ∧ xs.length < 128 ∧ latest c.sid xs = none := by
  obtain ⟨_,mem,cur,_,_⟩ := (installed c _).mp hit
  rw [loss]
  simp only [HandoffPrompt.prepared,cache,evidence,view,lastState]
  cases h : latest c.sid xs with
  | none =>
    by_cases has : c.row.2 ∈ (pick c).final.offered <;>
      simp [HandoffOpen.agrees,hit,mem,cur,has,and_comm]
  | some u =>
    generalize HandoffOpen.agrees c.row.2 ⟨c.sid,u.models,u.current⟩ = b
    cases b <;> simp

@[coder_level 3] theorem promptGap (hit : (report c).outcome = .installed c.sid)
    (input : Ordinary c n x d t) :
    ((HandoffPrompt.run (evidence c) n x d []).map Result.verdict = some (.prompt c.row.2 c.sid t) ∧
      (run c n x d []).map Result.verdict = some .disconnected) ↔
    Dropped c ∧ x.pending.length < 128 ∧ latest c.sid x.pending = none := by
  rw [← prepareGap hit,dispatch hit input []]
  rw [opening] at hit
  obtain ⟨text,ordinary,rev,free⟩ := input
  have row : (evidence c).row.1.2 = x.revision := rev
  have model : (HandoffOpen.route (evidence c) n c.sid).model = c.row.2 := rfl
  have sid : (HandoffOpen.route (evidence c) n c.sid).session = c.sid := rfl
  cases e : HandoffPrompt.prepared (evidence c) c.row.2 x.pending <;>
    cases b : HandoffPrompt.prepared (cache c) c.row.2 x.pending <;>
    simp [HandoffPrompt.run,(HandoffOpen.bridge hit n).2.2,HandoffPrompt.judge,text,ordinary,
      row,free,model,sid,e,HandoffPrompt.finish,PermissionLoop.run,PermissionLoop.next,PermissionLoop.initial]

-- Forward simulation for every actual delegated trace, including repairs.
-- A genuine disconnection need NOT be a disconnection in the old model.
@[coder_level 3] theorem projects {es : List Event} {s : PermissionLoop.State} {m sid : Nat}
    (path : run c n x d es = some ⟨.prompt m sid t,s⟩) :
    HandoffPrompt.run (evidence c) n x d es = some ⟨.prompt m sid t,s⟩ := by
  cases acc : HandoffOpen.access (evidence c) n with
  | none => simp [run,acc] at path
  | some rs =>
    rcases rs with ⟨r,u⟩
    obtain ⟨ok,_,model,_⟩ := HandoffOpen.selected.mp acc
    rw [← opening] at ok
    obtain ⟨_,mem,_,owner,_⟩ := (installed c _).mp ok
    have hit : (report c).outcome = .installed c.sid := by rw [owner]; exact ok
    by_cases lost : Dropped c
    · cases latestEq : latest c.sid x.pending with
      | some v => rw [← converge c n x d es latestEq]; exact path
      | none =>
        have bad : HandoffPrompt.prepared (cache c) r.model x.pending = false := by
          change r.model = c.row.2 at model
          rw [model,← Bool.not_eq_true,repair c lost]
          simp [Restores,latestEq]
        simp only [run,acc,Option.bind_some] at path
        cases v : HandoffPrompt.judge (cache c) r x (HandoffPrompt.resolve n d) with
        | prompt i j k =>
          cases txt : HandoffPrompt.resolve n d <;> simp [HandoffPrompt.judge,txt,bad] at v
          repeat' split at v
          all_goals contradiction
        | _ => rw [v] at path; cases es <;> simp [HandoffPrompt.finish] at path
    · have same : c.row.2 ∈ c.initial.offered ↔ c.row.2 ∈ (pick c).final.offered := by
        rw [loss] at lost; simp [hit] at lost; simp [mem,lost]
      have prep : HandoffPrompt.prepared (evidence c) r.model x.pending =
          HandoffPrompt.prepared (cache c) r.model x.pending := by
        change r.model = c.row.2 at model
        rw [model,samePrepare c _ _ same]
      have judge : HandoffPrompt.judge (evidence c) r x (HandoffPrompt.resolve n d) =
          HandoffPrompt.judge (cache c) r x (HandoffPrompt.resolve n d) := by
        cases HandoffPrompt.resolve n d with
        | none => rfl
        | some z => simp only [HandoffPrompt.judge,prep]; rfl
      simpa only [HandoffPrompt.run,run,acc,Option.bind_some,judge] using path

@[coder_level 3] theorem owner {es : List Event} {s : PermissionLoop.State} {m sid : Nat}
    (path : run c n x d es = some ⟨.prompt m sid t,s⟩) :
    (report c).outcome = .installed sid ∧ c.sid = sid ∧ c.row.2 = m ∧
    s.picker.native = n ∧ s.picker.prompts = [t] ∧
    PermissionLoop.Valid (HandoffOpen.route (evidence c) n sid) s := by
  have old := projects path
  obtain ⟨native,_,one,hit,valid⟩ := HandoffPrompt.single old
  rw [← opening] at hit
  obtain ⟨_,_,_,sidEq,_⟩ := (installed c sid).mp hit
  exact ⟨hit,sidEq,(HandoffPrompt.delegated.mp old).1.symm,native,one,valid⟩

-- Reuse the existing invariants for every returned state, not only sends.
-- No property here requires that the selected model is still offered.
@[coder_level 3] theorem framed {es : List Event} {z : Result}
    (path : run c n x d es = some z) :
    (report c).outcome = .installed c.sid ∧ HandoffPrompt.Framed (evidence c) n z ∧
      PermissionLoop.Valid (HandoffOpen.route (evidence c) n c.sid) z.state := by
  rcases z with ⟨v,s⟩
  by_cases send : ∃ m i t, v = .prompt m i t
  · obtain ⟨m,i,u,rfl⟩ := send
    obtain ⟨hit,sid,_,_,_,valid⟩ := owner path
    rw [sid]; exact ⟨hit,HandoffPrompt.framed (projects path),valid⟩
  have hit : (report c).outcome = .installed c.sid := by
    cases acc : HandoffOpen.access (evidence c) n with
    | none => simp [run,acc] at path
    | some rs =>
      rcases rs with ⟨r,b⟩
      have ok := (HandoffOpen.selected.mp acc).1
      rw [← opening] at ok
      rw [((installed c _).mp ok).2.2.2.1]; exact ok
  refine ⟨hit,?_⟩
  rw [opening] at hit
  simp only [run,(HandoffOpen.bridge hit n).2.2,Option.bind_some] at path
  cases g : HandoffPrompt.judge (cache c) (HandoffOpen.route (evidence c) n c.sid) x
      (HandoffPrompt.resolve n d) with
  | prompt i j t =>
    rw [g] at path
    simp only [HandoffPrompt.finish] at path
    split at path
    · obtain ⟨_,_,eq⟩ := Option.map_eq_some_iff.mp path
      cases eq; exact (send ⟨i,j,t,rfl⟩).elim
    · contradiction
  | _ =>
    rw [g] at path
    cases es <;> simp [HandoffPrompt.finish] at path
    obtain ⟨rfl,rfl⟩ := path
    simp [HandoffPrompt.Framed,PermissionLoop.Valid,PermissionLoop.initial,AgentPicker.start,
      PermissionLoop.accepted,HandoffOpen.route]

namespace Controls
open HandoffPrompt.Controls (edit replies)

@[coder_level 2] def dropped : Case :=
  ⟨((4,8),3),12,true,⟨8,[3,5]⟩,true,⟨8,[3]⟩,17,⟨[5,3],5⟩,⟨[5],3⟩,⟨8,[3,5]⟩⟩

-- The answer is not consumed on either short circuit. The local listing
-- check remains a separate, later reason not to install a confirmed model.
@[coder_level 2] theorem branches :
    let absent := {dropped with initial := ⟨[5],3⟩}
    let already := {dropped with initial := ⟨[3,5],3⟩}
    let wrong := {dropped with reply := ⟨[3,5],5⟩}
    let stale := {dropped with after := ⟨9,[3]⟩}
    request {dropped with yes := false} = none ∧
    request absent = none ∧ (report absent).outcome = .mismatch 17 ∧
    request already = none ∧ (report already).outcome = .installed 17 ∧
    HandoffPrompt.prepared (cache already) 3 [] = true ∧
    request wrong = some (17,3) ∧ (report wrong).outcome = .mismatch 17 ∧
    request stale = some (17,3) ∧ (report stale).outcome = .stale 17 ∧
    request dropped = some (17,3) ∧ (pick dropped).final.current = 3 ∧
    (pick dropped).final.offered = [5] ∧ Dropped dropped := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,by decide,rfl⟩

@[coder_level 2] theorem reordered :
    let c := {dropped with reply := ⟨[3,5],3⟩}
    request c = some (17,3) ∧ Stable c ∧ c.initial.offered ≠ (pick c).final.offered := by
  intro c
  refine ⟨rfl,?_,by decide⟩
  intro m
  change m ∈ [5,3] ↔ m ∈ [3,5]
  simp [or_comm]

-- Reusing the cache as evidence loses an installation; reusing the old
-- evidence as the cache invents an immediate prompt. Neither is correct.
@[coder_level 3] theorem counterexample :
    let actual := run dropped [40] edit (.typed 30) []
    report dropped = ⟨.installed 17,[.launch 12,.sessionNew 12]⟩ ∧
    (HandoffOpen.run (cache dropped)).outcome = .mismatch 17 ∧
    HandoffPrompt.run (cache dropped) [40] edit (.typed 30) [] = none ∧
    (HandoffPrompt.run (evidence dropped) [40] edit (.typed 30) []).map Result.verdict =
      some (.prompt 3 17 30) ∧
    actual.map (fun z => (z.verdict,z.state.picker.agent,z.state.phase,
      z.state.picker.native,z.state.picker.prompts)) = some (.disconnected,some 3,.offline,[40],[]) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

-- All variants are alternative first prepares on the same installation,
-- never recovery from an already observed disconnect.
@[coder_level 3] theorem updates :
    let restore : Update := ⟨17,[3,5],some 3⟩
    let other := {restore with session := 3}
    let wrong := {restore with current := some 5}
    let hide := {restore with models := [5]}
    let attempt := fun xs es => run dropped [40] {edit with pending := xs} (.typed 30) es
    (attempt [other] []).map Result.verdict = some .disconnected ∧
    (attempt [wrong] []).map Result.verdict = some .disconnected ∧
    (attempt [restore,hide] []).map Result.verdict = some .disconnected ∧
    (attempt [restore,wrong] []).map Result.verdict = some .disconnected ∧
    (attempt [restore] []).map Result.verdict = some (.prompt 3 17 30) ∧
    (attempt [hide,restore,other] replies).map (fun z => (z.verdict,z.state.picker.prompts,
      z.state.read.map (fun p => p.decision))) =
      some (.prompt 3 17 30,[30],[.cancelled,.selected .allow 9]) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Controls
end Coder.System.HandoffOptions
