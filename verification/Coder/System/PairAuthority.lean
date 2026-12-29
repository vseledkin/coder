import Coder.System.SecondWriter
import Coder.System.WriterStop
import Coder.System.Continuation
import Coder.System.Stale
import Coder.System.Reconnect
import Coder.Sigil.TerminalGuard

/-! A fixed, no-shell, direct Responses goal segment. A trusted enrollment
binds the selected record, effective grant and writer to this submission.
Samples are independent inputs, not an assertion that Rust reads all of
these fields at DeliverNext. An invalidated segment cannot re-enroll itself.
No sample models a second writer changing the held desk. -/
namespace Coder.System.PairAuthority
open SecondWriter

-- The connection_id in TerminalGuard.Identity and the resolved route
-- fingerprint are different coordinates. No whole-history equality test.
@[coder_level 0] structure Endpoint where
  service : Nat
  protocol : Discovery.Protocol
  credential : Nat
  options : Bool
  conversation : Nat
  deriving DecidableEq

@[coder_level 0] def endpoint (s : Connection.State) : Endpoint :=
  ⟨s.route.identity,s.route.protocol,s.route.key,s.route.options,s.epoch⟩

-- Projection of the host binding. The refresh nonce names the loaded
-- incarnation, *not* a changing file mtime. The view is an opaque handle.
@[coder_level 1] structure Scope where
  terminal : SigilTerminalGuard.Identity
  cwd : Nat
  route : Endpoint
  model : Nat
  lease : Lease.Key
  descriptor : LockIdentity.Identity
  refresh : Nat
  grantEpoch : Nat
  owner : Nat
  run : Nat
  priorRun : Nat
  version : Nat
  objective : Nat
  view : Nat
  submitted : Nat
  interactive : Bool
  acp : Bool
  agent : Bool
  bash : Bool
  goalGrant : Bool
  deriving DecidableEq

variable (p : Bridge.Profile) (q : Plan) (a : Scope)

-- Reviewed bytes, Full and a single host are profile premises. Do not
-- interpret a disabled shell or TerminalGuard.live = none as goal consent.
@[coder_level 1] def request : SigilSession.Request :=
  {limit := p.cfg.limit, bash := a.bash, responses := decide (a.route.protocol = .responses)}

@[coder_level 3] def Enrolled : Prop :=
  p.graph = true ∧ a.lease = q.key ∧ a.descriptor = p.fd ∧ a.model = p.model ∧
  a.owner = p.cfg.owner ∧ a.run = p.cfg.run ∧ a.objective = p.cfg.objective ∧
  a.submitted = p.origin.generation ∧ a.view = q.turn.view ∧ 0 < a.version ∧
  a.interactive = true ∧ a.acp = false ∧ a.agent = false ∧ a.goalGrant = true ∧
  SigilSession.admit (request p a) = true

-- One lifecycle run can have a different local ordinal from the activation.
-- Enrollment relates them; neither ordinal is a writer or grant epoch.
@[coder_level 1] def localGoal (g : Goal.State) (issued : Nat) (busy : Bool) : Lifecycle.State :=
  {owner := a.owner, goal := some g, revision := a.version, run := a.priorRun + 1,
   issued, pending := busy}

@[coder_level 1] def life : Point → Lifecycle.State
  | .first => localGoal a (waiting p q).goal 1 true
  | .paid => localGoal a (middle p q).goal 1 false
  | .sent l | .held l => localGoal a (pending p q l).goal 2 true
  | .done l => localGoal a (final p q l).goal 2 false

@[coder_level 1] def parked : Lifecycle.State :=
  {owner := a.owner, revision := a.version, run := a.priorRun,
   goal := some (Bridge.seed p).state.goal}

-- Command checks model successful preflight and persistence. The reset
-- session has turn 0, whereas the resumed command already names turn 1.
@[coder_level 3] theorem opening (h : Enrolled p q a) {d} (start : Launch p q d) :
    (d.localView q.key.process).saved = Bridge.seed p ∧
    Session.Permit p.cfg (Session.initial p.cfg) (.send (one p)) ∧
    (Lifecycle.command (parked p a) .resume {}).1 = .started ∧
    Lifecycle.send (Lifecycle.command (parked p a) .resume {}).2 true =
      (.sent,life p q a .first) ∧ Lifecycle.Valid p.cfg.owner (life p q a .first) := by
  obtain ⟨_,_,own,disk,_,permit⟩ := enter p q start
  obtain ⟨_,_,_,_,owner,_,_,_,_,version,_⟩ := h
  have valid : Lifecycle.Valid p.cfg.owner (parked p a) := by
    simp [Lifecycle.Valid,parked,Bridge.seed,owner,version]
  have room : Lifecycle.room (Bridge.seed p).state.goal := p.admissible
  have cmd := Lifecycle.restart (s := parked p a) rfl (g := (Bridge.seed p).state.goal) rfl {}
  have go := cmd.1.mpr ⟨rfl,(by simp [Bridge.seed]),(by simp [Bridge.seed]),room,rfl⟩
  have launched := (Lifecycle.commands (P := Session.Receipt) valid .resume {}).1
  have issued : Lifecycle.send (Lifecycle.command (parked p a) .resume {}).2 true =
      (.sent,life p q a .first) := by rw [cmd.2 go]; rfl
  have checked := (Lifecycle.dispatch_safe (P := Session.Receipt) launched true).1
  rw [issued] at checked
  exact ⟨own.2.2.2.2.trans disk,permit,go,issued,checked⟩

-- First and last replies settle only the outstanding lifecycle key.
-- Reserving the second response does not issue or credit a third call.
@[coder_level 1] def label : Point → Option (Lifecycle.Event Session.Receipt × Lifecycle.Verdict)
  | .first => some (.reply ⟨Lifecycle.key (life p q a .first),q.text⟩,.settled)
  | .paid => some (.dispatch true,.sent)
  | .held l => some (.reply ⟨Lifecycle.key (life p q a (.held l)),q.turn.receipt⟩,.settled)
  | _ => none

@[coder_level 3] theorem local_step {s e t} (hit : SecondWriter.Step p q s e t) :
    match label p q a s.2 with
    | some x => Lifecycle.apply AccountedGoal.decode (life p q a s.2) x.1 = (x.2,life p q a t.2)
    | none => life p q a t.2 = life p q a s.2 := by
  cases hit with
  | answer => simp [life,label,Lifecycle.apply,Lifecycle.receive,localGoal,middle,Session.posted,
      AccountedGoal.decode]
  | deliver _ _ grant =>
    have active := (Session.ticket_spec p.cfg _ _ grant).1.2.2.2.2.1
    have turn : (middle p q).goal.turn = 1 := by
      simp [middle,Session.posted,waiting,Session.dispatched,Session.initial,Goal.settle]
    simp [label,life,Lifecycle.apply,Lifecycle.send,localGoal,pending,Session.dispatched,active,turn]
  | reserve => rfl
  | settle => simp [life,label,Lifecycle.apply,Lifecycle.receive,localGoal,final,Session.posted,
      AccountedGoal.decode]

@[coder_level 3] theorem advance {s e t} (hit : SecondWriter.Step p q s e t)
    (ok : Lifecycle.Valid p.cfg.owner (life p q a s.2)) :
    Lifecycle.Valid p.cfg.owner (life p q a t.2) ∧
      ∀ x, label p q a s.2 = some x → Lifecycle.Allowed (life p q a s.2) x.1 x.2 := by
  have eq := local_step p q a hit
  cases h : label p q a s.2 with
  | none => simp only [h] at eq; rw [eq]; exact ⟨ok,fun _ no => by cases no⟩
  | some x =>
    simp only [h] at eq
    have valid := (Lifecycle.preserve AccountedGoal.decode ok x.1).1
    have auth := Lifecycle.authorization AccountedGoal.decode ok x.1
    rw [eq] at valid auth
    exact ⟨valid,fun _ same => by cases same; exact auth⟩

-- Newest first. None is loss of evidence, not a successful refresh. The
-- list is a specification history, not a required Rust allocation strategy.
@[coder_level 0] abbrev Samples := List (Option Scope)
@[coder_level 1] def intact (xs : Samples) := xs.all fun x => decide (x = some a)

@[coder_level 1] theorem intact_iff (xs : Samples) :
    intact a xs = true ↔ ∀ x ∈ xs, x = some a := by simp [intact]

@[coder_level 1] structure State where
  writer : SecondWriter.Node
  observed : Samples
  sampled : Bool := false

@[coder_level 1] inductive Event where
  | sample (seen : Option Scope)
  | act (e : SecondWriter.Event)

-- Only new effects require live authority. A first answer or an already
-- owed held settlement is not a new launch. There is no perform edge here.
@[coder_level 1] def needs : Point → Bool
  | .paid | .sent _ => true
  | _ => false

@[coder_level 3] inductive Step : State → Event → State → Prop where
  | sample (s : State) (x : Option Scope) :
      Step s (.sample x) {s with observed := x :: s.observed, sampled := true}
  | act {s t e xs b} (edge : SecondWriter.Step p q s e t)
      (screen : needs s.2 = true → intact a xs = true) (fresh : needs s.2 = true → b = true) :
      Step ⟨s,xs,b⟩ (.act e) ⟨t,xs,false⟩

@[coder_invariant, coder_level 3] def Valid (s : State) :=
  Enrolled p q a ∧ SecondWriter.Valid p q s.writer ∧
  Lifecycle.Valid p.cfg.owner (life p q a s.writer.2) ∧ some a ∈ s.observed

-- Pre-effect assertions. In particular Scope integrity is not a validity
-- invariant: a changed observation is a reachable state with reduced rights.
@[coder_level 3] structure Access (d : Refresh.State) (xs : Samples) : Prop where
  enrolled : Enrolled p q a
  owner : Bridge.Owns p d a.lease
  descriptor : d.lock.evidence = some (a.lease,a.descriptor)
  source : (d.localView a.lease.process).saved = Bridge.seed p
  checked : ∃ es x o, Bridge.Trace p (Bridge.initial p) es (before p d) ∧
    Refresh.Event.refresh a.lease x o ∈ es.filterMap (Bridge.deskEvent p) ∧
    (o = .current ∨ o = .reloaded) ∧ x.sameId ∧ x.sameCwd
  seen : some a ∈ xs
  same : ∀ x ∈ xs, x = some a
  responses : a.route.protocol = .responses
  noShell : a.bash = false
  goal : (middle p q).goal.status = .active
  offered : SigilGoal.offer ((middle p q).goal.status == .active) a.bash = [.read,.update]
  denied : ∀ batch, SigilGoal.Tool.shell ∈ batch →
    SigilGoal.accepts (SigilGoal.offer ((middle p q).goal.status == .active) a.bash) batch = false

@[coder_level 3] theorem access {d i xs b} (ok : Valid p q a ⟨(d,i),xs,b⟩)
    (guarded : intact a xs = true) (on : (middle p q).goal.status = .active) :
    Access p q a d xs := by
  obtain ⟨enrolled,base,_,seen⟩ := ok
  have start : Launch p q d := base.1
  have own := (enter p q start).2.2.1
  have ⟨_,k,f,_,_,_,_,_,_,_,_,_,_,_,select⟩ := enrolled
  obtain ⟨_,shell,_,_,_,_,_,protocol⟩ := SigilSession.restricted _ select
  change a.bash = false at shell
  have tools := Continuation.scope (middle p q) on
  obtain ⟨es,history⟩ := start.1
  obtain ⟨x,o,mem,pass⟩ := (WriterStop.checked p history (enter p q start).1).2.2.1
  exact ⟨enrolled,by rw [k]; exact own,by rw [k,f]; exact own.2.1,
    by rw [k]; exact (opening p q a enrolled start).1,
    ⟨es,x,o,history,by rw [k]; exact mem,pass⟩,seen,(intact_iff a _).mp guarded,
    of_decide_eq_true protocol,shell,on,by rw [shell]; exact tools.1,by rw [shell]; exact tools.2⟩

-- State-indexed expected effect rejects a foreign binding even if a weaker
-- necessary condition in some child permits it. No destination parameter.
@[coder_level 3] def Required (d : Refresh.State) (xs : Samples) (e : SecondWriter.Event) : Point → Prop
  | .first => e = answer p q
  | .paid => e = deliver p q ∧ Access p q a d xs ∧
      Session.Permit p.cfg (middle p q) (.send (two p q)) ∧
      q.turn.events = Delivery.success p.cfg ⟨middle p q,a.view⟩
  | .sent l => e = reserve p q l ∧ Access p q a d xs ∧
      Selective.Offer p.cfg p.origin.supply (pending p q l) Selective.singleton (binding p q l)
  | .held l => e = settle p q l
  | .done _ => False

@[coder_level 3] def EffectAllowed (s : State) : Event → Prop
  | .sample _ => True
  | .act e => SecondWriter.Allowed p q s.writer e ∧
    Required p q a s.writer.1 s.observed e s.writer.2 ∧
    (needs s.writer.2 = true → s.sampled = true) ∧
    ∀ x, label p q a s.writer.2 = some x → Lifecycle.Allowed (life p q a s.writer.2) x.1 x.2

@[coder_level 3] def system : Machine State Event where
  init s := Enrolled p q a ∧ (SecondWriter.system p q).init s.writer ∧ s.observed = [some a] ∧ s.sampled = false
  step := Step p q a
  valid := Valid p q a
  permitted := EffectAllowed p q a

@[coder_level 3] def project : Projection (system p q a) (SecondWriter.system p q) where
  state := State.writer
  event | .sample _ => none | .act e => some e
  start := fun _ h => h.2.1
  simulate := by
    intro s e t hit
    change Step p q a s e t at hit
    cases hit with
    | sample => rfl
    | act edge => exact edge

@[coder_level 3] theorem required {s e t xs b} (ok : Valid p q a ⟨s,xs,b⟩)
    (edge : SecondWriter.Step p q s e t) (screen : needs s.2 = true → intact a xs = true) :
    Required p q a s.1 xs e s.2 := by
  cases edge with
  | answer | settle => rfl
  | deliver _ host grant =>
    have permit := (Session.ticket_spec p.cfg _ _ grant).1
    have order := (Turns.admitted p.cfg _ _ (paid_window p q ok.2.1.2.1) host).1
    have view := ok.1.2.2.2.2.2.2.2.2.1
    exact ⟨rfl,access p q a ok (screen rfl) permit.2.2.2.2.1,permit,by rw [view]; exact order⟩
  | @reserve d l _ complete =>
    have hist : History p q (.sent l) := ok.2.1.2.2
    have permit := (Session.ticket_spec p.cfg _ _ hist.2.2).1
    exact ⟨rfl,access p q a ok (screen rfl) permit.2.2.2.2.1,⟨rfl,complete⟩,⟨rfl,rfl⟩,rfl,rfl⟩

@[coder_level 3] theorem safe : Safe (system p q a) := by
  constructor
  · rintro ⟨⟨d,i⟩,xs,b⟩ ⟨policy,init,seen,_⟩
    change Launch p q d ∧ i = .first at init
    change xs = [some a] at seen
    obtain ⟨start,rfl⟩ := init
    exact ⟨policy,(SecondWriter.safe p q).initial _ ⟨start,rfl⟩,
      (opening p q a policy start).2.2.2.2,by simp [seen]⟩
  · intro s e t ok hit
    change Step p q a s e t at hit
    change Valid p q a s at ok
    cases hit with
    | sample => exact ⟨trivial,ok.1,ok.2.1,ok.2.2.1,List.mem_cons_of_mem _ ok.2.2.2⟩
    | act edge screen fresh =>
      obtain ⟨permit,next⟩ := (SecondWriter.safe p q).transition _ _ _ ok.2.1 edge
      obtain ⟨preserve,right⟩ := advance p q a edge ok.2.2.1
      exact ⟨⟨permit,required p q a ok edge screen,fresh,right⟩,ok.1,next,preserve,ok.2.2.2⟩

-- No host success, next ticket, future receipt update, or postcondition
-- in this screen. These are exactly the delivery checks on a reachable cut.
@[coder_level 3] def Ready (xs : Samples) (b : Bool) :=
  b = true ∧ intact a xs = true ∧
  SigilGoal.allowed (middle p q).goal (Session.gate p.cfg (middle p q)) = true ∧
  q.turn.events = Delivery.success p.cfg ⟨middle p q,a.view⟩

@[coder_level 3] theorem delivery {d xs b}
    (pre : Reachable (system p q a) ⟨(d,.paid),xs,b⟩) :
    let s : State := ⟨(d,.paid),xs,b⟩
    let e := Event.act (deliver p q)
    (EffectAllowed p q a s e ↔ Ready p q a xs b) ∧
    (Ready p q a xs b ↔ ∃ l, Step p q a s e ⟨(d,.sent l),xs,false⟩) := by
  intro s e
  have valid : Valid p q a s := (safe p q a).reachable pre
  have window := paid_window p q valid.2.1.2.1
  have extract : EffectAllowed p q a s e → Ready p q a xs b := by
    intro h
    have req : Required p q a d xs (deliver p q) .paid := h.2.1
    obtain ⟨_,live,permit,order⟩ := req
    obtain ⟨_,_,_,_,active,room,idle,run,cap⟩ := permit
    exact ⟨h.2.2.1 rfl,(intact_iff a xs).mpr live.same,
      by simp [SigilGoal.allowed,Session.gate,active,room,idle,run,cap],order⟩
  have construct : Ready p q a xs b → ∃ l, Step p q a s e ⟨(d,.sent l),xs,false⟩ := by
    rintro ⟨fresh,clean,allowed,order⟩
    have view := valid.1.2.2.2.2.2.2.2.2.1
    rw [view] at order
    have host : Turns.Delivered p.cfg (middle p q) q.turn := by
      have hit := Turns.enabled p.cfg _ q.turn.view q.turn.receipt allowed
      rw [← order] at hit
      exact hit
    obtain ⟨_,_,l,grant,_⟩ := Turns.admitted p.cfg _ _ window host
    exact ⟨l,.act (.deliver valid.2.1.1.2.1 host grant) (fun _ => clean) (fun _ => fresh)⟩
  have prior : (∃ l, Step p q a s e ⟨(d,.sent l),xs,false⟩) → EffectAllowed p q a s e := by
    rintro ⟨_,hit⟩
    exact (safe p q a).dispatch pre hit
  exact ⟨⟨extract,prior ∘ construct⟩,construct,extract ∘ prior⟩

-- A stale sample cannot be washed out by observing the earlier value again.
-- Samples have a writer stutter; actions preserve the observation history
-- and the desk, and consume the phase's sample.
@[coder_level 2] theorem frame {s e t} (h : Step p q a s e t) :
    t.writer.1 = s.writer.1 ∧ (∀ x ∈ s.observed, x ∈ t.observed) ∧
    match e with
    | .sample x => t.writer = s.writer ∧ t.observed = x :: s.observed ∧ t.sampled = true
    | .act _ => t.observed = s.observed ∧ t.sampled = false := by
  cases h with
  | sample => exact ⟨rfl,fun _ m => List.mem_cons_of_mem _ m,rfl,rfl,rfl⟩
  | act edge => exact ⟨(simulate p q edge).1.symm,fun _ m => m,rfl,rfl⟩

@[coder_level 1] abbrev Trace := Execution (system p q a) (fun e => [e])

@[coder_level 2] theorem retained {s es t} (path : Trace p q a s es t) :
    t.writer.1 = s.writer.1 ∧ ∀ x ∈ s.observed, x ∈ t.observed := by
  induction path with
  | nil => exact ⟨rfl,fun _ m => m⟩
  | cons hit _ ih =>
    have f := frame p q a hit
    exact ⟨ih.1.trans f.1,fun x m => ih.2 x (f.2.1 x m)⟩

@[coder_level 3] theorem invalidated {s es t x} (path : Trace p q a s es t)
    (seen : x ∈ s.observed) (bad : x ≠ some a) (newWork : needs t.writer.2 = true)
    (e : SecondWriter.Event) :
    ¬ EffectAllowed p q a t (.act e) ∧ ∀ u, ¬ Step p q a t (.act e) u := by
  have held := (retained p q a path).2 x seen
  have stale : intact a t.observed ≠ true := fun h => bad ((intact_iff a _).mp h x held)
  constructor
  · intro ok
    have req := ok.2.1
    cases h : t.writer.2 <;> rw [h] at newWork req <;> try cases newWork
    all_goals exact bad (req.2.1.same x held)
  · intro u hit
    cases hit with
    | act _ screen => exact stale (screen newWork)

-- Debt survives loss of consent. This concerns only the original held
-- writer and the frozen posting; there is no new execution or publication.
@[coder_level 3] theorem debt {d l xs b}
    (pre : Reachable (system p q a) ⟨(d,.held l),xs,b⟩) :
    Step p q a ⟨(d,.held l),xs,b⟩ (.act (settle p q l)) ⟨(d,.done l),xs,false⟩ ∧
    Posted p q d l ∧ ∀ e t, Step p q a ⟨(d,.held l),xs,b⟩ (.act e) t →
      e = settle p q l ∧ t = ⟨(d,.done l),xs,false⟩ := by
  have base : Reachable (SecondWriter.system p q) (d,.held l) := (project p q a).reachable pre
  obtain ⟨edge,book,unique⟩ := finish p q base
  refine ⟨.act edge (by simp [needs]) (by simp [needs]),book,?_⟩
  intro e t h
  cases h with
  | act hit =>
    obtain ⟨rfl,rfl⟩ := unique _ _ hit
    exact ⟨rfl,rfl⟩

-- The delivery is a new dispatch in the same lifecycle, not a new run.
-- Old versions cannot be used for the live pending slot, and reply 1
-- remains retired through arbitrary later lifecycle events.
@[coder_level 3] theorem keyed {d l xs b}
    (pre : Reachable (system p q a) ⟨(d,.sent l),xs,b⟩) (r : Session.Receipt)
    (later : List (Lifecycle.Event Session.Receipt)) :
    let s := life p q a (.sent l)
    let old : Lifecycle.Reply Session.Receipt := ⟨Lifecycle.key (life p q a .first),r⟩
    let u := Lifecycle.run AccountedGoal.decode s later
    Lifecycle.key s = ⟨p.cfg.owner,a.version,a.priorRun+1,2⟩ ∧
    (∀ k : Lifecycle.Key, (Lifecycle.receive AccountedGoal.decode s ⟨k,r⟩).1 = .settled ↔
      k = ⟨p.cfg.owner,a.version,a.priorRun+1,2⟩) ∧
    Lifecycle.receive AccountedGoal.decode u old = (.stale,u) ∧ Lifecycle.accepted u (.reply old) = [] := by
  intro s old u
  have ok : Lifecycle.Valid p.cfg.owner s := ((safe p q a).reachable pre).2.2.1
  have eq : Lifecycle.key s = ⟨p.cfg.owner,a.version,a.priorRun+1,2⟩ := by
    rw [← ok.1]; rfl
  have dead : Lifecycle.Retired s old.key := .inr (.inr (.inr ⟨rfl,.inl (by exact Nat.lt_succ_self 1)⟩))
  refine ⟨eq,?_,Lifecycle.no_late AccountedGoal.decode ok later old dead⟩
  intro k
  rw [(Lifecycle.decision AccountedGoal.decode s ⟨k,r⟩).1,eq]
  exact and_iff_right (show s.pending = true from rfl)

-- External observations are not a Refresh.Step on the held desk. These
-- tests explain which observations could not be reused by this segment.
@[coder_level 0] def record (stamp : Nat) : Stale.Record := ⟨⟨a.terminal.session,a.cwd⟩,stamp⟩

@[coder_level 2] theorem fast (seen : Scope) (stamp : Nat) :
    let probe := Stale.sample (record a stamp) (record seen stamp)
    Refresh.check false probe = .current ↔
      seen.terminal.session = a.terminal.session ∧ seen.cwd = a.cwd := by
  dsimp only
  rw [(Stale.fast_path (record a stamp) (record seen stamp) rfl).2.2]
  simp [record]

-- Even an unchanged route may start a different provider conversation.
@[coder_level 3] theorem rotated (old : Connection.State) (bound : a.route = endpoint old)
    (force : Bool) :
    let now := Refresh.reconnect old old.route
    Refresh.check force (Refresh.recheck old now) = .reloaded ∧
    now.route = old.route ∧ {a with route := endpoint now} ≠ a := by
  intro now
  obtain ⟨bump,same,check⟩ := Refresh.rotation old old.route force
  refine ⟨check.trans (by simp),same,?_⟩
  intro eq
  have miss : now.epoch = a.route.conversation := congrArg (fun x : Scope => x.route.conversation) eq
  rw [bound] at miss
  exact Nat.succ_ne_self _ (bump.symm.trans miss)

-- A successful edit may preserve the label while advancing its revision.
-- This compares two enrollments, not an accepted concurrent edit.
@[coder_level 3] theorem edited (width : Nat) (ok : 0 < width ∧ width ≤ 4000) :
    let old := parked p a
    let v := Lifecycle.command old (.edit (some ⟨p.cfg.objective,width⟩)) {}
    v.1 = .saved ∧ v.2.goal = old.goal ∧ {a with version := v.2.revision} ≠ a := by
  intro old v
  have saved : v.1 = .saved := by
    simp [v,old,parked,Lifecycle.command,Lifecycle.Text.ok,ok,Bridge.seed,Lifecycle.store]
  have effect := Lifecycle.edits (s := old) rfl (g := (Bridge.seed p).state.goal) rfl
    ⟨p.cfg.objective,width⟩ {}
  have bump : v.2.revision = a.version + 1 := effect.2.2.2 (.inr saved)
  exact ⟨saved,(effect.2.2.1 saved).2,fun eq =>
    Nat.succ_ne_self _ (bump.symm.trans (congrArg Scope.version eq))⟩

-- The retained graph never acquires authority from a persisted Bash grant.
@[coder_level 3] theorem graph_off (grants : BashGrants.Grants) (identity : Nat) (revoke : Bool)
    (on : (middle p q).goal.status = .active) :
    let choice := SigilSession.graphSelection a.terminal.session identity revoke
    SigilGoal.offer ((middle p q).goal.status == .active) (BashGrants.enabled grants choice) =
      [.read,.update] ∧ ∀ batch, SigilGoal.Tool.shell ∈ batch →
        SigilGoal.accepts (SigilGoal.offer true (BashGrants.enabled grants choice)) batch = false := by
  intro choice
  rw [show BashGrants.enabled grants choice = false from (SigilSession.grant_isolation ..).1]
  simpa [Continuation.tools,on] using Continuation.scope (middle p q) on

-- Full writer success is attainable with an independently supplied sample
-- at each new effect. The last missing observation is deliberate.
@[coder_level 0] def pair (l : Sigil.Ledger) : List Event :=
  [.act (answer p q),.sample (some a),.act (deliver p q),.sample (some a),
   .act (reserve p q l),.sample none,.act (settle p q l)]

@[coder_level 3] theorem productive {d} (policy : Enrolled p q a) (start : Launch p q d)
    (text : q.text.update = .progress)
    (host : Turns.Delivered p.cfg (middle p q) q.turn) (tool : q.turn.receipt.update = .complete) :
    ∃ l, Trace p q a ⟨(d,.first),[some a],false⟩ (pair p q a l)
      ⟨(d,.done l),[none,some a,some a,some a],false⟩ ∧
      Bound p q d l ∧ Posted p q d l := by
  obtain ⟨l,_,held,_⟩ := hold p q start text host tool
  have grant : Session.ticket p.cfg (middle p q) = some l :=
    ((SecondWriter.safe p q).reachable held).2.2.2.1.2
  have beginRun : Reachable (system p q a) ⟨(d,.first),[some a],false⟩ :=
    .start ⟨policy,⟨start,rfl⟩,rfl,rfl⟩
  have paid : Step p q a ⟨(d,.first),[some a],false⟩ (.act (answer p q))
      ⟨(d,.paid),[some a],false⟩ := .act (.answer start.2.1 text) (by simp [needs]) (by simp [needs])
  have sent : Step p q a ⟨(d,.paid),[some a,some a],true⟩ (.act (deliver p q))
      ⟨(d,.sent l),[some a,some a],false⟩ :=
    .act (.deliver start.2.1 host grant) (by simp [intact]) (fun _ => rfl)
  have reserveStep : Step p q a ⟨(d,.sent l),[some a,some a,some a],true⟩ (.act (reserve p q l))
      ⟨(d,.held l),[some a,some a,some a],false⟩ :=
    .act (.reserve start.2.1 tool) (by simp [intact]) (fun _ => rfl)
  have loss : Reachable (system p q a) ⟨(d,.held l),[none,some a,some a,some a],true⟩ :=
    .next (.next (.next (.next (.next (.next beginRun paid) (Step.sample _ (some a))) sent)
      (Step.sample _ (some a))) reserveStep) (Step.sample _ none)
  obtain ⟨pay,done,_⟩ := debt p q a loss
  exact ⟨l,.cons paid (.cons (Step.sample _ (some a)) (.cons sent (.cons (Step.sample _ (some a))
    (.cons reserveStep (.cons (Step.sample _ none) (.cons pay .nil)))))),bound p q held,done⟩

-- Real admission is possible on precisely the same paid writer where a
-- missing probe or an observed change (even if restored) precludes it.
@[coder_level 3] theorem discriminator {d} (policy : Enrolled p q a) (start : Launch p q d)
    (text : q.text.update = .progress) (host : Turns.Delivered p.cfg (middle p q) q.turn)
    (x : Option Scope) (other : x ≠ some a) :
    let initial : State := ⟨(d,.paid),[some a],false⟩
    let good : State := ⟨(d,.paid),[some a,some a],true⟩
    let restored : State := ⟨(d,.paid),[some a,x,some a],true⟩
    let ask := Event.act (deliver p q)
    Reachable (system p q a) initial ∧ ¬EffectAllowed p q a initial ask ∧
    Reachable (system p q a) good ∧ (∃ t, Step p q a good ask t) ∧
    Reachable (system p q a) restored ∧ SecondWriter.Allowed p q restored.writer (deliver p q) ∧
    ¬EffectAllowed p q a restored ask ∧ ∀ t, ¬Step p q a restored ask t := by
  intro initial good restored ask
  have i : Reachable (system p q a) ⟨(d,.first),[some a],false⟩ :=
    .start ⟨policy,⟨start,rfl⟩,rfl,rfl⟩
  have paid : Reachable (system p q a) initial :=
    .next i (Step.act (.answer start.2.1 text) (by simp [needs]) (by simp [needs]))
  have yes : Reachable (system p q a) good := .next paid (Step.sample initial (some a))
  have no : Reachable (system p q a) restored :=
    .next (.next paid (Step.sample initial x)) (Step.sample _ (some a))
  obtain ⟨_,_,l,grant,_⟩ := Turns.admitted p.cfg _ _ (progress p q start text).2 host
  have child : SecondWriter.Step p q (d,.paid) (deliver p q) (d,.sent l) :=
    .deliver start.2.1 host grant
  have allow := (SecondWriter.safe p q).dispatch (progress p q start text).1 child
  refine ⟨paid,fun h => Bool.false_ne_true (h.2.2.1 rfl),yes,
    ⟨_,.act child (by simp [intact]) (fun _ => rfl)⟩,no,allow,?_⟩
  exact invalidated p q a (s := restored) .nil (by simp [restored]) other rfl _

namespace Controls

@[coder_level 1] def profile := Example.profile true
@[coder_level 1] def plan : Plan :=
  {Example.plan with turn := ⟨173,Delivery.success Mixed.cfg ⟨Mixed.progress,173⟩,Mixed.finalReply⟩}
@[coder_level 1] def registered : Scope :=
  {terminal := ⟨101,103,107,109⟩,cwd := 113,route := ⟨127,.responses,131,false,137⟩,
   model := 5,lease := ⟨7,1⟩,descriptor := ⟨3,41⟩,refresh := 139,grantEpoch := 149,
   owner := 17,run := 42,priorRun := 151,version := 157,objective := 8,view := 173,submitted := 9,
   interactive := true,acp := false,agent := false,bash := false,goalGrant := true}

@[coder_level 3] theorem eligible : Enrolled profile plan registered := by
  simp [Enrolled,request,profile,plan,registered,Example.profile,Example.plan,Mixed.cfg,
    Mixed.origin,Session.fixture,SigilSession.admit]

@[coder_level 0] def changes : List (Option Scope) :=
  [none,some {registered with grantEpoch := 150},some {registered with refresh := 140},
   some {registered with terminal := {registered.terminal with workspace := 108}},
   some {registered with terminal := {registered.terminal with session := 102}},
   some {registered with terminal := {registered.terminal with directory := 104}},
   some {registered with terminal := {registered.terminal with connection := 110}},
   some {registered with route := {registered.route with conversation := 138}},
   some {registered with route := {registered.route with service := 128}},
   some {registered with version := 158},some {registered with run := 43},some {registered with priorRun := 152},
   some {registered with bash := true},some {registered with goalGrant := false},some {registered with model := 6},
   some {registered with lease := ⟨7,2⟩},some {registered with descriptor := ⟨3,42⟩},
   some {registered with view := 174},some {registered with submitted := 10}]

@[coder_level 1] theorem distinct : ∀ x ∈ changes, x ≠ some registered := by decide

@[coder_level 4] theorem witness :
    ∃ d l, Launch profile plan d ∧ Trace profile plan registered ⟨(d,.first),[some registered],false⟩
      (pair profile plan registered l) ⟨(d,.done l),[none,some registered,some registered,some registered],false⟩ ∧
      Bound profile plan d l ∧ Posted profile plan d l ∧
      ∀ x ∈ changes,
        let stale : State := ⟨(d,.paid),[some registered,x,some registered],true⟩
        Reachable (system profile plan registered) stale ∧
        SecondWriter.Allowed profile plan stale.writer (deliver profile plan) ∧
        ¬EffectAllowed profile plan registered stale (.act (deliver profile plan)) ∧
        ∀ t, ¬Step profile plan registered stale (.act (deliver profile plan)) t := by
  obtain ⟨d,start⟩ := acquire profile plan rfl rfl
  have host : Turns.Delivered profile.cfg (middle profile plan) plan.turn :=
    Turns.enabled Mixed.cfg Mixed.progress 173 Mixed.finalReply rfl
  obtain ⟨l,path,held,posted⟩ := productive profile plan registered eligible start rfl host rfl
  refine ⟨d,l,start,path,held,posted,?_⟩
  intro x mem
  exact (discriminator profile plan registered eligible start rfl host x (distinct x mem)).2.2.2.2

-- A coherently substituted workspace is not detectable from the child
-- writer. Its association with the selected desk must come from outside.
@[coder_level 3] theorem external_root (w : Nat) (other : w ≠ registered.terminal.workspace) :
    let moved := {registered with terminal := {registered.terminal with workspace := w}}
    Enrolled profile plan moved ∧ intact moved [some moved] = true ∧
    Refresh.check false (Stale.sample (record registered 31) (record moved 31)) = .current ∧
    intact registered [some moved] = false := by
  intro moved
  have diff : moved ≠ registered := fun h => other (congrArg (fun a : Scope => a.terminal.workspace) h)
  exact ⟨eligible,by simp [intact],(fast registered moved 31).mpr ⟨rfl,rfl⟩,by simp [intact,diff]⟩

end Controls

@[coder_level 3] theorem resample {d xs l} (hit : Step p q a ⟨(d,.paid),xs,true⟩
    (.act (deliver p q)) ⟨(d,.sent l),xs,false⟩) :
    let sent : State := ⟨(d,.sent l),xs,false⟩
    intact a xs = true ∧ ¬EffectAllowed p q a sent (.act (reserve p q l)) ∧
    (∀ e t, ¬Step p q a sent (.act e) t) ∧
    (q.turn.receipt.update = .complete → Step p q a ⟨(d,.sent l),some a :: xs,true⟩
      (.act (reserve p q l)) ⟨(d,.held l),some a :: xs,false⟩) := by
  intro sent
  cases hit with
  | act edge screen =>
    have clean := screen rfl
    refine ⟨clean,fun h => Bool.false_ne_true (h.2.2.1 rfl),?_,?_⟩
    · intro e t h
      unfold sent at h
      cases h with
      | act _ _ fresh => exact Bool.false_ne_true (fresh rfl)
    · intro tool
      cases edge with
      | deliver ready =>
        exact .act (.reserve ready tool) (fun _ => by simp [intact] at clean ⊢; exact clean) (fun _ => rfl)

end Coder.System.PairAuthority
