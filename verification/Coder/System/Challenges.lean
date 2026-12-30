import Coder.System.Slice

/-! Independent challenges to the foreground slice, not implementation evidence.
In particular the disk projection and the whole down phase are not synonymous. -/
namespace Coder.System.Challenges
open Session Recovery Slice
variable (c : Config)

theorem live {s : State} (h : Reachable (machine c) s) : Reachable (system c) (.live s) := by
  induction h with
  | start init => exact .start ⟨_,init,rfl⟩
  | @next s e t _ hit ih => exact .next ih (Step.accept (e := e) hit)

-- There is no check here of where the receipt, stamp or base came from.
theorem down (j : Job) (k : Cut) (res : Reserved c j) :
    Reachable (system c) (.down j k (interrupt j k)) := by
  obtain ⟨rfl,h,owed⟩ := res
  exact .next (live _ h.1) (Step.crash (r := j.receipt) (stamp := j.stamp)
    (base := j.base) (cut := k) owed rfl)

-- Valid is exact for these phase constructors. It includes *session*
-- reachability, but this converse constructs actual slice reachability.
@[coder_level 4] theorem valid_iff (p : Phase) : Valid c p ↔ Reachable (system c) p := by
  refine ⟨?_,(safe_slice c).reachable⟩
  intro h
  cases p with
  | live s => exact live c h.1
  | down j k d => obtain ⟨res,rfl⟩ := h; exact down c j k res
  | stopped j k d =>
    obtain ⟨res,rfl,_⟩ := h
    rw [← normalize]
    exact .next (down c j k res) Step.recover

-- Universal safety alone is vacuous for inadmissible configurations.
-- For every admissible config at least the submitted state is valid.
@[coder_level 4] theorem inhabited_iff : (∃ p, Valid c p) ↔ Admissible c := by
  constructor
  · rintro ⟨p,valid⟩
    have reach := (valid_iff c p).mp valid
    clear valid
    induction reach with
    | start h => obtain ⟨_,⟨_,ok⟩,_⟩ := h; exact ok
    | next _ _ ih => exact ih
  · intro ok
    exact ⟨.live (initial c),active c (.start ⟨rfl,ok⟩)⟩

@[coder_level 4] theorem empty_budget : Safe (system (Session.fixture 0)) ∧
    ¬ ∃ p, Valid (Session.fixture 0) p := by
  refine ⟨safe_slice _,?_⟩
  rw [inhabited_iff]
  simp [Admissible,Session.fixture,Option.mem_def]

-- No finite suffix can reopen a reachable stopped phase for new work,
-- suppress a .recover label, or change the job or either ledger.
@[coder_level 2] theorem stopped_suffix {j k d actions q} (reach : Reachable (system c) (.stopped j k d))
    (run : Slice.Trace c (.stopped j k d) actions q) :
    q = .stopped j k d ∧ actions = List.replicate actions.length .recover := by
  induction actions generalizing q with
  | nil => cases run; exact ⟨rfl,rfl⟩
  | cons a xs ih =>
    cases run with
    | cons hit tail =>
      obtain ⟨rfl,rfl,_⟩ := closed c reach hit
      obtain ⟨same,log⟩ := ih tail
      exact ⟨same,by rw [List.length_cons,List.replicate_succ]; exact congrArg (List.cons _) log⟩

-- A validator refusal really excludes permission to dispatch the event,
-- rather than just authorizing the recording of a refusal.
theorem no_permission {s : State} {e : Session.Event} {q : Phase}
    (reach : Reachable (system c) (.live s)) (hit : Step c (.live s) (.reject e) q) :
    q = .live s ∧ ¬ Permit c s e := by
  have active : Active c s := (safe_slice c).reachable reach
  cases hit with
  | reject miss =>
    refine ⟨rfl,fun permit => ?_⟩
    cases e with
    | send id =>
      obtain ⟨rfl,_,idle,_,goal,room,queue,cancel,allow⟩ := permit
      have openGate : ¬ Progress.Denial c s := by
        intro reason; cases reason <;> grind
      obtain ⟨l,grant⟩ := Option.isSome_iff_exists.mp (Progress.available c active.1 idle openGate)
      simp [step,grant] at miss
    | post id r =>
      obtain ⟨pending,rfl,_⟩ := permit
      simp [step,pending] at miss
    | _ => contradiction

-- The slice does not contain the intermediate host milestones. This
-- direction embeds the genuine stable controller execution in its live part.
theorem lift_run {s t : State} {es : List Session.Event}
    (run : Execution (machine c) (fun e => [e]) s es t) :
    Slice.Trace c (.live s) (es.map Action.accept) (.live t) := by
  induction run with
  | nil => exact .nil
  | @cons a e b xs u hit _ ih => exact Slice.cons c (.accept (e := e) hit) ih

@[coder_level 3] theorem stable_window {s v} (h : Delivery.Settled c ⟨s,v⟩) :
    Reachable (system c) (.live s) ∧
    ((Progress.Stopped c s v ∧ ∀ id, Step c (.live s) (.reject (.send id)) (.live s)) ∨
      ∀ r, Progress.Successor c s v r ∧
        Slice.Trace c (.live s) [.accept (.send (fresh c s)),.accept (.post (fresh c s) r)]
          (.live (Turns.next c s ⟨v,Delivery.success c ⟨s,v⟩,r⟩))) := by
  refine ⟨live c h.1,?_⟩
  rcases Progress.window c h with stopped | next
  · exact .inl ⟨stopped,fun id => .reject (stopped.send id)⟩
  · exact .inr fun r => ⟨next r,lift_run c (next r).2.2.1⟩

-- The visit is fixed. The receipt, stamp and journal prefix are parameters
-- of the crash action, not consequences of visit authority.
@[coder_level 4] theorem arbitrary_payload {s : State} (start : Reachable (machine c) s)
    (owed : s.pending = true) (r : Receipt) (stamp : Nat) (base : Journal.Ledger) (k : Cut) :
    let j := Job.mk c s r stamp base
    Allowed c (.live s) (.crash (fresh c s) r stamp base k) ∧
    Reachable (system c) (.down j k (interrupt j k)) ∧
    Reachable (system c) (.stopped j k (settled j k)) := by
  intro j
  have crash : Step c (.live s) (.crash (fresh c s) r stamp base k)
      (.down j k (interrupt j k)) := .crash owed rfl
  have reach := live c start
  have lost : Reachable (system c) (.down j k (interrupt j k)) := .next reach crash
  refine ⟨(safe_slice c).dispatch reach crash,lost,?_⟩
  rw [← normalize]
  exact .next lost Step.recover

@[coder_level 1] theorem wrong_key {s : State} {id : Sigil.Visit} (wrong : id ≠ fresh c s)
    (r : Receipt) (stamp : Nat) (base : Journal.Ledger) (k : Cut) (q : Phase) :
    ¬ Allowed c (.live s) (.crash id r stamp base k) ∧
    ¬ Step c (.live s) (.crash id r stamp base k) q := by
  refine ⟨fun h => wrong h.2.1,?_⟩
  intro bad
  cases bad with
  | crash _ same => exact wrong same

-- Same run, source, visit, stamp, base, cut and Disk; change only reported
-- output by one. Job carries information absent from the Disk projection.
@[coder_level 4] theorem disk_alone :
    let a := Recovery.fixture
    let b := {a with receipt := {a.receipt with output := some 8}}
    let cfg := a.config
    let d := interrupt a .reserved
    let x := reopen a d
    let y := reopen b d
    interrupt b .reserved = d ∧
    Reachable (system cfg) (.down a .reserved d) ∧
    Reachable (system cfg) (.down b .reserved d) ∧
    Reachable (system cfg) (.stopped a .reserved x) ∧
    Reachable (system cfg) (.stopped b .reserved y) ∧
    x.session.goal.used = 27 ∧ y.session.goal.used = 28 ∧ x ≠ y := by
  intro a b cfg d x y
  have ra := (arbitrary_payload cfg Recovery.witnesses.1 Recovery.witnesses.2.1
    a.receipt a.stamp a.base .reserved).2.1
  have rb := (arbitrary_payload cfg Recovery.witnesses.1 Recovery.witnesses.2.1
    b.receipt b.stamp b.base .reserved).2.1
  refine ⟨rfl,ra,rb,.next ra Step.recover,.next rb Step.recover,rfl,rfl,?_⟩
  intro eq
  have bad : 27 = 28 := congrArg (fun z => z.session.goal.used) eq
  contradiction

-- At a committed cut, recovery permission refers to the historical source,
-- NOT a second authorization to post on the already debited session.
@[coder_level 4] theorem historical :
    let j := Recovery.fixture
    let cfg := j.config
    let d := interrupt j .debited
    let key := fresh cfg j.source
    Reachable (system cfg) (.down j .debited d) ∧
    Allowed cfg (.down j .debited d) .recover ∧ d.pending = true ∧
    d.session.pending = false ∧ ¬ Permit cfg d.session (.post key j.receipt) ∧
    d.session.bill = (reopen j d).session.bill ∧ (reopen j d).billing.entries = 1 := by
  intro j cfg d key
  have lost : Reachable (system cfg) (.down j .debited d) :=
    down cfg j _ ⟨rfl,active _ Recovery.witnesses.1,rfl⟩
  refine ⟨lost,(safe_slice cfg).dispatch lost Step.recover,rfl,rfl,?_,rfl,rfl⟩
  intro permit
  have bad : false = true := permit.1
  contradiction

-- Counterexample to dropping reachability from closed. The raw constructor
-- .again accepts a noncanonical stopped state and changes it on recovery.
@[coder_level 2] theorem fake_stop :
    let j := Recovery.fixture
    let cfg := j.config
    let d := interrupt j .reserved
    let p := Phase.stopped j .reserved d
    let q := Phase.stopped j .reserved (reopen j d)
    Step cfg p .recover q ∧ ¬ Allowed cfg p .recover ∧ p ≠ q ∧
    ¬ Valid cfg p ∧ ¬ Reachable (system cfg) p := by
  intro j cfg d p q
  have denied : ¬ Allowed cfg p .recover := by
    intro h
    have bad : true = false := h.1
    contradiction
  have impossible : ¬ Reachable (system cfg) p := fun h =>
    denied ((safe_slice cfg).dispatch h Step.again)
  refine ⟨.again,denied,?_,fun h => impossible ((valid_iff cfg p).mp h),impossible⟩
  intro eq
  have bad : true = false := congrArg (fun d : Disk => d.pending) (Phase.stopped.inj eq).2.2
  contradiction

-- Even the local stopped-phase permission test cannot replace reachability.
-- Reinstate a receipt after settlement: .again clears it, changing the disk.
@[coder_level 2] theorem allowed_fake :
    let j := Recovery.fixture
    let cfg := j.config
    let original := settled j .debited
    let d := {original with billing := {original.billing with receipt := true}}
    let p := Phase.stopped j .debited d
    let q := Phase.stopped j .debited (reopen j d)
    Allowed cfg p .recover ∧ Step cfg p .recover q ∧ p ≠ q ∧ ¬ Reachable (system cfg) p := by
  intro j cfg original d p q
  have different : p ≠ q := by
    intro eq
    have bad : true = false := congrArg (fun disk : Disk => disk.billing.receipt)
      (Phase.stopped.inj eq).2.2
    contradiction
  have hit : Step cfg p .recover q := .again
  refine ⟨⟨rfl,rfl,by decide⟩,hit,different,fun reach => ?_⟩
  exact different (closed cfg reach hit).2.1.symm

-- The validator preserves refusals for a fixed proposal list. Merely checking
-- that a supplied trace is legal and reaches the right endpoint cannot detect
-- erased refusals. Nor is there a reject transition once stopped.
@[coder_level 4] theorem refusal_scope :
    let j := Recovery.fixture
    let cfg := j.config
    let s := initial cfg
    let e := Event.send (fresh cfg s)
    let pending := Phase.live j.source
    let done := Phase.stopped j .recorded (settled j .recorded)
    (system cfg).init (.live s) ∧ Reachable (system cfg) done ∧
    Slice.Trace cfg (.live s) [.accept e,.reject e,.reject e] pending ∧
    Slice.Trace cfg (.live s) [.accept e] pending ∧
    Allowed cfg pending (.reject e) ∧ ¬ Allowed cfg pending (.accept e) ∧
    (∀ q, ¬ Step cfg (.live s) (.reject e) q) ∧
    (∀ q, ¬ Step cfg done (.reject e) q) := by
  intro j cfg s e pending done
  have start : (system cfg).init (.live s) := Slice.witnesses.1
  have sent : Step cfg (.live s) (.accept e) pending := .accept rfl
  have reach : Reachable (system cfg) pending := .next (.start start) sent
  have refusal : Step cfg pending (.reject e) pending := .reject rfl
  have closedRun := (arbitrary_payload cfg Recovery.witnesses.1 Recovery.witnesses.2.1
    j.receipt j.stamp j.base .recorded).2.2
  refine ⟨start,closedRun,Slice.cons cfg sent (Slice.cons cfg refusal (Slice.cons cfg refusal .nil)),
    Slice.cons cfg sent .nil,(safe_slice cfg).dispatch reach refusal,
    (no_permission cfg reach refusal).2,?_,?_⟩
  · intro q bad
    have impossible : ∀ t, ¬ (machine cfg).step s e t := (safe_slice cfg).dispatch (.start start) bad
    exact impossible j.source rfl
  · intro q bad; unfold done at bad; cases bad

-- A completed live answer blocks continuation but is not the absorbing
-- recovery phase. New input can still change its state.
@[coder_level 3] theorem completed_live :
    let j := Recovery.fixture
    let cfg := j.config
    let s := posted cfg j.source j.receipt
    Reachable (system cfg) (.live s) ∧ s.goal.status = .complete ∧ s.queued = false ∧
    Step cfg (.live s) (.accept .enqueue) (.live {s with queued := true}) ∧
    (∀ id, Step cfg (.live s) (.reject (.send id)) (.live s)) := by
  intro j cfg s
  have hit : step cfg j.source (.post (fresh cfg j.source) j.receipt) = some s := rfl
  have done := Delivery.from_post cfg Recovery.witnesses.1 hit 1
  have stop := Progress.stopped cfg done (.goal (by decide))
  exact ⟨live cfg done.1,rfl,rfl,.accept rfl,fun id => .reject (stop.send id)⟩

-- The view generation is a host parameter. Two legal host windows with
-- different finish records project to precisely the same live actions.
@[coder_level 3] theorem views_erased :
    let cfg := Delivery.config 2
    let s := (Delivery.answer 2 false).session
    let round := fun v => Turns.Round.mk v (Delivery.success cfg ⟨s,v⟩) (measured .complete)
    let id := fresh cfg s
    let es := [Action.accept (.send id),.accept (.post id (measured .complete))]
    Reachable (system cfg) (.live s) ∧
    (round 17).events ≠ (round 18).events ∧
    Turns.next cfg s (round 17) = Turns.next cfg s (round 18) ∧
    ∀ v, Turns.Delivered cfg s (round v) ∧
      Slice.Trace cfg (.live s) es (.live (Turns.next cfg s (round v))) := by
  intro cfg s round id es
  have start : Delivery.Settled cfg ⟨s,1⟩ := Delivery.witnesses.1
  have grant : (ticket cfg s).isSome = true := rfl
  refine ⟨live cfg start.1,by decide,rfl,fun v => ?_⟩
  have ready : Delivery.Settled cfg ⟨s,v⟩ := start
  rcases (stable_window cfg ready).2 with stop | next
  · simp [stop.1.graph] at grant
  · exact ⟨(next (measured .complete)).1.1,(next (measured .complete)).2⟩

end Coder.System.Challenges
