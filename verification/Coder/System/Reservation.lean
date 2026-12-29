import Coder.System.Image

/-! One logical writer. An explicit reservation freezes the complete normalized
receipt before either live settlement or a crash. The receipt's authenticity,
stamp allocation and reliable persistence are environmental assumptions. -/
namespace Coder.System.Reservation
open Session Recovery

@[coder_level 1] structure Binding where
  id : Sigil.Visit
  receipt : Receipt
  stamp : Nat
  base : Journal.Ledger

@[coder_level 0] def Binding.job (b : Binding) (c : Config) (s : State) : Job :=
  ⟨c,s,b.receipt,b.stamp,b.base⟩

@[coder_level 0] def Binding.post (b : Binding) := Event.post b.id b.receipt

-- The same observable alphabet on both sides. A rejected crash proposal
-- is a failed validation, not a second physical crash.
@[coder_level 1] inductive Action where
  | accept (e : Event)
  | reject (e : Event)
  | reserve (b : Binding)
  | settle (b : Binding)
  | crash (b : Binding) (cut : Cut)
  | refuseCrash (offered : Binding) (cut : Cut)
  | recover

-- No direct post bypasses a reservation, including on the successful path.
@[coder_level 1] def Direct : Event → Prop
  | .post .. => False
  | _ => True

-- Specification: pair the existing Slice phase with a one-slot monitor.
-- The monitor checks identity independently of the disk projection.
@[coder_level 1] inductive Slot : Option Binding → Action → Option Binding → Prop where
  | accept {e} : Direct e → Slot none (.accept e) none
  | reject {e} : Slot none (.reject e) none
  | reserve {b} : Slot none (.reserve b) (some b)
  | settle {b} : Slot (some b) (.settle b) none
  | crash {b k} : Slot (some b) (.crash b k) none
  | refuse {b x k} : x ≠ b → Slot (some b) (.refuseCrash x k) (some b)
  | recover : Slot none .recover none

-- Only the Slice component stutters on the two additional observations.
-- This map is NOT the observation function of the refinement.
@[coder_level 1] def underlying : Action → Option Slice.Action
  | .accept e => some (.accept e)
  | .reject e => some (.reject e)
  | .settle b => some (.accept b.post)
  | .crash b k => some (.crash b.id b.receipt b.stamp b.base k)
  | .recover => some .recover
  | .reserve _ | .refuseCrash .. => none

variable (c : Config)

inductive Effect : Slice.Phase → Action → Slice.Phase → Prop where
  | delegated {p q a e} : underlying a = some e → Slice.Step c p e q → Effect p a q
  | reserve {p b q} : Slice.Step c p (.accept b.post) q → Effect p (.reserve b) p
  | refuse {p x k} : Effect p (.refuseCrash x k) p

def permission (p : Slice.Phase) (a : Action) : Prop :=
  match underlying a with
  | some e => Slice.Allowed c p e
  | none => match a with
    | .reserve b => Slice.Allowed c p (.accept b.post)
    | .refuseCrash .. => True
    | _ => False

@[coder_level 1] abbrev View := Slice.Phase × Option Binding

@[coder_invariant] def Consistent (v : View) : Prop :=
  Slice.Valid c v.1 ∧ ∀ b, v.2 = some b → Slice.Allowed c v.1 (.accept b.post)

def Allowed (v : View) (a : Action) :=
  permission c v.1 a ∧ ∃ slot, Slot v.2 a slot

def augmented : Machine View Action where
  init := fun v => (Slice.system c).init v.1 ∧ v.2 = none
  step := fun v a u => Effect c v.1 a u.1 ∧ Slot v.2 a u.2
  valid := Consistent c
  permitted := Allowed c

theorem effect_safe {p q a} (valid : Slice.Valid c p) (hit : Effect c p a q) :
    permission c p a ∧ Slice.Valid c q := by
  cases hit with
  | delegated eq step =>
    unfold permission; rw [eq]
    exact (Slice.safe_slice c).transition _ _ _ valid step
  | reserve post => exact ⟨((Slice.safe_slice c).transition _ _ _ valid post).1,valid⟩
  | refuse => exact ⟨trivial,valid⟩

theorem augmented_safe : Safe (augmented c) := by
  constructor
  · rintro v ⟨start,empty⟩
    exact ⟨(Slice.safe_slice c).initial _ start,by simp [empty]⟩
  · rintro ⟨p,i⟩ a ⟨q,j⟩ ⟨valid,held⟩ ⟨hit,slot⟩
    obtain ⟨permit,next⟩ := effect_safe c valid hit
    refine ⟨⟨permit,_,slot⟩,next,?_⟩
    change Slot i a j at slot
    change Effect c p a q at hit
    change ∀ b, j = some b → Slice.Allowed c q (.accept b.post)
    cases slot <;> simp
    · cases hit with
      | delegated eq _ => contradiction
      | reserve post => exact ((Slice.safe_slice c).transition _ _ _ valid post).1
    · cases hit with
      | delegated eq _ => contradiction
      | refuse => exact held _ rfl

-- Concrete state retains the record captured at reserve, not a new record
-- supplied by the crash. Job and cut are proof history after interruption;
-- the actual recovery expression below reads only c, disk and pending.
@[coder_level 1] inductive Phase where
  | live (s : State)
  | held (s : State) (b : Binding) (pending : Image.Pending)
  | down (j : Job) (k : Cut) (disk : Disk) (pending : Image.Pending)
  | stopped (j : Job) (k : Cut) (disk : Disk) (pending : Image.Pending)

@[coder_level 1] def view : Phase → View
  | .live s => (.live s,none)
  | .held s b _ => (.live s,some b)
  | .down j k d _ => (.down j k d,none)
  | .stopped j k d _ => (.stopped j k d,none)

inductive Step : Phase → Action → Phase → Prop where
  | accept {s t e} : Direct e → step c s e = some t → Step (.live s) (.accept e) (.live t)
  | reject {s e} : step c s e = none → Step (.live s) (.reject e) (.live s)
  | reserve {s b} : s.pending = true → b.id = fresh c s →
      Step (.live s) (.reserve b) (.held s b (Image.capture (b.job c s)))
  | settle {s b p} : Step (.held s b p) (.settle b) (.live (posted c s b.receipt))
  | crash {s b k p} : Step (.held s b p) (.crash b k)
      (.down (b.job c s) k (interrupt (b.job c s) k) p)
  | refuse {s b x k p} : x ≠ b → Step (.held s b p) (.refuseCrash x k) (.held s b p)
  | recover {j k d p} : Step (.down j k d p) .recover (.stopped j k (Image.load c d p) p)
  | again {j k d p} : Step (.stopped j k d p) .recover (.stopped j k (Image.load c d p) p)

@[coder_invariant, coder_level 2] def Bound : Phase → Prop
  | .live _ => True
  | .held s b p => p = Image.capture (b.job c s)
  | .down j _ _ p | .stopped j _ _ p => p = Image.capture j

@[coder_invariant] def Valid (p : Phase) := Consistent c (view p) ∧ Bound c p

def system : Machine Phase Action where
  init := fun p => ∃ s, (machine c).init s ∧ p = .live s
  step := Step c
  valid := Valid c
  permitted := fun p => Allowed c (view p)

-- Simulation is a proof obligation, not a premise of concrete transitions.
theorem simulate {p q a} (valid : Valid c p) (hit : Step c p a q) :
    (augmented c).step (view p) a (view q) ∧ Bound c q := by
  cases hit with
  | accept direct ok => exact ⟨⟨.delegated rfl (.accept ok),.accept direct⟩,trivial⟩
  | reject bad => exact ⟨⟨.delegated rfl (.reject bad),.reject⟩,trivial⟩
  | @reserve s b pending key =>
    have post : step c s b.post = some (posted c s b.receipt) := by
      simp [Binding.post,step,pending,key]
    exact ⟨⟨.reserve (.accept post),.reserve⟩,rfl⟩
  | @settle s b p =>
    have auth : Permit c s b.post := valid.1.2 b rfl
    obtain ⟨owed,key,_⟩ := auth
    have post : step c s b.post = some (posted c s b.receipt) := by
      simp [Binding.post,step,owed,key]
    exact ⟨⟨.delegated rfl (.accept post),.settle⟩,trivial⟩
  | @crash s b k p =>
    have auth : Permit c s b.post := valid.1.2 b rfl
    exact ⟨⟨.delegated rfl (.crash auth.1 auth.2.1),.crash⟩,valid.2⟩
  | refuse diff => exact ⟨⟨.refuse,.refuse diff⟩,valid.2⟩
  | @recover j k d p =>
    have base : Slice.Valid c (.down j k d) := valid.1.1
    have record : p = Image.capture j := valid.2
    obtain ⟨⟨rfl,_,_⟩,rfl⟩ := base
    rw [record,Image.sufficient,← normalize]
    exact ⟨⟨.delegated rfl .recover,.recover⟩,rfl⟩
  | @again j k d p =>
    have base : Slice.Valid c (.stopped j k d) := valid.1.1
    obtain ⟨⟨rfl,_,_⟩,rfl,_⟩ := base
    rw [Image.closed]
    have repeatStep : Slice.Step j.config (.stopped j k (settled j k)) .recover
        (.stopped j k (settled j k)) := by
      have h : Slice.Step j.config (.stopped j k (settled j k)) .recover
          (.stopped j k (reopen j (settled j k))) := .again
      rwa [idempotent] at h
    exact ⟨⟨.delegated rfl repeatStep,.recover⟩,valid.2⟩

theorem start {p} (h : (system c).init p) : (augmented c).init (view p) ∧ Bound c p := by
  obtain ⟨s,init,rfl⟩ := h
  exact ⟨⟨⟨s,init,rfl⟩,rfl⟩,trivial⟩

@[coder_level 4] theorem safe : Safe (system c) := by
  constructor
  · intro p init
    obtain ⟨initial,bound⟩ := start c init
    exact ⟨(augmented_safe c).initial _ initial,bound⟩
  · intro p a q valid hit
    change Valid c p at valid
    obtain ⟨move,bound⟩ := simulate c valid hit
    obtain ⟨permit,next⟩ := (augmented_safe c).transition _ _ _ valid.1 move
    exact ⟨permit,next,bound⟩

@[coder_level 0] def observe (a : Action) := [a]

def refinement : Refinement (system c) (augmented c) observe observe where
  state := view
  event := some
  start := fun _ h => (start c h).1
  simulate := by
    intro p a q reach hit
    exact ⟨(simulate c ((safe c).reachable reach) hit).1,rfl,fun permit => permit⟩

@[coder_level 1] abbrev Trace := Execution (system c) observe

-- The original single-edge paths are still realizable. Metadata is supplied
-- before the live post, not chosen by the later settlement step.
theorem split_post {s t : State} (b : Binding)
    (hit : Slice.Step c (.live s) (.accept b.post) (.live t)) :
    Trace c (.live s) [.reserve b,.settle b] (.live t) := by
  cases hit with
  | accept post =>
    simp [Binding.post,step] at post
    obtain ⟨⟨pending,key⟩,rfl⟩ := post
    exact .cons (Step.reserve (b := b) pending key) (.cons Step.settle .nil)

theorem split_crash {s j k d} (b : Binding)
    (hit : Slice.Step c (.live s) (.crash b.id b.receipt b.stamp b.base k) (.down j k d)) :
    Trace c (.live s) [.reserve b,.crash b k] (.down j k d (Image.capture j)) := by
  cases hit with
  | crash pending key =>
    exact .cons (Step.reserve (b := b) pending key) (.cons (Step.crash (k := k)) .nil)

@[coder_level 4] theorem forward {p q xs} (start : Reachable (system c) p) (run : Trace c p xs q) :
    Execution (augmented c) observe (view p) xs (view q) :=
  (refinement c).trace start run

theorem dispatch {p a q} (reach : Reachable (system c) p) (hit : Step c p a q) :
    Allowed c (view p) a := (refinement c).dispatch (augmented_safe c) reach hit

@[coder_level 4] theorem prefixes {p q xs ys} (reach : Reachable (system c) p) (run : Trace c p (xs ++ ys) q) :
    ∃ t, Trace c p xs t ∧ Trace c t ys q ∧ Reachable (system c) t ∧ Valid c t ∧
      ∀ a rest, ys = a :: rest → Allowed c (view t) a := by
  induction xs generalizing p with
  | nil =>
    refine ⟨p,.nil,run,reach,(safe c).reachable reach,?_⟩
    intro a rest eq
    subst ys
    cases run with
    | cons hit _ => exact dispatch c reach hit
  | cons a xs ih =>
    cases run with
    | cons hit tail =>
      obtain ⟨t,head,rest⟩ := ih (.next reach hit) tail
      exact ⟨t,.cons hit head,rest⟩

-- Neither a matching visit alone nor even a matching captured image is
-- enough: the entire offered binding must equal the live reservation.
@[coder_level 2] theorem locked (s : State) (b x : Binding) (p : Image.Pending) (k : Cut) (diff : x ≠ b) :
    let held := Phase.held s b p
    ¬ Allowed c (view held) (.crash x k) ∧ ¬ Allowed c (view held) (.settle x) ∧
    (∀ q, ¬ Step c held (.crash x k) q) ∧ (∀ q, ¬ Step c held (.settle x) q) ∧
    Step c held (.refuseCrash x k) held := by
  refine ⟨?_,?_,?_,?_,.refuse diff⟩
  · rintro ⟨_,slot,hit⟩
    change Slot (some b) (.crash x k) slot at hit
    cases hit; exact diff rfl
  · rintro ⟨_,slot,hit⟩
    change Slot (some b) (.settle x) slot at hit
    cases hit; exact diff rfl
  · intro q hit; cases hit; exact diff rfl
  · intro q hit; cases hit; exact diff rfl

@[coder_level 1] def Refusal (b : Binding) (a : Action) : Prop :=
  ∃ x k, a = .refuseCrash x k ∧ x ≠ b

-- A trace may begin mid-reservation. Otherwise the last reserve is in the
-- trace, and its entire suffix can contain only explicit refusals.
@[coder_level 2] theorem held_origin {t s b p xs} (run : Trace c t xs (.held s b p)) :
    (t = .held s b p ∧ ∀ a ∈ xs, Refusal b a) ∨
    ∃ pre rest, xs = pre ++ .reserve b :: rest ∧ Trace c t pre (.live s) ∧
      p = Image.capture (b.job c s) ∧ ∀ a ∈ rest, Refusal b a := by
  induction xs generalizing t with
  | nil => cases run; exact .inl ⟨rfl,by simp⟩
  | cons a xs ih =>
    cases run with
    | @cons _ _ u xs _ hit tail =>
      rcases ih tail with ⟨rfl,only⟩ | ⟨pre,rest,eq,before,record,only⟩
      · change Step c _ _ _ at hit
        cases hit with
        | reserve => exact .inr ⟨[],xs,rfl,.nil,rfl,only⟩
        | @refuse _ _ x k _ diff =>
          refine .inl ⟨rfl,?_⟩
          intro e mem
          rcases List.mem_cons.mp mem with rfl | later
          · exact ⟨x,k,rfl,diff⟩
          · exact only _ later
      · exact .inr ⟨a :: pre,rest,by rw [eq]; rfl,.cons hit before,record,only⟩

-- Exact order and identity at ANY crash, not only adjacent reserve/crash
-- pairs. The reserve is a visible observation, including on a cut there.
@[coder_level 4] theorem prior_reserve {t q xs ys b k} (init : (system c).init t)
    (run : Trace c t (xs ++ .crash b k :: ys) q) :
    ∃ s pre rest, xs = pre ++ .reserve b :: rest ∧ Trace c t pre (.live s) ∧
      (∀ a ∈ rest, Refusal b a) ∧ Permit c s b.post ∧
      Trace c (.down (b.job c s) k (interrupt (b.job c s) k) (Image.capture (b.job c s))) ys q := by
  obtain ⟨u,head,tail,_,valid,_⟩ := prefixes c (.start init) run
  cases tail with
  | cons hit after =>
    change Step c _ _ _ at hit
    cases hit with
    | @crash s _ _ p =>
      rcases held_origin c head with ⟨eq,_⟩ | ⟨pre,rest,eq,before,rfl,only⟩
      · obtain ⟨_,_,rfl⟩ := init; contradiction
      · exact ⟨s,pre,rest,eq,before,only,valid.1.2 b rfl,after⟩

theorem settlement {s b p} (reach : Reachable (system c) (.held s b p)) :
    let t := posted c s b.receipt
    Step c (.held s b p) (.settle b) (.live t) ∧ Permit c s b.post ∧
    Reachable (system c) (.live t) ∧ Balanced t ∧
    t.bill = Accounting.record s.bill b.receipt.call ∧ t.bill.calls = s.bill.calls + 1 ∧
    ∀ id r, step c t (.post id r) = none := by
  intro t
  have auth : Permit c s b.post := (dispatch c reach Step.settle).1
  have next : Reachable (system c) (.live t) := .next reach Step.settle
  have active : Slice.Active c t := ((safe c).reachable next).1.1
  exact ⟨.settle,auth,next,active.2.2,rfl,rfl,fun _ _ => rfl⟩

@[coder_level 4] theorem recovery {s b p} (reach : Reachable (system c) (.held s b p)) (k : Cut) :
    let j := b.job c s
    let d := Image.load c (interrupt j k) p
    Trace c (.held s b p) [.crash b k,.recover,.recover] (.stopped j k d p) ∧
    d = settled j k ∧ Durable j d ∧ Balanced d.session ∧
    d.session.bill = Accounting.record s.bill b.receipt.call ∧ ∀ extra, Image.load c d extra = d := by
  intro j d
  have valid : Valid c (.held s b p) := (safe c).reachable reach
  have record : p = Image.capture j := valid.2
  have done : d = settled j k := by unfold d; rw [record]; exact Image.sufficient j k
  have stable (extra : Image.Pending) : Image.load c d extra = d := by
    rw [done]; exact Image.closed j k extra
  have stop : Reachable (system c) (.stopped j k d p) :=
    .next (.next reach (Step.crash (k := k))) Step.recover
  have disk : Slice.Valid c (.stopped j k d) := ((safe c).reachable stop).1.1
  have again : Step c (.stopped j k d p) .recover (.stopped j k (Image.load c d p) p) := .again
  rw [stable] at again
  refine ⟨.cons (Step.crash (k := k)) (.cons Step.recover (.cons again .nil)),
    done,disk.2.2.1,disk.2.2.2,?_,stable⟩
  rw [done]; rfl

-- Both alternatives settle the same usage even when a pre-debit crash
-- loses a volatile completion request and parks the goal instead.
theorem same_debit {s b p} (reach : Reachable (system c) (.held s b p)) (k : Cut) :
    let live := posted c s b.receipt
    let disk := Image.load c (interrupt (b.job c s) k) p
    disk.session.bill = live.bill ∧ disk.session.goal.used = live.goal.used ∧
    disk.session.bill.calls = s.bill.calls + 1 ∧ disk.billing.entries = 1 := by
  intro live disk
  have valid : Valid c (.held s b p) := (safe c).reachable reach
  have active : Slice.Active c s := valid.1.1
  have permit : Permit c s b.post := valid.1.2 b rfl
  have liveGoal := active.2.2.1 permit.1
  obtain ⟨_,eq,done,_,bill,_⟩ := recovery c reach k
  have units := (usage_once (b.job c s) k liveGoal).1
  rw [normalize] at units
  refine ⟨bill,?_,?_,done.2.2.2.1⟩
  · unfold disk; rw [eq,units]
    simp [live,posted,Goal.settle,liveGoal,Binding.job]
  · unfold disk; rw [bill]; rfl

-- The live path must also consume an earlier reservation. A proposal to
-- post directly cannot be relabeled as a successful ordinary action.
@[coder_level 2] theorem no_bypass (t q : Phase) (b : Binding) :
    ¬ Step c t (.accept b.post) q ∧ ¬ Allowed c (view t) (.accept b.post) := by
  constructor
  · intro hit; cases hit with | accept direct _ => exact direct
  · rintro ⟨_,_,slot⟩
    generalize (view t).2 = v at slot
    cases slot with | accept direct => exact direct

@[coder_level 4] theorem prior_settle {t q xs ys b} (init : (system c).init t)
    (run : Trace c t (xs ++ .settle b :: ys) q) :
    ∃ s pre rest, xs = pre ++ .reserve b :: rest ∧ Trace c t pre (.live s) ∧
      (∀ a ∈ rest, Refusal b a) ∧ Permit c s b.post ∧
      Trace c (.live (posted c s b.receipt)) ys q := by
  obtain ⟨u,head,tail,_,valid,_⟩ := prefixes c (.start init) run
  cases tail with
  | cons hit after =>
    change Step c _ _ _ at hit
    cases hit with
    | @settle s _ p =>
      rcases held_origin c head with ⟨eq,_⟩ | ⟨pre,rest,eq,before,_,only⟩
      · obtain ⟨_,_,rfl⟩ := init; contradiction
      · exact ⟨s,pre,rest,eq,before,only,valid.1.2 b rfl,after⟩

@[coder_level 1] def sample : Binding :=
  let j := Recovery.fixture
  ⟨fresh j.config j.source,j.receipt,j.stamp,j.base⟩

-- Reuse the admitted call from Recovery, with a genuine successful post.
-- The rejected crash proposal changes just output 7 to 8 under the same
-- stamp. A subsequent genuine crash and both reopens retain the first image.
@[coder_level 4] theorem witnesses :
    let j := Recovery.fixture
    let cfg := j.config
    let s := initial cfg
    let ask := Action.accept (.send sample.id)
    let p := Image.capture j
    let held := Phase.held j.source sample p
    let done := posted cfg j.source j.receipt
    let swap := {sample with receipt := {sample.receipt with output := some 8}}
    (system cfg).init (.live s) ∧ Reachable (system cfg) held ∧
    Trace cfg (.live s) [ask,.reserve sample,.settle sample] (.live done) ∧
    done.goal.status = .complete ∧ done.goal.used = 27 ∧ done.bill.calls = 1 ∧
    swap.id = sample.id ∧ swap.stamp = sample.stamp ∧ swap.base = sample.base ∧
    swap.receipt.amount = some 28 ∧ sample.receipt.amount = some 27 ∧
    ∀ k, ¬ Allowed cfg (view held) (.crash swap k) ∧
      (∀ q, ¬ Step cfg held (.crash swap k) q) ∧
      Trace cfg (.live s) [ask,.reserve sample,.refuseCrash swap k,.crash sample k,.recover,.recover]
        (.stopped j k (settled j k) p) := by
  intro j cfg s ask p held done swap
  have init : (system cfg).init (.live s) :=
    ⟨s,⟨rfl,by simp [Admissible,cfg,j,Recovery.fixture,Session.fixture,Option.mem_def]⟩,rfl⟩
  have send : Step cfg (.live s) ask (.live j.source) := .accept trivial rfl
  have reserve : Step cfg (.live j.source) (.reserve sample) held := .reserve rfl rfl
  have reach : Reachable (system cfg) held := .next (.next (.start init) send) reserve
  have post : Step cfg held (.settle sample) (.live done) := .settle
  have diff : swap ≠ sample := by
    intro eq
    have bad : some 8 = some 7 := congrArg (fun b => b.receipt.output) eq
    contradiction
  refine ⟨init,reach,.cons send (.cons reserve (.cons post .nil)),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro k
  obtain ⟨deny,_,bad,_,refused⟩ := locked cfg j.source sample swap p k diff
  obtain ⟨tail,eq,_⟩ := recovery cfg (s := j.source) (b := sample) (p := p) reach k
  rw [eq] at tail
  exact ⟨deny,bad,.cons send (.cons reserve (.cons refused tail))⟩

-- Even equality of the entire pending record is insufficient authority to
-- replace a live update. Capture intentionally omits the volatile request.
@[coder_level 4] theorem same_capture :
    let j := Recovery.fixture
    let cfg := j.config
    let p := Image.capture j
    let held := Phase.held j.source sample p
    let swap := {sample with receipt := {sample.receipt with update := .pause}}
    Reachable (system cfg) held ∧ swap.stamp = sample.stamp ∧
    Image.capture (swap.job cfg j.source) = p ∧
    ¬ Allowed cfg (view held) (.settle swap) ∧
    ∀ k, (∀ q, ¬ Step cfg held (.crash swap k) q) ∧ Step cfg held (.refuseCrash swap k) held := by
  intro j cfg p held swap
  have diff : swap ≠ sample := by
    intro eq
    have bad : Goal.Update.pause = .complete := congrArg (fun b => b.receipt.update) eq
    contradiction
  have deny := fun k => locked cfg j.source sample swap p k diff
  exact ⟨witnesses.2.1,rfl,rfl,(deny .recorded).2.1,fun k => ⟨(deny k).2.2.1,(deny k).2.2.2.2⟩⟩

-- Full, one submitted goal, progress then completion (foregroundDelivery 4).
-- The coarse live alphabet can post the first ordinary text reply. The
-- monitored alphabet has no such direct edge. Its alternative is a *logical*
-- reservation, not evidence of a durable tool checkpoint for the text reply.
set_option maxHeartbeats 800000 in
@[coder_level 4] theorem ordinary_boundary :
    let cfg := {Session.fixture 100 with limit := 3}
    let s := initial cfg
    let a : Binding := ⟨key cfg 1,measured .progress,71,⟨9,{},0⟩⟩
    let t := dispatched s ⟨2,[a.id]⟩
    let u := posted cfg t a.receipt
    let b := key cfg 2
    let w := dispatched u ⟨1,[b,a.id]⟩
    let z := posted cfg w (measured .complete)
    (Slice.system cfg).init (.live s) ∧
    Slice.Trace cfg (.live s) [.accept (.send a.id),.accept a.post,.accept (.send b),
      .accept (.post b (measured .complete)),.reject (.send (key cfg 3))] (.live z) ∧
    z.goal.used = 54 ∧ z.bill.calls = 2 ∧ z.goal.status = .complete ∧
    Reachable (system cfg) (.live t) ∧
    (∀ q, ¬ Step cfg (.live t) (.accept a.post) q ∧ ¬ Step cfg (.live t) (.reject a.post) q) ∧
    Trace cfg (.live t) [.reserve a,.settle a] (.live u) := by
  intro cfg s a t u b w z
  have init : (machine cfg).init s :=
    ⟨rfl,by simp [Admissible,cfg,Session.fixture,Option.mem_def]⟩
  have send : Slice.Step cfg (.live s) (.accept (.send a.id)) (.live t) := .accept rfl
  have post : Slice.Step cfg (.live t) (.accept a.post) (.live u) := .accept rfl
  have more : Slice.Step cfg (.live u) (.accept (.send b)) (.live w) := .accept rfl
  have finish : Slice.Step cfg (.live w) (.accept (.post b (measured .complete))) (.live z) := .accept rfl
  have deny : Slice.Step cfg (.live z) (.reject (.send (key cfg 3))) (.live z) := .reject rfl
  have ask : Step cfg (.live s) (.accept (.send a.id)) (.live t) := .accept trivial rfl
  refine ⟨⟨s,init,rfl⟩,Slice.cons cfg send (Slice.cons cfg post (Slice.cons cfg more
    (Slice.cons cfg finish (Slice.cons cfg deny .nil)))),rfl,rfl,rfl,
    .next (.start ⟨s,init,rfl⟩) ask,?_,split_post cfg a post⟩
  intro q
  refine ⟨(no_bypass cfg _ q a).1,?_⟩
  intro hit
  cases hit with
  | reject miss =>
    have ok : step cfg t a.post = some u := rfl
    rw [ok] at miss
    contradiction

-- Same profile in the all-logical-reservations interpretation. Locking a
-- binding *after* selection does not check freshness across selections. This
-- challenges an overclaim, not the conditional one-stamp recovery theorem.
set_option maxHeartbeats 800000 in
@[coder_level 4] theorem reused_origin :
    let cfg := {Session.fixture 100 with limit := 3}
    let s := initial cfg
    let a : Binding := ⟨key cfg 1,measured .progress,71,⟨9,{},0⟩⟩
    let t := dispatched s ⟨2,[a.id]⟩
    let u := posted cfg t a.receipt
    let b : Binding := ⟨key cfg 2,measured .complete,a.stamp,a.base⟩
    let w := dispatched u ⟨1,[b.id,a.id]⟩
    let p := Image.capture (b.job cfg w)
    let j := b.job cfg w
    let d := settled j .recorded
    (system cfg).init (.live s) ∧ a.id.serial = 1 ∧ b.id.serial = 2 ∧
    a.stamp = b.stamp ∧ a.base = b.base ∧ Image.capture (a.job cfg t) = p ∧
    Trace cfg (.live s) [.accept (.send a.id),.reserve a,.settle a,.accept (.send b.id),
      .reserve b,.crash b .recorded,.recover,.recover] (.stopped j .recorded d p) ∧
    Durable j d ∧ d.session.goal.used = 54 ∧ d.session.bill.calls = 2 ∧
    d.transcript.replies = 1 ∧ d.session.goal.status = .paused := by
  intro cfg s a t u b w p j d
  have start : (system cfg).init (.live s) :=
    ⟨s,⟨rfl,by simp [Admissible,cfg,Session.fixture,Option.mem_def]⟩,rfl⟩
  have ask : Step cfg (.live s) (.accept (.send a.id)) (.live t) := .accept trivial rfl
  have save : Step cfg (.live t) (.reserve a) (.held t a (Image.capture (a.job cfg t))) :=
    .reserve rfl rfl
  have pay : Step cfg (.held t a (Image.capture (a.job cfg t))) (.settle a) (.live u) := .settle
  have more : Step cfg (.live u) (.accept (.send b.id)) (.live w) := .accept trivial rfl
  have res : Step cfg (.live w) (.reserve b) (.held w b p) := .reserve rfl rfl
  have pre : Trace cfg (.live s) [.accept (.send a.id),.reserve a,.settle a,
      .accept (.send b.id),.reserve b] (.held w b p) :=
    .cons ask (.cons save (.cons pay (.cons more (.cons res .nil))))
  obtain ⟨tail,eq,dur,_⟩ := recovery cfg (s := w) (b := b) (p := p)
    (Execution.reachable pre (.start start)) .recorded
  rw [eq] at tail dur
  exact ⟨start,rfl,rfl,rfl,rfl,rfl,.cons ask (.cons save (.cons pay (.cons more
    (.cons res tail)))),dur,rfl,rfl,rfl,rfl⟩

end Coder.System.Reservation
