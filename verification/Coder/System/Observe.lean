import Coder.ScopeProducer
import Coder.ScopeStream
import Coder.ScopeAttach
import Coder.System.Refinement
import Coder.System.Replay

/-! Read-only Scope, flat single-site profile. The validated logical source
is not a wire protocol. Its ghost log supplies payloads only for sequences
served by the producer. The host never depends on observer acceptance. -/
namespace Coder.System.Observe
open ScopeStream

@[coder_level 1] structure Feed where
  log : List Tick := []
  source : View := {}
  reader : Reader

@[coder_invariant, coder_level 2] def Accurate (f : Feed) : Prop :=
  f.log.foldlM applyOne {} = some f.source ∧
  ∃ xs, xs <+: f.log ∧ xs.foldlM applyOne {} = some f.reader.shown

@[coder_level 2] theorem position {xs : List Tick} {v w : View}
    (hit : xs.foldlM applyOne v = some w) : w.cursor = v.cursor + xs.length := by
  induction xs generalizing v with
  | nil => simp at hit; simp [hit]
  | cons x xs ih =>
    cases h : applyOne v x with
    | none => simp [List.foldlM_cons,h] at hit
    | some u =>
      have one : u.cursor = v.cursor + 1 := by
        cases ha : x.op <;> simp [applyOne,ha,guard,show (failure : Option Unit) = none from rfl] at h <;>
          split at h <;> simp_all <;> split at h <;> simp_all <;> grind
      have tail : xs.foldlM applyOne u = some w := by simpa [List.foldlM_cons,h] using hit
      rw [ih tail,one,List.length_cons]; omega

@[coder_level 1] def Feed.ring (f : Feed) (cap : Nat) := ScopeProducer.publish cap f.log.length

@[coder_level 2] def poll (cap limit : Nat) (f : Feed) : Feed :=
  let r := f.reader
  if r.mode = .current then
    match ScopeProducer.read (f.ring cap) r.shown.cursor limit with
    | .gap n => {f with reader := gap r n}
    | .batch _ ids =>
      let payload := (f.log.drop r.shown.cursor).take ids.length
      {f with reader := batch r payload}
  else f

@[coder_level 2] theorem served (f : Feed) (cap limit cursor : Nat) (ids : List Nat)
    (ok : ScopeProducer.read (f.ring cap) f.reader.shown.cursor limit = .batch cursor ids) :
    cursor = f.reader.shown.cursor + ids.length ∧ cursor ≤ f.log.length ∧
    ∀ i (h : i < ids.length), ids[i] = f.reader.shown.cursor + 1 + i :=
  (ScopeProducer.batch_bounds _ _ _ _ _ _ ok).2

@[coder_level 2] theorem poll_safe {f : Feed} (ok : Accurate f) (cap limit : Nat) :
    Accurate (poll cap limit f) := by
  unfold poll
  dsimp only
  split
  · rename_i current
    split
    · exact ok
    · rename_i cursor ids hit
      obtain ⟨xs,⟨ys,eq⟩,prefixOk⟩ := ok.2
      have size : f.reader.shown.cursor = xs.length := by simpa using position prefixOk
      let payload := (f.log.drop f.reader.shown.cursor).take ids.length
      change Accurate {f with reader := batch f.reader payload}
      cases result : payload.foldlM applyOne f.reader.shown with
      | none => exact ⟨ok.1, xs, ⟨ys,eq⟩,by simp [partial_batch _ _ result,prefixOk]⟩
      | some v =>
        refine ⟨ok.1,xs ++ payload,?_,?_⟩
        · refine ⟨ys.drop ids.length,?_⟩
          simp [payload,← eq,size,List.append_assoc,List.take_append_drop]
        · simp [List.foldlM_append,prefixOk,batch,current,result]
  · exact ok

@[coder_level 2] def sync (run cap : Nat) (f : Feed) : Feed :=
  let r := snapshot f.reader run f.source
  {f with reader := {r with lost := r.lost || (f.ring cap).snapshot.historyLost}}

@[coder_level 2] theorem sync_safe {f : Feed} (ok : Accurate f) (run cap : Nat) :
    Accurate (sync run cap f) := by
  refine ⟨ok.1,?_⟩
  simp only [sync,snapshot]
  split
  · exact ⟨f.log,⟨[],by simp⟩,ok.1⟩
  · exact ok.2

@[coder_level 2] theorem expired (f : Feed) (cap limit : Nat) (now : f.reader.mode = .current)
    (old : f.reader.shown.cursor < f.log.length - cap) :
    (poll cap limit f).reader = gap f.reader f.log.length ∧
    (poll cap limit f).reader.lost = true ∧ (poll cap limit f).reader.shown = f.reader.shown := by
  have hit : ScopeProducer.read (f.ring cap) f.reader.shown.cursor limit = .gap f.log.length := by
    rw [show f.log.length = (f.ring cap).snapshot.through from
      (ScopeProducer.snapshot_cursor cap _).1.symm] -- cursor in the reply
    apply (ScopeProducer.gap_iff ..).2
    right; simp [Feed.ring,ScopeProducer.retention]; omega
  simp [poll,now,hit,gap]

@[coder_level 1] inductive Link where
  | armed | live | sealed
  deriving DecidableEq

@[coder_level 1] structure Tap where
  raw : ScopeAttach.State := {}
  link : Link := .armed
  late : Bool := false
  feed : Feed

@[coder_invariant, coder_level 3] def Sound (t : Tap) : Prop := ScopeAttach.Valid t.raw ∧ Accurate t.feed

@[coder_level 1] def stop (t : Tap) : Tap :=
  {t with link := .sealed,feed := {t.feed with reader := close t.feed.reader}}

-- One active root; use observation IDs beginning at one even after late
-- attachment. Both returned and failed close activity, never denote success.
@[coder_level 3] def emit (t : Tap) (start : Bool) : Tap :=
  let f := t.feed
  let tick : Tick := ⟨f.log.length + 1, f.source.largest + start.toNat, if start then .start else .finish⟩
  match applyOne f.source tick with
  | none => stop t
  | some v => {t with feed := {f with log := f.log ++ [tick],source := v}}

@[coder_level 3] theorem emit_safe {t : Tap} (ok : Sound t) (start : Bool) : Sound (emit t start) := by
  unfold emit; dsimp only; split
  · exact ok
  · rename_i v h
    obtain ⟨xs,pref,eq⟩ := ok.2.2
    exact ⟨ok.1,by simp [List.foldlM_append,ok.2.1,h],xs,pref.trans (List.prefix_append ..),eq⟩

@[coder_level 3] def capture (t : Tap) (event : ScopeAttach.Event) (dropped : Bool) : Tap :=
  if t.link = .sealed then t else
  if event.visit.frame ≠ 0 ∨ event.phase = 0 then stop t else
  match ScopeAttach.step t.raw event with
  | none => stop t
  | some raw =>
    let u := {t with raw := raw}
    if t.link = .armed then u else if dropped then stop u else emit u (event.phase == 1)

@[coder_level 3] theorem capture_safe {t : Tap} (ok : Sound t) (a : ScopeAttach.Event) (loss : Bool) :
    Sound (capture t a loss) := by
  unfold capture; split
  · exact ok
  split
  · exact ok
  split
  · exact ok
  rename_i raw h
  have hr := ScopeAttach.preserves t.raw a ok.1
  simp [ScopeAttach.advance,h] at hr
  have good : Sound {t with raw := raw} := ⟨hr,ok.2⟩
  dsimp only; split
  · exact good
  split
  · exact good
  · exact emit_safe good _

@[coder_level 1] inductive Command where
  | attach (g : ScopeAttach.Guard)
  | poll (limit : Nat) | disconnect | reconnect (g : ScopeAttach.Guard) | snapshot

-- Prior completed visits are not replayed on the first attach. A retained
-- running root contributes exactly its start, with a fresh local alias.
@[coder_level 3] def attach (t : Tap) (g : ScopeAttach.Guard) : Tap :=
  if t.link = .armed ∧ ScopeAttach.admit g then
    let u := {t with link := .live,late := decide (1 < t.raw.nextId)}
    if t.raw.stack.isEmpty then u else emit u true
  else t

@[coder_level 3] def control (cap run : Nat) (t : Tap) : Command → Tap
  | .attach g => attach t g
  | cmd => if t.link ≠ .live then t else
    let f := t.feed
    let r := f.reader
    let next := match cmd with
      | .disconnect => {f with reader := close r}
      | .reconnect g => if r.mode = .offline ∧ ScopeAttach.admit g then
          {f with reader := reconnect r} else f
      | .snapshot => if r.mode = .snapshot then sync run cap f else f
      | .poll limit => poll cap limit f
      | .attach _ => f
    {t with feed := next}

@[coder_level 3] theorem control_safe {t : Tap} (ok : Sound t) (cap run : Nat) (cmd : Command) :
    Sound (control cap run t cmd) := by
  cases cmd with
  | attach g =>
    simp only [control,attach]; split
    · split
      · exact ok
      · exact emit_safe (t := {t with link := .live,late := decide (1 < t.raw.nextId)}) ok _
    · exact ok
  | poll l => simp only [control]; split; exact ok; exact ⟨ok.1,poll_safe ok.2 _ _⟩
  | snapshot => simp only [control]; split; exact ok; split; exact ⟨ok.1,sync_safe ok.2 _ _⟩; exact ok
  | disconnect => simp only [control]; split <;> exact ok
  | reconnect g => simp only [control]; split; exact ok; split <;> exact ok

@[coder_level 2] theorem shown_bound {f : Feed} (ok : Accurate f) :
    f.reader.shown.cursor ≤ f.source.cursor ∧ f.source.cursor = f.log.length := by
  obtain ⟨xs,pref,h⟩ := ok.2
  have through : f.source.cursor = f.log.length := by simpa using position ok.1
  have shown : f.reader.shown.cursor = xs.length := by simpa using position h
  exact ⟨by rw [shown,through]; exact pref.length_le,through⟩

@[coder_level 2] theorem dropped {t : Tap} (on : t.link = .live) (e : ScopeAttach.Event) :
    (capture t e true).link = .sealed ∧ (capture t e true).feed.reader.mode = .offline ∧
    (capture t e true).feed.reader.shown = t.feed.reader.shown := by
  simp [capture,on]; split <;> try exact ⟨rfl,rfl,rfl⟩
  split <;> exact ⟨rfl,rfl,rfl⟩

-- A conservative presentation contract, not a claim about the native UI.
-- A reader may retain a running entry while offline or behind. In that
-- case it is not evidence of even the latest *published* activity.
@[coder_level 2] def display (t : Tap) : Option View :=
  if t.link = .live ∧ t.feed.reader.mode = .current ∧ t.feed.reader.hasView ∧
      t.feed.reader.shown.cursor = t.feed.log.length then some t.feed.reader.shown else none

@[coder_level 2] def incomplete (t : Tap) : Bool :=
  t.late || t.feed.reader.lost || (display t).isNone

@[coder_level 3] theorem display_sound {t : Tap} (ok : Sound t) {v : View} (hit : display t = some v) :
    t.link = .live ∧ t.feed.reader.mode = .current ∧ v = t.feed.source := by
  simp [display] at hit
  obtain ⟨⟨live,mode,_,through⟩,rfl⟩ := hit
  obtain ⟨xs,⟨ys,eq⟩,h⟩ := ok.2.2
  have size := position h
  rw [← eq,List.length_append] at through
  have zero : ys.length = 0 := by simp at size; omega
  have all : xs = t.feed.log := by simpa [List.eq_nil_of_length_eq_zero zero] using eq
  rw [all,ok.2.1] at h
  exact ⟨live,mode,(Option.some.inj h).symm⟩

@[coder_level 3] theorem admission (t : Tap) (g : ScopeAttach.Guard)
    (no : ScopeAttach.admit g = false) :
    attach t g = t ∧ ∀ cap run, control cap run t (.reconnect g) = t := by
  refine ⟨by simp [attach,no],?_⟩
  intro cap run
  simp [control,no]

@[coder_level 3] theorem sealed (t : Tap) (closed : t.link = .sealed) :
    display t = none ∧ (∀ cap run cmd, control cap run t cmd = t) ∧
    ∀ a b, capture t a b = t := by
  refine ⟨by simp [display,closed],?_,fun _ _ => by simp [capture,closed]⟩
  intro cap run cmd
  cases cmd <;> simp [control,closed,attach]

variable {S E : Type}

@[coder_level 1] structure Setup (E : Type) where
  run : Nat
  capacity : Nat
  notice : E → Option ScopeAttach.Event
  -- True as the last argument denotes a failed enqueue. An observer can
  -- allow only delivery, only loss, or a nondeterministic choice of both.
  offer : Tap → E → Bool → Prop

@[coder_level 1] def initial (run : Nat) : Tap := {feed := {reader := {run := run}}}

@[coder_level 1] inductive Plan (E : Type) where
  | work (e : E)
  | viewer (cmd : Command)

@[coder_level 1] def Plan.host : Plan E → Option E
  | .work e => some e
  | .viewer _ => none

@[coder_level 1] inductive Event (E : Type) where
  | work (e : E) (loss : Bool)
  | viewer (cmd : Command)

@[coder_level 1] def Event.plan : Event E → Plan E
  | .work e _ => .work e
  | .viewer cmd => .viewer cmd

variable (m : Machine S E) (cfg : Setup E)

@[coder_level 3] def push (t : Tap) (e : E) (loss : Bool) : Tap :=
  match cfg.notice e with
  | none => t
  | some a => capture t a loss

-- A callback has a returning outcome for every enabled host transition,
-- independently of viewer progress. No monotonicity or determinism of the
-- host relation, and no reliable-delivery assumption, is required.
@[coder_level 3] def Nonblocking : Prop := ∀ s e u, m.step s e u → ∀ t, ∃ loss, cfg.offer t e loss

@[coder_invariant, coder_level 3] def Valid (p : S × Tap) : Prop := m.valid p.1 ∧ Sound p.2

@[coder_level 3] inductive Step : S × Tap → Event E → S × Tap → Prop where
  | work {s u e t loss} (step : m.step s e u) (available : cfg.offer t e loss) :
      Step (s,t) (.work e loss) (u,push cfg t e loss)
  | viewer {s t} (cmd : Command) :
      Step (s,t) (.viewer cmd) (s,control cfg.capacity cfg.run t cmd)

@[coder_level 3] def layer : Machine (S × Tap) (Event E) where
  init p := m.init p.1 ∧ p.2 = initial cfg.run
  valid := Valid m
  permitted p a := match a with
    | .work e loss => m.permitted p.1 e ∧ cfg.offer p.2 e loss
    | .viewer _ => True
  step := Step m cfg

@[coder_level 3] theorem safe (base : Safe m) : Safe (layer m cfg) := by
  constructor
  · rintro ⟨s,t⟩ ⟨start,eq⟩
    change t = initial cfg.run at eq
    subst t
    exact ⟨base.initial s start,⟨.empty (Nat.zero_lt_succ 0),by simp [initial]⟩,rfl,[],⟨[],rfl⟩,rfl⟩
  · intro p a q valid hit
    change Valid m p at valid
    change Step m cfg p a q at hit
    cases hit with
    | viewer cmd => exact ⟨trivial,valid.1,control_safe valid.2 _ _ _⟩
    | work host ok =>
      obtain ⟨permission,good⟩ := base.transition _ _ _ valid.1 host
      refine ⟨⟨permission,ok⟩,good,?_⟩
      simp only [push]; split
      · exact valid.2
      · exact capture_safe valid.2 _ _

@[coder_level 3] def refinement : Refinement (layer m cfg) m (fun a => a.plan.host.toList) (fun e => [e]) where
  state := Prod.fst
  event a := a.plan.host
  start := fun _ h => h.1
  simulate := by
    intro p a q _ hit
    change Step m cfg p a q at hit
    cases hit with
    | work host ok => exact ⟨host,rfl,fun h => ⟨h,ok⟩⟩
    | viewer => exact ⟨rfl,rfl,trivial⟩

@[coder_level 1] abbrev Base := Execution m (fun e => [e])
@[coder_level 1] abbrev Trace := Execution (layer m cfg) (fun a => [a])

-- Keep the entire interleaving, including failed enqueue bits. Erase only
-- for comparing host traces, not for comparing Scope's own displays.
@[coder_level 3] theorem forward {p q xs} (run : Trace m cfg p xs q) :
    Base m p.1 ((xs.map Event.plan).filterMap Plan.host) q.1 := by
  induction run with
  | nil => exact .nil
  | cons hit _ ih =>
    change Step m cfg _ _ _ at hit
    cases hit with
    | work host _ => exact .cons host ih
    | viewer => exact ih

@[coder_level 3] theorem enabled (nb : Nonblocking m cfg) (s u : S) (t : Tap) (e : E) :
    m.step s e u ↔ ∃ loss v, Step m cfg (s,t) (.work e loss) (u,v) := by
  constructor
  · intro hit
    obtain ⟨loss,ok⟩ := nb s e u hit t
    exact ⟨loss,_,.work hit ok⟩
  · rintro ⟨_,_,hit⟩; cases hit with | work host => exact host

-- Exact characterization at arbitrary products, not just the initial tap.
@[coder_level 3] theorem nonblocking_iff : Nonblocking m cfg ↔
    ∀ s u t e, m.step s e u ↔ ∃ loss v, Step m cfg (s,t) (.work e loss) (u,v) := by
  refine ⟨enabled m cfg,?_⟩
  intro all s e u host t
  obtain ⟨loss,v,hit⟩ := (all s u t e).mp host
  cases hit with | work _ offer => exact ⟨loss,offer⟩

-- Stronger than existence of an observer-off lift: *any* finite placement
-- of attach, disconnect, retry, polling and snapshot commands is allowed.
@[coder_level 3] theorem backward (nb : Nonblocking m cfg) (script : List (Plan E)) (t : Tap) {s u : S}
    (run : Base m s (script.filterMap Plan.host) u) :
    ∃ xs v, xs.map Event.plan = script ∧ Trace m cfg (s,t) xs (u,v) := by
  induction script generalizing s t with
  | nil => cases run; exact ⟨[],t,rfl,.nil⟩
  | cons a rest ih =>
    cases a with
    | viewer cmd =>
      obtain ⟨xs,v,eq,tail⟩ := ih (control cfg.capacity cfg.run t cmd) run
      exact ⟨.viewer cmd :: xs,v,by simp [Event.plan,eq],.cons (Step.viewer cmd) tail⟩
    | work e =>
      simp only [List.filterMap_cons,Plan.host] at run
      cases run with
      | cons host tail =>
        obtain ⟨loss,ok⟩ := nb _ _ _ host t
        obtain ⟨xs,v,eq,more⟩ := ih (push cfg t e loss) tail
        exact ⟨.work e loss :: xs,v,by simp [Event.plan,eq],.cons (Step.work host ok) more⟩

@[coder_level 3] theorem equivalent (nb : Nonblocking m cfg) (script : List (Plan E)) (t : Tap) (s u : S) :
    Base m s (script.filterMap Plan.host) u ↔
    ∃ xs v, xs.map Event.plan = script ∧ Trace m cfg (s,t) xs (u,v) := by
  refine ⟨backward m cfg nb script t,?_⟩
  rintro ⟨xs,v,rfl,h⟩; exact forward m cfg h

@[coder_level 3] theorem prefixes (base : Safe m) {p q xs ys} (reach : Reachable (layer m cfg) p)
    (run : Trace m cfg p (xs ++ ys) q) :
    ∃ u, Trace m cfg p xs u ∧ Trace m cfg u ys q ∧ Valid m u ∧ Reachable m u.1 ∧
      Base m p.1 ((xs.map Event.plan).filterMap Plan.host) u.1 := by
  suffices h : ∃ u, Trace m cfg p xs u ∧ Trace m cfg u ys q ∧ Reachable (layer m cfg) u by
    obtain ⟨u,head,tail,mid⟩ := h
    exact ⟨u,head,tail,(safe m cfg base).reachable mid,(refinement m cfg).reachable mid,forward m cfg head⟩
  induction xs generalizing p with
  | nil => exact ⟨p,.nil,run,reach⟩
  | cons a xs ih =>
    cases run with
    | cons hit tail =>
      obtain ⟨u,first,rest⟩ := ih (.next reach hit) tail
      exact ⟨u,.cons hit first,rest⟩

@[coder_level 3] def drive (t : Tap) : Event E → Tap
  | .work e loss => push cfg t e loss
  | .viewer cmd => control cfg.capacity cfg.run t cmd

-- With unconstrained failure injection even the exact bit schedule lifts.
@[coder_level 3] theorem replay (free : ∀ t e b, cfg.offer t e b) (xs : List (Event E)) (t : Tap) {s u : S}
    (run : Base m s ((xs.map Event.plan).filterMap Plan.host) u) :
    Trace m cfg (s,t) xs (u,xs.foldl (drive cfg) t) := by
  induction xs generalizing s t with
  | nil => cases run; exact .nil
  | cons a xs ih =>
    cases a with
    | viewer cmd => exact .cons (Step.viewer cmd) (ih _ run)
    | work e loss =>
      simp only [List.map_cons,Event.plan,List.filterMap_cons,Plan.host] at run
      cases run with
      | cons host tail => exact .cons (Step.work host (free _ _ loss)) (ih _ tail)

@[coder_level 3] theorem blocking {s u : S} {e : E} (host : m.step s e u) {t : Tap}
    (stuck : ∀ b, ¬ cfg.offer t e b) :
    ¬ Nonblocking m cfg ∧ ∀ b q, ¬ Step m cfg (s,t) (.work e b) q := by
  constructor
  · intro h; obtain ⟨b,ok⟩ := h _ _ _ host t; exact stuck b ok
  · intro b q hit; cases hit with | work _ ok => exact stuck b ok

namespace Example

-- A logical site per admitted model call; neither the actual Sigil visit
-- allocation nor the bytes of a Scope packet are inferred from Session.
@[coder_level 4] def profile : Setup Session.Event where
  run := 42
  capacity := 1
  notice
    | .send id => some ⟨1,⟨12,id.serial,0⟩⟩
    | .post id _ => some ⟨2,⟨12,id.serial,0⟩⟩
    | _ => none
  offer _ _ _ := True

@[coder_level 4] def c := Session.fixture 100
@[coder_level 4] def machine := Session.machine c
@[coder_level 4] def beginRun := Session.initial c
@[coder_level 4] def send (i : Nat) := Session.Event.send (Session.key c i)
@[coder_level 4] def post (i : Nat) := Session.Event.post (Session.key c i)
  (Session.measured (if i = 3 then .complete else .progress))
@[coder_level 4] def hostEvents := [send 1,post 1,send 2,post 2,send 3,post 3]
@[coder_level 4] def pending (s : Session.State) (i : Nat) :=
  Session.dispatched s ⟨64 - i,Session.key c i :: s.tickets.used⟩
@[coder_level 4] def one := Session.posted c (pending beginRun 1) (Session.measured .progress)
@[coder_level 4] def two := Session.posted c (pending one 2) (Session.measured .progress)
@[coder_level 4] def endRun := Session.posted c (pending two 3) (Session.measured .complete)
@[coder_level 4] def allowed : ScopeAttach.Guard := ⟨true,true,true,true,true,true,true,true⟩
@[coder_level 4] def late : List (Event Session.Event) :=
  [.work (send 1) false,.work (post 1) false,.work (send 2) false,
    .viewer (.attach allowed),.viewer .snapshot]
@[coder_level 4] def beforeGap := late ++ [.work (post 2) false,.viewer (.poll 1),
  .work (send 3) false,.work (post 3) false]
@[coder_level 4] def recovery := beforeGap ++ [.viewer (.poll 1),.viewer .disconnect,
  .viewer (.reconnect allowed),.viewer .snapshot]
@[coder_level 4] def overflow := late ++ [.work (post 2) true,.work (send 3) false,.work (post 3) false]
@[coder_level 4] def showAt (xs : List (Event Session.Event)) := xs.foldl (drive profile) (initial 42)

@[coder_level 4] theorem plain : Base machine beginRun hostEvents endRun := by
  have a : machine.step beginRun (send 1) (pending beginRun 1) := rfl
  have b : machine.step (pending beginRun 1) (post 1) one := rfl
  have d : machine.step one (send 2) (pending one 2) := rfl
  have e : machine.step (pending one 2) (post 2) two := rfl
  have g : machine.step two (send 3) (pending two 3) := rfl
  have h : machine.step (pending two 3) (post 3) endRun := rfl
  exact .cons a (.cons b (.cons d (.cons e (.cons g (.cons h .nil)))))

@[coder_level 4] theorem witnesses :
    let first := initial 42
    let host := layer machine profile
    host.init (beginRun,first) ∧ Safe host ∧ Nonblocking machine profile ∧
    Base machine beginRun hostEvents endRun ∧
    Trace machine profile (beginRun,first) recovery (endRun,showAt recovery) ∧
    Trace machine profile (beginRun,first) overflow (endRun,showAt overflow) ∧
    endRun.bill.calls = 3 ∧ endRun.goal.used = 81 ∧ endRun.goal.status = .complete ∧
    (showAt late).late = true ∧ (showAt late).feed.reader.shown = ⟨1,1,.running⟩ ∧
    (showAt beforeGap).feed.reader.shown.cursor = 2 ∧
    (showAt beforeGap).feed.source.cursor = 4 ∧
    (showAt (beforeGap ++ [.viewer (.poll 1)])).feed.reader.mode = .snapshot ∧
    (showAt (beforeGap ++ [.viewer (.poll 1)])).feed.reader.lost = true ∧
    (showAt recovery).feed.reader.shown = ⟨4,2,.idle⟩ ∧
    (showAt recovery).feed.reader.mode = .current ∧ (showAt recovery).feed.reader.lost = true ∧
    (showAt overflow).link = .sealed ∧ (showAt overflow).feed.reader.mode = .offline ∧
    (showAt overflow).feed.reader.shown = ⟨1,1,.running⟩ ∧
    display (showAt overflow) = none ∧ display (showAt beforeGap) = none ∧
    display (showAt recovery) = some ⟨4,2,.idle⟩ ∧ incomplete (showAt recovery) = true := by
  intro first host
  refine ⟨⟨⟨rfl,by simp [Session.Admissible,c,Session.fixture,Option.mem_def]⟩,rfl⟩,
    safe machine profile (Session.safe c),fun _ _ _ _ _ => ⟨false,trivial⟩,plain,
    replay machine profile (fun _ _ _ => trivial) recovery first plain,
    replay machine profile (fun _ _ _ => trivial) overflow first plain,?_⟩
  repeat first | exact rfl | constructor

-- A one-way refinement alone would certify this broken policy as well.
-- Its disconnected observer refuses *both* outcomes on the first send.
@[coder_level 4] theorem backpressure :
    let bad := {profile with offer := fun t _ _ => t.feed.reader.mode ≠ .offline}
    let attached := control 1 42 (initial 42) (.attach allowed)
    let off := control 1 42 attached .disconnect
    Safe (layer machine bad) ∧ Reachable (layer machine bad) (beginRun,off) ∧
    machine.step beginRun (send 1) (pending beginRun 1) ∧ ¬ Nonblocking machine bad ∧
    ∀ b q, ¬ Step machine bad (beginRun,off) (.work (send 1) b) q := by
  intro bad attached off
  have start : Reachable (layer machine bad) (beginRun,initial 42) :=
    .start ⟨⟨rfl,by simp [Session.Admissible,c,Session.fixture,Option.mem_def]⟩,rfl⟩
  have online : Reachable (layer machine bad) (beginRun,attached) :=
    .next start (Step.viewer (s := beginRun) (t := initial 42) (.attach allowed))
  have down : Reachable (layer machine bad) (beginRun,off) :=
    .next online (Step.viewer (s := beginRun) (t := attached) .disconnect)
  have host : machine.step beginRun (send 1) (pending beginRun 1) := rfl
  exact ⟨safe machine bad (Session.safe c),down,host,
    blocking machine bad host (t := off) (fun _ h => h rfl)⟩

end Example
end Coder.System.Observe
