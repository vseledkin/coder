import Coder.System.Observe
import Coder.System.Interleave
import Coder.ScopeWorkspace
import Coder.ScopeHub
import Coder.ScopeNavigation
import Coder.ScopeCatalog

/-! Scope desktop over independent observed chats. Slots are one-based,
assigned in order of first admission, without reuse in this profile. An
admitted alias retains its slot. Catalog keys never address a feed. -/
namespace Coder.System.Selection
open Observe

@[coder_level 1] structure Desktop where
  count : Nat := 0
  window : ScopeWorkspace.View := ⟨0,none⟩
  dirs : List ScopeCatalog.Directory := []
  cameras : Nat → ScopeNavigation.View := fun _ => {}
  sidebar : Bool := true
  toolbar : ScopeWorkspace.Toolbar := {}
  saved : Option String := none

@[coder_level 1] def ids (dirs : List ScopeCatalog.Directory) :=
  (ScopeCatalog.catalog true dirs).map ScopeCatalog.Row.id

@[coder_level 1] inductive UI where
  | arrive (slot : Nat)
  | select (slot : Nat)
  | inspect (key : String)
  | scan (dirs : List ScopeCatalog.Directory)
  | back | toggle | layout | home | zoom (scale : Nat)

@[coder_level 2] def choose (d : Desktop) (i : Nat) : Desktop :=
  {d with window := ScopeWorkspace.step d.window (.select i),saved := none}

@[coder_level 2] def navigate (d : Desktop) (f : ScopeNavigation.View → ScopeNavigation.View) : Desktop :=
  if d.saved.isSome || d.window.graph == 0 then d else
    {d with cameras := fun i => if i = d.window.graph then f (d.cameras i) else d.cameras i}

@[coder_level 3] def edit (taps : Nat → Tap) (d : Desktop) : UI → Desktop
  | .arrive i =>
    if ScopeHub.admit .other d.count none = some i ∧ (taps i).link = .live then
      choose {d with count := i,sidebar := true} i
    else d
  | .select i => if 0 < i ∧ i ≤ d.count then choose d i else d
  | .inspect key => if key ∈ ids d.dirs then {d with saved := some key} else d
  | .scan dirs => {d with dirs := dirs,saved := d.saved.filter fun k => (ids dirs).contains k}
  | .back => {d with saved := none,sidebar := d.sidebar || d.count == 0}
  | .toggle => {d with sidebar := !d.sidebar}
  | .layout => {d with toolbar := ScopeWorkspace.layout d.toolbar}
  | .home => navigate d ScopeNavigation.home
  | .zoom n => navigate d (fun v => ScopeNavigation.zoom v n)

@[coder_invariant, coder_level 2] def Aligned (d : Desktop) : Prop :=
  d.count ≤ 16 ∧ d.window.graph ≤ d.count ∧ (d.window.graph = 0 ↔ d.count = 0) ∧
  ∀ k, d.saved = some k → k ∈ ids d.dirs

@[coder_level 2] theorem retains (d : Desktop) (taps : Nat → Tap) (dirs : List ScopeCatalog.Directory)
    (key : String) : (edit taps d (.scan dirs)).saved = some key ↔
    d.saved = some key ∧ key ∈ ids dirs := by
  simp [edit,Option.filter]; cases d.saved <;> simp <;> grind

@[coder_level 3] theorem alignment (d : Desktop) (ok : Aligned d) (taps : Nat → Tap) (a : UI) :
    Aligned (edit taps d a) := by
  obtain ⟨cap,range,zero,found⟩ := ok
  cases a with
  | arrive i =>
    simp only [edit]; split
    · rename_i h
      have hi := h.1
      simp [ScopeHub.admit] at hi
      simp [Aligned,choose,ScopeWorkspace.step]; omega
    · exact ⟨cap,range,zero,found⟩
  | select i =>
    simp only [edit]; split
    · simp [Aligned,choose,ScopeWorkspace.step,cap]; omega
    · exact ⟨cap,range,zero,found⟩
  | scan ds => exact ⟨cap,range,zero,fun k h => ((retains d taps ds k).mp h).2⟩
  | inspect k =>
    simp only [edit]; split
    · exact ⟨cap,range,zero,by simp_all⟩
    · exact ⟨cap,range,zero,found⟩
  | back => exact ⟨cap,range,zero,by simp [edit]⟩
  | home | zoom => simp only [edit,navigate]; split <;> exact ⟨cap,range,zero,found⟩
  | _ => exact ⟨cap,range,zero,found⟩

@[coder_level 3] theorem provenance (d : Desktop) (ok : Aligned d) (key : String)
    (selected : d.saved = some key) :
    ∃ r : ScopeCatalog.Row, r.id = key ∧ ∃ dir ∈ d.dirs, ScopeCatalog.inspect dir = some r := by
  obtain ⟨r,mem,eq⟩ := List.mem_map.mp (ok.2.2.2 key selected)
  exact ⟨r,eq,ScopeCatalog.provenance d.dirs r mem⟩

variable {S E : Type}
@[coder_level 1] structure State (S : Type) where
  lanes : Nat → S × Tap
  desk : Desktop := {}

@[coder_level 1] inductive Panel where
  | empty
  | saved (key : String)
  | live (slot : Nat) (camera : ScopeNavigation.View) (shown : Option ScopeStream.View)
         (lost incomplete : Bool)

@[coder_level 3] def screen (s : State S) : Panel :=
  let d := s.desk
  match d.saved with
  | some key => .saved key
  | none => if d.count = 0 then .empty else
    let i := d.window.graph
    let t := (s.lanes i).2
    .live i (d.cameras i) (display t) t.feed.reader.lost (incomplete t)

@[coder_level 3] theorem saved_only (s : State S) (k : String) (hit : s.desk.saved = some k)
    (link : ScopeWorkspace.Link) : screen s = .saved k ∧
    ScopeWorkspace.sessions s.desk.count s.desk.saved.isSome = .saved ∧
    ScopeWorkspace.report ⟨s.desk.sidebar,s.desk.saved.isSome,link⟩ = (6,false) := by
  simp [screen,hit,ScopeWorkspace.sessions,ScopeWorkspace.report]

@[coder_level 1] inductive Action (E : Type) where
  | ui (a : UI)
  | feed (i : Nat) (a : Observe.Event E)

@[coder_level 1] def localAt (j : Nat) : Action E → Option (Observe.Event E)
  | .ui _ => none
  | .feed i a => if i = j then some a else none

variable (m : Nat → Machine S E) (cfg : Nat → Setup E)

@[coder_level 3] def allFeeds := interleave fun i => layer (m i) (cfg i)

@[coder_invariant, coder_level 3] def Valid (s : State S) : Prop :=
  (∀ i, Observe.Valid (m i) (s.lanes i)) ∧ Aligned s.desk

@[coder_level 3] def mutate (s : State S) (a : UI) : State S :=
  {s with desk := edit (fun i => (s.lanes i).2) s.desk a}

@[coder_level 3] inductive Step : State S → Action E → State S → Prop where
  | ui {s} (a : UI) : Step s (.ui a) (mutate s a)
  | feed {s i a lanes} (h : (allFeeds m cfg).step s.lanes (i,a) lanes) :
      Step s (.feed i a) ⟨lanes,s.desk⟩

@[coder_level 3] def machine : Machine (State S) (Action E) where
  init s := (allFeeds m cfg).init s.lanes ∧ s.desk = {}
  valid := Valid m
  permitted s a := match a with
    | .ui _ => True
    | .feed i e => (allFeeds m cfg).permitted s.lanes (i,e)
  step := Step m cfg

@[coder_level 3] theorem safe (base : ∀ i, Safe (m i)) : Safe (machine m cfg) := by
  have ok : Safe (allFeeds m cfg) := interleave_safe _ fun i => Observe.safe (m i) (cfg i) (base i)
  constructor
  · rintro s ⟨h,d⟩
    exact ⟨ok.initial _ h,by rw [d]; simp [Aligned]⟩
  · intro s a u valid hit
    change Valid m s at valid
    change Step m cfg s a u at hit
    cases hit with
    | ui a => exact ⟨trivial,valid.1,alignment s.desk valid.2 _ a⟩
    | feed h =>
      obtain ⟨perm,next⟩ := ok.transition _ _ _ valid.1 h
      exact ⟨perm,next,valid.2⟩

@[coder_level 3] def feeds : Projection (machine m cfg) (allFeeds m cfg) where
  state := State.lanes
  event a := match a with | .ui _ => none | .feed i e => some (i,e)
  start := fun _ h => h.1
  simulate := by
    intro s a u hit
    change Step m cfg s a u at hit
    cases hit with
    | ui => rfl
    | feed h => exact h

@[coder_level 3] def projection (i : Nat) : Projection (machine m cfg) (layer (m i) (cfg i)) :=
  (feeds m cfg).compose (focus (fun j => layer (m j) (cfg j)) i)

@[coder_level 1] abbrev Trace := Execution (machine m cfg) (fun a => [a])

@[coder_level 3] theorem hidden {s t : State S} {i a} (h : Step m cfg s (.feed i a) t)
    (off : s.desk.saved.isSome ∨ i ≠ s.desk.window.graph) :
    t.desk = s.desk ∧ screen t = screen s ∧ ∀ j, j ≠ i → t.lanes j = s.lanes j := by
  cases h with
  | feed step =>
    refine ⟨rfl,?_,step.2⟩
    rcases off with saved | other
    · obtain ⟨k,hk⟩ := Option.isSome_iff_exists.mp saved
      simp [screen,hk]
    · simp [screen,step.2 _ (Ne.symm other)]

@[coder_level 3] theorem local_run {s t xs} (run : Trace m cfg s xs t) (i : Nat) :
    Observe.Trace (m i) (cfg i) (s.lanes i) (xs.filterMap (localAt i)) (t.lanes i) := by
  induction run with
  | nil => exact .nil
  | @cons s a u xs t hit _ ih =>
    change Step m cfg s a u at hit
    cases hit with
    | ui => exact ih
    | @feed j a lanes h =>
      by_cases same : j = i
      · subst j
        simp only [List.singleton_append,List.filterMap_cons,localAt,ite_true]
        exact .cons h.1 ih
      · simp only [List.singleton_append,List.filterMap_cons,localAt,ite_eq_right same]
        rw [← h.2 i (Ne.symm same)]
        exact ih

@[coder_level 3] theorem exact_tap {s t xs} (run : Trace m cfg s xs t) (i : Nat) :
    (t.lanes i).2 = (xs.filterMap (localAt i)).foldl (drive (cfg i)) (s.lanes i).2 := by
  suffices h : ∀ p q ys, Observe.Trace (m i) (cfg i) p ys q →
      q.2 = ys.foldl (drive (cfg i)) p.2 from h _ _ _ (local_run m cfg run i)
  intro p q ys h
  induction h with
  | nil => rfl
  | cons hit _ ih =>
    change Observe.Step (m i) (cfg i) _ _ _ at hit
    cases hit <;> exact ih

-- No other lane, ordering of switches, catalog refresh or navigation
-- can change the observed loss history for this chat.
@[coder_level 3] theorem separated {s t u v xs ys} (i : Nat)
    (one : Trace m cfg s xs t) (two : Trace m cfg u ys v)
    (start : (s.lanes i).2 = (u.lanes i).2)
    (same : xs.filterMap (localAt i) = ys.filterMap (localAt i)) :
    (t.lanes i).2 = (v.lanes i).2 ∧
    (t.lanes i).2.feed.reader.lost = (v.lanes i).2.feed.reader.lost := by
  rw [exact_tap m cfg one i,exact_tap m cfg two i,start,same]; exact ⟨rfl,rfl⟩

@[coder_level 3] theorem prefixes (base : ∀ i, Safe (m i)) {s t xs ys}
    (reach : Reachable (machine m cfg) s) (run : Trace m cfg s (xs ++ ys) t) :
    ∃ u, Trace m cfg s xs u ∧ Trace m cfg u ys t ∧ Valid m u ∧ ∀ i,
      Reachable (m i) (u.lanes i).1 ∧ Base (m i) (s.lanes i).1
        (((xs.filterMap (localAt i)).map Event.plan).filterMap Plan.host) (u.lanes i).1 := by
  suffices h : ∃ u, Trace m cfg s xs u ∧ Trace m cfg u ys t ∧ Reachable (machine m cfg) u by
    obtain ⟨u,head,tail,mid⟩ := h
    refine ⟨u,head,tail,(safe m cfg base).reachable mid,fun i => ⟨?_,?_⟩⟩
    · exact (Observe.refinement (m i) (cfg i)).reachable ((projection m cfg i).reachable mid)
    · exact Observe.forward (m i) (cfg i) (local_run m cfg head i)
  induction xs generalizing s with
  | nil => exact ⟨s,.nil,run,reach⟩
  | cons a xs ih =>
    cases run with
    | cons hit tail =>
      obtain ⟨u,first,rest⟩ := ih (.next reach hit) tail
      exact ⟨u,.cons hit first,rest⟩

@[coder_level 1] def hosts (s : State S) := fun i => (s.lanes i).1

@[coder_level 1] def project : Action E → Option (Nat × E)
  | .feed i (.work e _) => some (i,e)
  | _ => none

@[coder_level 1] def mask : Action E → Action E
  | .feed i (.work e _) => .feed i (.work e false)
  | a => a

@[coder_level 3] theorem forward {s t xs} (run : Trace m cfg s xs t) :
    Base (interleave m) (hosts s) (xs.filterMap project) (hosts t) := by
  induction run with
  | nil => exact .nil
  | @cons s a u xs t hit _ ih =>
    change Step m cfg s a u at hit
    cases hit with
    | ui => exact ih
    | @feed i a lanes h =>
      have frame : ∀ j, j ≠ i → (lanes j).1 = (s.lanes j).1 := fun j ne => congrArg Prod.fst (h.2 j ne)
      have localStep : Observe.Step (m i) (cfg i) (s.lanes i) a (lanes i) := h.1
      generalize e1 : s.lanes i = p at localStep
      generalize e2 : lanes i = q at localStep
      cases localStep with
      | work host =>
        exact .cons (e := (i,_)) (t := fun j => (lanes j).1) ⟨by simp only [hosts,e1,e2]; exact host,frame⟩ ih
      | viewer =>
        have eq : hosts s = (fun j => (lanes j).1) := by
          funext j; by_cases eq : j = i
          · subst j; simp [hosts,e1,e2]
          · exact (frame j eq).symm
        rw [eq]; exact ih

@[coder_level 1] def put (s : State S) (i : Nat) (p : S × Tap) : State S :=
  {s with lanes := fun j => if j = i then p else s.lanes j}

@[coder_level 3] theorem at_lane {s : State S} {i a p}
    (hit : Observe.Step (m i) (cfg i) (s.lanes i) a p) :
    Step m cfg s (.feed i a) (put s i p) := by
  apply Step.feed
  exact ⟨by simp; exact hit,fun j ne => by simp [ne]⟩

-- A schedule fixes every UI operation and destination, not the outcome
-- of a nonblocking enqueue. Even hidden lanes retain every host successor.
@[coder_level 3] theorem backward (nb : ∀ i, Nonblocking (m i) (cfg i))
    (script : List (Action E)) (s : State S) {u : Nat → S}
    (run : Base (interleave m) (hosts s) (script.filterMap project) u) :
    ∃ xs t, xs.map mask = script.map mask ∧ Trace m cfg s xs t ∧ hosts t = u := by
  induction script generalizing s with
  | nil => cases run; exact ⟨[],s,rfl,.nil,rfl⟩
  | cons a xs ih =>
    cases a with
    | ui cmd =>
      obtain ⟨ys,v,eq,tail,finish⟩ := ih (mutate s cmd) run
      exact ⟨.ui cmd :: ys,v,by simp [mask,eq],.cons (Step.ui cmd) tail,finish⟩
    | feed i e =>
      cases e with
      | viewer cmd =>
        let pair := ((s.lanes i).1,control (cfg i).capacity (cfg i).run (s.lanes i).2 cmd)
        have unchanged : hosts (put s i pair) = hosts s := by
          funext j; by_cases eq : j = i <;> simp [hosts,put,pair,eq]
        obtain ⟨ys,v,eq,tail,finish⟩ := ih (put s i pair) (by rw [unchanged]; exact run)
        have hit : Step m cfg s (.feed i (.viewer cmd)) (put s i pair) :=
          at_lane m cfg (.viewer cmd)
        exact ⟨.feed i (.viewer cmd) :: ys,v,by simp [mask,eq],.cons hit tail,finish⟩
      | work e loss =>
        simp only [List.filterMap_cons,project] at run
        cases run with
        | @cons _ _ mid _ _ host rest =>
          obtain ⟨b,v,take⟩ := (Observe.enabled (m i) (cfg i) (nb i) (s.lanes i).1 (mid i)
            (s.lanes i).2 e).mp host.1
          have eq : hosts (put s i (mid i,v)) = mid := by
            funext j; by_cases same : j = i
            · simp [hosts,put,same]
            · simp [hosts,put,same,host.2 j same]
          obtain ⟨ys,t,same,tail,finish⟩ := ih (put s i (mid i,v)) (by rw [eq]; exact rest)
          exact ⟨.feed i (.work e b) :: ys,t,by simp [mask,same],
            .cons (at_lane m cfg take) tail,finish⟩

@[coder_level 3] theorem equivalent (nb : ∀ i, Nonblocking (m i) (cfg i))
    (script : List (Action E)) (s : State S) (u : Nat → S) :
    Base (interleave m) (hosts s) (script.filterMap project) u ↔
    ∃ xs t, xs.map mask = script.map mask ∧ Trace m cfg s xs t ∧ hosts t = u := by
  refine ⟨backward m cfg nb script s,?_⟩
  rintro ⟨xs,t,eq,run,rfl⟩
  have keep (ys : List (Action E)) : (ys.map mask).filterMap project = ys.filterMap project := by
    have law : (project : Action E → _) ∘ mask = project := by
      funext a; cases a with
      | ui => rfl
      | feed i e => cases e <;> rfl
    rw [List.filterMap_map,law]
  rw [← keep script,← eq,keep]; exact forward m cfg run

open ScopeStream

@[coder_level 3] theorem emit_loss (t : Tap) (b : Bool) :
    (emit t b).feed.reader.lost = t.feed.reader.lost := by
  simp only [emit]; split <;> rfl

@[coder_level 3] theorem push_loss (c : Setup E) (t : Tap) (e : E) (b : Bool) :
    (push c t e b).feed.reader.lost = t.feed.reader.lost := by
  simp only [push]; split
  · rfl
  · simp only [capture]; split; rfl; split; rfl; split; rfl
    split; rfl; split; rfl; exact emit_loss _ _

@[coder_level 3] theorem control_loss (cap run : Nat) (t : Tap) (a : Command)
    (lost : t.feed.reader.lost = true) : (control cap run t a).feed.reader.lost = true := by
  cases a with
  | attach =>
    simp only [Observe.control,attach]; split
    · split; exact lost; rw [emit_loss]; exact lost
    · exact lost
  | poll =>
    simp only [Observe.control]; split; exact lost
    simp only [poll]; split
    · split
      · rfl
      · simp [batch,close,gap,lost]; split <;> split <;> rfl
    · exact lost
  | snapshot =>
    simp only [Observe.control]; split; exact lost; split
    · simp only [Observe.sync,snapshot]; split <;> simp [close,lost]
    · exact lost
  | disconnect => simp only [Observe.control]; split <;> exact lost
  | reconnect => simp only [Observe.control]; split; exact lost; split <;> exact lost

@[coder_level 3] theorem sticky {s t xs} (run : Trace m cfg s xs t) (i : Nat)
    (lost : (s.lanes i).2.feed.reader.lost = true) : (t.lanes i).2.feed.reader.lost = true := by
  rw [exact_tap m cfg run i]
  generalize xs.filterMap (localAt i) = ys
  generalize (s.lanes i).2 = tap at *
  induction ys generalizing tap with
  | nil => exact lost
  | cons a ys ih =>
    apply ih
    cases a with
    | work => simp [drive,push_loss,lost]
    | viewer => exact control_loss _ _ _ _ lost

@[coder_level 3] theorem fresh (d : Desktop) (taps : Nat → Tap) (room : d.count < 16)
    (on : (taps (d.count + 1)).link = .live) :
    let next := edit taps d (.arrive (d.count + 1))
    next.count = d.count + 1 ∧ next.window.graph = d.count + 1 ∧
    next.saved = none ∧ next.sidebar = true ∧ next.cameras = d.cameras := by
  simp [edit,(ScopeHub.fresh d.count room none).1,on,choose,ScopeWorkspace.step]

@[coder_level 3] theorem single_camera (d : Desktop) (taps : Nat → Tap) (scale : Nat)
    (live : d.saved = none) (shown : d.window.graph ≠ 0) :
    let next := edit taps d (.zoom scale)
    let v := next.cameras d.window.graph
    next.window.graph = d.window.graph ∧ 1000 ≤ v.scale ∧ v.scale ≤ 100000 ∧
    ∀ j, j ≠ d.window.graph → next.cameras j = d.cameras j := by
  have h := ScopeNavigation.limits scale
  simp [edit,navigate,live,shown,ScopeNavigation.zoom,h.1,h.2]; grind

@[coder_level 3] theorem selected (s : State S) (ok : Valid m s) {j camera v loss partialFlag}
    (active : screen s = .live j camera (some v) loss partialFlag) :
    s.desk.saved = none ∧ j = s.desk.window.graph ∧ 0 < j ∧ j ≤ s.desk.count ∧
    camera = s.desk.cameras j ∧ loss = (s.lanes j).2.feed.reader.lost ∧
    partialFlag = incomplete (s.lanes j).2 ∧ v = (s.lanes j).2.feed.source := by
  cases h : s.desk.saved with
  | some k => simp [screen,h] at active
  | none =>
    by_cases z : s.desk.count = 0
    · simp [screen,h,z] at active
    simp [screen,h,z] at active
    obtain ⟨rfl,rfl,hit,rfl,rfl⟩ := active
    exact ⟨rfl,rfl,Nat.pos_of_ne_zero (mt ok.2.2.2.1.mp z),ok.2.2.1,rfl,rfl,rfl,
      (display_sound (ok.1 _).2 hit).2.2⟩

-- Alias classification is supplied by the authenticated registry. After
-- matching an interrupted slot the resume is a feed action, not arrival.
@[coder_level 3] theorem resume (s : State S) (i : Nat) (g : ScopeAttach.Guard)
    (known : 0 < i ∧ i ≤ s.desk.count) (live : (s.lanes i).2.link = .live)
    (offline : (s.lanes i).2.feed.reader.mode = .offline) (accepted : ScopeAttach.admit g = true) :
    ScopeHub.admit .occupied s.desk.count none = none ∧
    ScopeHub.admit (.interrupted i) s.desk.count none = some i ∧
    edit (fun j => (s.lanes j).2) s.desk (.arrive i) = s.desk ∧
    ∃ t, Step m cfg s (.feed i (.viewer (.reconnect g))) t ∧ t.desk = s.desk ∧
      hosts t = hosts s ∧ (t.lanes i).2.feed.reader.mode = .snapshot ∧
      (t.lanes i).2.feed.reader.lost = (s.lanes i).2.feed.reader.lost := by
  refine ⟨ScopeHub.active_reserved ..,ScopeHub.recover ..,?_,?_⟩
  · have no : ScopeHub.admit .other s.desk.count none ≠ some i := by
      simp [ScopeHub.admit]; omega
    simp [edit,no]
  · let p := ((s.lanes i).1,Observe.control (cfg i).capacity (cfg i).run (s.lanes i).2 (.reconnect g))
    refine ⟨put s i p,at_lane m cfg (.viewer _),rfl,?_,?_⟩
    · funext j; by_cases eq : j = i <;> simp [hosts,put,p,eq]
    · simp [put,p,Observe.control,live,offline,accepted,ScopeStream.reconnect]

namespace Demo
open Observe.Example

-- Independent copies of the same fixture deliberately reuse the inner
-- visit numbers. The outer key owns the channel; reader runs are distinct.
@[coder_level 4] def hostsAt (_ : Nat) := Observe.Example.machine
@[coder_level 4] def config (i : Nat) := {profile with run := 42 + i}
@[coder_level 4] def start : State Session.State :=
  {lanes := fun i => (beginRun,initial (config i).run)}

-- A witness calculator only. Each proposed session target is checked
-- against the imported machine separately in `Checks` before use.
@[coder_level 4] def proposed (s : Session.State) : Session.Event → Session.State
  | .send id => pending s id.serial
  | .post _ r => Session.posted c s r
  | _ => s

@[coder_level 4] def advance (s : State Session.State) : Action Session.Event → State Session.State
  | .ui a => mutate s a
  | .feed i a =>
    let p := s.lanes i
    let next := match a with | .work e _ => proposed p.1 e | _ => p.1
    put s i (next,drive (config i) p.2 a)

@[coder_level 4] def Checks (s : State Session.State) : Action Session.Event → Prop
  | .feed i (.work e _) => (hostsAt i).step (s.lanes i).1 e (proposed (s.lanes i).1 e)
  | _ => True

@[coder_level 4] theorem checked (s : State Session.State) (a : Action Session.Event)
    (ok : Checks s a) : Step hostsAt config s a (advance s a) := by
  cases a with
  | ui a => exact .ui a
  | feed i e =>
    cases e with
    | work e b => exact at_lane hostsAt config (.work ok trivial)
    | viewer cmd => exact at_lane hostsAt config (.viewer cmd)

@[coder_level 4] def ready : State Session.State → List (Action Session.Event) → Prop
  | _, [] => True
  | s, a :: xs => Checks s a ∧ ready (advance s a) xs

@[coder_level 4] theorem execute {s xs} (ok : ready s xs) :
    Trace hostsAt config s xs (xs.foldl advance s) := by
  induction xs generalizing s with
  | nil => exact .nil
  | cons a xs ih => exact .cons (checked s a ok.1) (ih ok.2)

@[coder_level 4] def openLane (i scale : Nat) : List (Action Session.Event) :=
  [.feed i (.viewer (.attach allowed)),.ui (.arrive i),.feed i (.viewer .snapshot),
   .ui (.zoom scale),.feed i (.work (send 1) false),.feed i (.viewer (.poll 1))]

@[coder_level 4] def setup := openLane 1 20000 ++ openLane 2 30000 ++ [.ui (.select 1)]
@[coder_level 4] def background : List (Action Session.Event) :=
  [.feed 2 (.work (post 1) false),.feed 2 (.work (send 2) false),.feed 2 (.viewer (.poll 1))]
@[coder_level 4] def details : List (Action Session.Event) :=
  [.ui (.scan [ScopeCatalog.fixture 1 9]),.ui (.inspect (ScopeCatalog.fixtureId 1))]
@[coder_level 4] def reconnect : List (Action Session.Event) :=
  [.feed 2 (.viewer .disconnect),.feed 2 (.viewer (.reconnect allowed)),.feed 2 (.viewer .snapshot),
    .ui .toggle,.ui .layout,.ui (.zoom 1000)]
@[coder_level 4] def switches : List (Action Session.Event) := [.ui (.select 2),.ui (.select 1)]

@[coder_level 4] def both := setup.foldl advance start
@[coder_level 4] def behind := background.foldl advance both
@[coder_level 4] def inspected := details.foldl advance behind
@[coder_level 4] def restored := reconnect.foldl advance inspected
@[coder_level 4] def second := mutate restored (.select 2)
@[coder_level 4] def again := mutate second (.select 1)
@[coder_level 4] def app := Selection.machine hostsAt config

@[coder_level 4] theorem witnesses :
    app.init start ∧ Safe app ∧ (∀ i, Nonblocking (hostsAt i) (config i)) ∧
    Trace hostsAt config start (setup ++ background ++ details ++ reconnect ++ switches) again ∧
    Reachable app again := by
  have init : app.init start :=
    ⟨fun _ => ⟨⟨rfl,by simp [Session.Admissible,c,Session.fixture,Option.mem_def]⟩,rfl⟩,rfl⟩
  have ok : Safe app := Selection.safe hostsAt config (fun _ => Session.safe c)
  have run : Trace hostsAt config start (setup ++ background ++ details ++ reconnect ++ switches) again := by
    have readyAll : ready start (setup ++ background ++ details ++ reconnect ++ switches) := by
      repeat first | exact True.intro | exact rfl | constructor
    exact execute readyAll
  have endReach : Reachable app again := by
    have closes {s t xs} (run : Trace hostsAt config s xs t) (h : Reachable app s) : Reachable app t := by
      induction run with
      | nil => exact h
      | cons hit _ ih => exact ih (.next h hit)
    exact closes run (.start init)
  exact ⟨init,ok,fun _ _ _ _ _ _ => ⟨false,trivial⟩,run,endReach⟩

@[coder_level 4] theorem background_gap :
    screen both = .live 1 (ScopeNavigation.zoom {} 20000) (some ⟨1,1,.running⟩) false false ∧
    screen behind = screen both ∧
    (behind.lanes 1).1.bill.calls = 0 ∧
    (behind.lanes 2).1.bill.calls = 1 ∧
    (behind.lanes 2).2.feed.reader.lost = true ∧
    (behind.lanes 2).2.feed.reader.mode = .snapshot := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

@[coder_level 4] theorem saved_reconnect :
    screen inspected = .saved (ScopeCatalog.fixtureId 1) ∧
    screen restored = screen inspected ∧
    restored.desk.window.graph = 1 ∧
    restored.desk.sidebar = false ∧
    restored.desk.toolbar.stacked = true := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

@[coder_level 4] theorem restored_graphs :
    screen second = .live 2 (ScopeNavigation.zoom {} 30000) (some ⟨3,2,.running⟩) true true ∧
    screen again = screen both ∧
    (again.lanes 2).2.feed.reader.lost = true ∧
    (again.lanes 1).2.feed.reader.lost = false := by
  exact ⟨rfl,rfl,rfl,rfl⟩

end Demo
end Coder.System.Selection
