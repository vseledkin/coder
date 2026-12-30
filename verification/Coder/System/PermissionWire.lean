import Coder.System.Composition
import Coder.System.Refinement

/-! Outbound, size-admitted whole frames on one wire. The index is an
accepted-send occurrence, not an RPC id or a transmitted field. A complete
frame may cross before a flush failure. Failure freezes the outstanding
suffix as evidence, not as a claim that the receiver still exists. -/
namespace Coder.System.PermissionWire

@[coder_level 0] structure Frame (α : Type) where
  index : Nat
  payload : α

@[coder_level 1] structure State (α : Type) where
  sent : List (Frame α) := []
  pending : List (Frame α) := []
  writer : Option (Frame α) := none
  written : List (Frame α) := []
  pipe : List (Frame α) := []
  read : List (Frame α) := []
  failed : Bool := false

@[coder_level 1] inductive Event (α : Type) where
  | enqueue (x : α)
  | reject (x : α)
  | take (f : Frame α)
  | write (f : Frame α)
  | read (f : Frame α)
  | fail

variable {α : Type} {s t u : State α} {e : Event α} {f : Frame α}

@[coder_level 1] def push (s : State α) (x : α) : State α :=
  let f := ⟨s.sent.length,x⟩
  {s with sent := s.sent ++ [f],pending := s.pending ++ [f]}

@[coder_level 1] inductive Step : State α → Event α → State α → Prop where
  | enqueue {s : State α} (x : α) : s.failed = false → s.pending.length < 8 →
      Step s (.enqueue x) (push s x)
  | reject {s : State α} (x : α) : s.failed = true ∨ 8 ≤ s.pending.length → Step s (.reject x) s
  | take {s : State α} {f fs} : s.failed = false → s.writer = none → s.pending = f :: fs →
      Step s (.take f) {s with pending := fs, writer := some f}
  | write {s : State α} {f} : s.failed = false → s.writer = some f →
      Step s (.write f) {s with writer := none,written := s.written ++ [f],pipe := s.pipe ++ [f]}
  | read {s : State α} {f fs} : s.pipe = f :: fs →
      Step s (.read f) {s with pipe := fs,read := s.read ++ [f]}
  | fail {s : State α} : s.failed = false → Step s .fail {s with failed := true}

@[coder_invariant, coder_level 2] structure Valid (s : State α) : Prop where
  bound : s.pending.length ≤ 8
  fifo : s.sent = s.written ++ s.writer.toList ++ s.pending
  delivery : s.written = s.read ++ s.pipe
  indices : s.sent.map Frame.index = List.range s.sent.length

-- Downstream permission refers back to the accepted history. Step itself
-- consults only the local stage and availability, not this ghost lookup.
@[coder_level 1] def Next (s : State α) (n : Nat) (f : Frame α) :=
  f.index = n ∧ s.sent[f.index]? = some f

@[coder_level 2] def Allowed (s : State α) : Event α → Prop
  | .enqueue _ => s.failed = false ∧ s.pending.length < 8
  | .reject _ => s.failed = true ∨ 8 ≤ s.pending.length
  | .take f => s.failed = false ∧ s.writer = none ∧ Next s s.written.length f
  | .write f => s.failed = false ∧ s.writer = some f ∧ Next s s.written.length f
  | .read f => Next s s.read.length f ∧ s.read.length < s.written.length
  | .fail => s.failed = false

@[coder_level 2] def system (α : Type) : Machine (State α) (Event α) :=
  ⟨(· = {}),Step,Valid,Allowed⟩

@[coder_level 1] theorem indexed {pre post} (v : Valid s) (cut : s.sent = pre ++ f :: post) :
    Next s pre.length f := by
  have atCut : s.sent[pre.length]? = some f := by
    rw [cut,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]; rfl
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp atCut
  have ids := congrArg (fun xs => xs[pre.length]?) v.indices
  simp only [List.getElem?_map,atCut,List.getElem?_range bound,Option.map_some,Option.some.injEq] at ids
  exact ⟨ids,by rw [ids]; exact atCut⟩

@[coder_level 2] theorem safe : Safe (system α) := by
  constructor
  · rintro s rfl; exact ⟨Nat.zero_le _,rfl,rfl,rfl⟩
  intro s e t v h
  change Valid s at v
  change Step s e t at h
  change Allowed s e ∧ Valid t
  cases h with
  | enqueue x live room =>
    refine ⟨⟨live,room⟩,?_,?_,v.delivery,?_⟩
    · simp [push]; omega
    · simp only [push]; rw [← List.append_assoc,v.fifo]
    · simp [push,v.indices,List.range_succ]
  | reject _ no => exact ⟨no,v⟩
  | take live idle head =>
    have cut := v.fifo
    rw [idle,head] at cut
    simp only [Option.toList_none,List.append_nil] at cut
    have size := v.bound
    rw [head,List.length_cons] at size
    exact ⟨⟨live,idle,indexed v cut⟩,Nat.le_of_succ_le size,
      by simp [cut],v.delivery,v.indices⟩
  | write live busy =>
    have cut := v.fifo
    rw [busy,Option.toList_some,List.append_assoc,List.singleton_append] at cut
    exact ⟨⟨live,busy,indexed v cut⟩,v.bound,by simp [cut],by simp [v.delivery],v.indices⟩
  | read head =>
    have cut := v.fifo
    rw [v.delivery,head,List.append_assoc,List.append_assoc] at cut
    exact ⟨⟨indexed v cut,by simp [v.delivery,head]⟩,v.bound,v.fifo,by simp [v.delivery,head],v.indices⟩
  | fail live => exact ⟨live,v.bound,v.fifo,v.delivery,v.indices⟩

@[coder_level 2] theorem ordered (reach : Reachable (system α) s) :
    s.read <+: s.written ∧ s.written <+: s.sent ∧ s.read <+: s.sent := by
  have v : Valid s := safe.reachable reach
  have reads : s.read <+: s.written := ⟨_,v.delivery.symm⟩
  have writes : s.written <+: s.sent := ⟨_,(v.fifo.trans (List.append_assoc ..)).symm⟩
  exact ⟨reads,writes,reads.trans writes⟩

@[coder_level 2] theorem source (reach : Reachable (system α) s) (hit : Step s (.read f) t) :
    s.sent[f.index]? = some f := (safe.dispatch reach hit).1.2

-- This characterization is deliberately independent of failed: complete
-- bytes already in the pipe need not disappear with the output thread.
@[coder_level 2] theorem readable (v : Valid s) :
    (∃ t, Step s (.read f) t) ↔ s.written[s.read.length]? = some f := by
  rw [v.delivery,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
  constructor
  · rintro ⟨t,hit⟩; cases hit with | read head => rw [head]; rfl
  · intro h
    cases head : s.pipe with
    | nil => simp [head] at h
    | cons g rest =>
      rw [head] at h
      cases Option.some.inj h
      exact ⟨_,.read head⟩

-- A full try_send rejects just this attempt. The next writer take may
-- free space; a permanently disconnected receiver never reopens.
@[coder_level 1] theorem admission (s : State α) (x : α) :
    ((∃ t, Step s (.enqueue x) t) ↔ s.failed = false ∧ s.pending.length < 8) ∧
    (Step s (.reject x) s ↔ s.failed = true ∨ 8 ≤ s.pending.length) ∧
    (∀ t, Step s (.reject x) t → t = s) := by
  refine ⟨⟨?_,fun h => ⟨_,.enqueue _ h.1 h.2⟩⟩,⟨?_,.reject _⟩,?_⟩
  · rintro ⟨_,hit⟩; cases hit; constructor <;> assumption
  · intro hit; cases hit; assumption
  · intro t hit; cases hit; rfl

@[coder_level 2] theorem capacity (reach : Reachable (system α) s) :
    s.sent.length = s.written.length + s.writer.toList.length + s.pending.length ∧
    s.sent.length ≤ s.written.length + 9 := by
  have v : Valid s := safe.reachable reach
  have eq := congrArg List.length v.fifo
  simp only [List.length_append] at eq
  have busy : s.writer.toList.length ≤ 1 := by cases s.writer <;> simp
  have room := v.bound
  exact ⟨eq,by omega⟩

@[coder_level 1] abbrev Trace := Execution (system α) (fun e => [e])

@[coder_level 0] def accepted : Event α → Option α
  | .enqueue x => some x
  | _ => none

@[coder_level 0] def acquired : Event α → Option (Frame α)
  | .take f => some f
  | _ => none

@[coder_level 0] def emitted : Event α → Option (Frame α)
  | .write f => some f
  | _ => none

@[coder_level 0] def received : Event α → Option (Frame α)
  | .read f => some f
  | _ => none

@[coder_level 0] def taken (s : State α) := s.written ++ s.writer.toList

variable {es fs : List (Event α)}

-- These four ordered projections include multiplicity and work even
-- when the segment starts with the writer or channel already occupied.
@[coder_level 2] theorem history (run : Trace s es t) :
    t.sent.map Frame.payload = s.sent.map Frame.payload ++ es.filterMap accepted ∧
    taken t = taken s ++ es.filterMap acquired ∧
    t.written = s.written ++ es.filterMap emitted ∧
    t.read = s.read ++ es.filterMap received := by
  induction run with
  | nil => simp
  | @cons s e t xs u step _ ih =>
    change Step s e t at step
    rw [ih.1,ih.2.1,ih.2.2.1,ih.2.2.2]
    cases step <;> simp_all [taken,accepted,acquired,emitted,received,push,List.filterMap_cons]

@[coder_level 1] theorem split (run : Trace s (es ++ fs) t) :
    ∃ u, Trace s es u ∧ Trace u fs t := by
  generalize eq : es ++ fs = xs at run
  induction run generalizing es with
  | nil => simp at eq; obtain ⟨rfl,rfl⟩ := eq; exact ⟨_,.nil,.nil⟩
  | cons hit tail ih =>
    cases es with
    | nil => rw [List.nil_append] at eq; subst fs; exact ⟨_,.nil,.cons hit tail⟩
    | cons e es =>
      obtain ⟨rfl,rest⟩ := List.cons.inj eq
      obtain ⟨_,left,right⟩ := ih rest
      exact ⟨_,.cons hit left,right⟩

-- Every read identifies a strict earlier send, writer take and whole
-- frame emission, at the same zero-based slot in the respective streams.
@[coder_level 2] theorem provenance (run : Trace {} (es ++ .read f :: fs) t) :
    f.index = (es.filterMap received).length ∧
    (es.filterMap accepted)[f.index]? = some f.payload ∧
    (es.filterMap acquired)[f.index]? = some f ∧
    (es.filterMap emitted)[f.index]? = some f := by
  obtain ⟨u,left,right⟩ := split run
  obtain ⟨a,b,c,d⟩ := history left
  simp [taken] at a b c d
  cases right with
  | cons hit =>
    have reach := left.reachable (.start rfl)
    have ok : Next u u.read.length f ∧ u.read.length < u.written.length := safe.dispatch reach hit
    have v : Valid u := safe.reachable reach
    have pos : f.index < u.written.length := ok.1.1.symm ▸ ok.2
    have same := ok.1.2
    rw [v.fifo,List.append_assoc,List.getElem?_append_left pos] at same
    rw [← a,← b,← c,← d,List.getElem?_map,ok.1.2,List.getElem?_append_left pos]
    exact ⟨ok.1.1,rfl,same,same⟩

-- After failure previously emitted frames may still be read; pending
-- bytes cannot be promoted. New sender attempts are refused stutters.
@[coder_level 2] theorem permanent (closed : s.failed = true) (run : Trace s es t) :
    t.failed = true ∧ t.sent = s.sent ∧ t.pending = s.pending ∧ t.writer = s.writer ∧
    t.written = s.written ∧ s.pipe = es.filterMap received ++ t.pipe ∧
    ∀ e ∈ es, (∃ x, e = .reject x) ∨ ∃ f, e = .read f := by
  induction run with
  | nil => simp [closed]
  | @cons s e t xs u step _ ih =>
    change Step s e t at step
    cases step with
    | reject =>
      obtain ⟨live,a,b,c,d,pipe,rest⟩ := ih closed
      refine ⟨live,a,b,c,d,pipe,?_⟩
      intro e mem
      rcases List.mem_cons.mp mem with rfl|mem
      · exact .inl ⟨_,rfl⟩
      · exact rest e mem
    | read head =>
      obtain ⟨live,a,b,c,d,pipe,rest⟩ := ih closed
      refine ⟨live,a,b,c,d,head.trans (congrArg (List.cons _) pipe),?_⟩
      intro e mem
      rcases List.mem_cons.mp mem with rfl|mem
      · exact .inr ⟨_,rfl⟩
      · exact rest e mem
    | _ => have live : s.failed = false := by assumption
           rw [closed] at live
           contradiction

@[coder_level 2] theorem streams (run : Trace {} es t) :
    (es.filterMap received) <+: (es.filterMap emitted) ∧
    (es.filterMap emitted) <+: (es.filterMap acquired) ∧
    (es.filterMap acquired).map Frame.payload <+: es.filterMap accepted ∧
    (es.filterMap received).map Frame.payload <+: es.filterMap accepted ∧
    ((es.filterMap received).map Frame.index).Nodup := by
  obtain ⟨a,b,c,d⟩ := history run
  simp [taken] at a b c d
  rw [← a,← b,← c,← d]
  have reach := run.reachable (.start rfl)
  have v : Valid t := safe.reachable reach
  obtain ⟨first,_,all⟩ := ordered reach
  have pre : (t.written ++ t.writer.toList) <+: t.sent := ⟨_,v.fifo.symm⟩
  refine ⟨first,List.prefix_append ..,pre.map _,all.map _,?_⟩
  exact (all.map Frame.index).sublist.nodup (by rw [v.indices]; exact List.nodup_range)

-- Wire::send observes acceptance or refusal, not writer/peer progress.
@[coder_level 0] def feedback : Event α → Option (α × Bool)
  | .enqueue x => some (x,true)
  | .reject x => some (x,false)
  | _ => none

-- With the same occupied writer, failure can precede the complete frame,
-- or follow it (e.g. at flush). A subsequent send reports refusal in both.
@[coder_level 2] theorem unknown (live : s.failed = false) (busy : s.writer = some f)
    (drained : s.pipe = []) (x : α) :
    let left : List (Event α) := [.fail,.reject x]
    let right : List (Event α) := [.write f,.fail,.read f,.reject x]
    left.filterMap feedback = right.filterMap feedback ∧
    ∃ a b, Trace s left a ∧ Trace s right b ∧ a.sent = b.sent ∧
      a.failed = true ∧ b.failed = true ∧ a.read = s.read ∧ b.read = s.read ++ [f] ∧
      ∀ fs t, Trace a fs t → t.read = s.read := by
  intro left right
  let a := {s with failed := true}
  let out := {s with writer := none,written := s.written ++ [f],pipe := s.pipe ++ [f]}
  let b := {out with failed := true,pipe := [],read := s.read ++ [f]}
  have halt : Step s .fail a := .fail live
  have send : Step s (.write f) out := .write live busy
  have late : Step {out with failed := true} (.read f) b :=
    .read (fs := []) (by simp [out,drained])
  refine ⟨rfl,a,b,.cons halt (.cons (Step.reject x (.inl rfl)) .nil),
    .cons send (.cons (Step.fail live) (.cons late (.cons (Step.reject x (.inl rfl)) .nil))),
    rfl,rfl,rfl,rfl,rfl,?_⟩
  intro fs t tail
  have rest := (permanent rfl tail).2.2.2.2.2.1
  have nil : fs.filterMap received = [] := (List.append_eq_nil_iff.mp (rest.symm.trans drained)).1
  simpa [nil,a] using (history tail).2.2.2

namespace Controls

-- A generic burst of repeated payloads still has distinct send indices.
@[coder_level 1] def fill (x : α) (s : State α) : Nat → State α
  | 0 => s
  | n+1 => fill x (push s x) n

@[coder_level 2] theorem burst (x : α) (n : Nat) (space : s.pending.length + n ≤ 8)
    (live : s.failed = false) :
    Trace s (List.replicate n (.enqueue x)) (fill x s n) := by
  induction n generalizing s with
  | zero => exact .nil
  | succ n ih =>
    have room : (push s x).pending.length + n ≤ 8 := by simp [push]; omega
    rw [List.replicate_succ]
    exact .cons (Step.enqueue x live (by omega)) (ih room live)

@[coder_level 2] theorem pressure (x : α) :
    let f : Frame α := ⟨0,x⟩
    let busy : State α := {sent := [f],writer := some f}
    let full := fill x busy 8
    Trace {} [.enqueue x,.take f] busy ∧ Trace busy (List.replicate 8 (.enqueue x)) full ∧
    full.pending.length = 8 ∧ full.writer = some f ∧ full.sent.map Frame.index = List.range 9 ∧
    Step full (.reject x) full ∧ (∀ u, ¬Step full (.enqueue x) u) ∧
    ∃ a b, Step full (.write f) a ∧ Step a (.reject x) a ∧
      Step a (.take ⟨1,x⟩) b ∧ Step b (.enqueue x) (push b x) := by
  intro f busy full
  let a := {full with writer := none,written := [f],pipe := [f]}
  let b := {a with writer := some ⟨1,x⟩,pending := a.pending.tail}
  have take : Step (push {} x) (.take f) busy := .take (fs := []) rfl rfl rfl
  have no : ∀ u, ¬ Step full (.enqueue x) u := by
    intro u yes
    have impossible : 8 < 8 := ((admission full x).1.mp ⟨u,yes⟩).2
    exact Nat.lt_irrefl _ impossible
  exact ⟨.cons (Step.enqueue x rfl (by change 0 < 8; decide)) (.cons take .nil),
    burst x 8 (Nat.le_refl 8) rfl,rfl,rfl,rfl,.reject _ (.inr (Nat.le_refl 8)),no,
    a,b,.write rfl rfl,.reject _ (.inr (Nat.le_refl 8)),.take (fs := a.pending.tail) rfl rfl rfl,
    .enqueue _ rfl (by change 7 < 8; decide)⟩

-- An actual sender sees the same enqueue and later refusal for two
-- executions with different delivery. The earlier enqueue alone cannot
-- even justify a peer read step from the immediate post-state.
@[coder_level 2] theorem ambiguous (x y : α) :
    let f : Frame α := ⟨0,x⟩
    let q := push {} x
    let busy : State α := {sent := [f],writer := some f}
    let start : List (Event α) := [.enqueue x,.take f]
    let left := start ++ [.fail,.reject y]
    let right := start ++ [.write f,.fail,.read f,.reject y]
    Step {} (.enqueue x) q ∧ q.read = [] ∧ (∀ t, ¬Step q (.read f) t) ∧
    Trace {} start busy ∧ left.filterMap feedback = right.filterMap feedback ∧
    ∃ a b, Trace {} left a ∧ Trace {} right b ∧ a.sent = b.sent ∧
      a.failed = true ∧ b.failed = true ∧ a.read = [] ∧ b.read = [f] ∧
      ∀ es t, Trace a es t → t.read = [] := by
  intro f q busy start left right
  have accept : Step {} (.enqueue x) q := .enqueue x rfl (by change 0 < 8; decide)
  have take : Step q (.take f) busy := .take (fs := []) rfl rfl rfl
  obtain ⟨_,a,b,l,r,more⟩ := unknown (s := busy) (f := f) rfl rfl rfl y
  refine ⟨accept,rfl,?_,.cons accept (.cons take .nil),rfl,a,b,
    .cons accept (.cons take l),.cons accept (.cons take r),more⟩
  intro t hit; cases hit; contradiction

-- Two identical synthetic payloads. Trying to read the second occurrence
-- first, or to consume the first occurrence twice, is not a valid step.
@[coder_level 2] theorem repeated :
    let f : Frame Nat := ⟨0,47⟩
    let g : Frame Nat := ⟨1,47⟩
    let out : State Nat := {sent := [f,g],written := [f,g],pipe := [f,g]}
    let mid := {out with pipe := [g],read := [f]}
    let endState := {out with pipe := [],read := [f,g]}
    Trace {} [.enqueue 47,.enqueue 47,.take f,.write f,.take g,.write g] out ∧
    Step out (.read f) mid ∧ Step mid (.read g) endState ∧
    (∀ t, ¬Step out (.read g) t) ∧ (∀ t, ¬Step mid (.read f) t) := by
  intro f g out mid endState
  let q := push {} 47
  let a : State Nat := {sent := [f,g],pending := [g],writer := some f}
  let b : State Nat := {sent := [f,g],pending := [g],written := [f],pipe := [f]}
  let c := {b with pending := [],writer := some g}
  have e₁ : Step {} (.enqueue 47) q := .enqueue _ rfl (by change 0 < 8; decide)
  have e₂ : Step q (.enqueue 47) (push q 47) := .enqueue _ rfl (by change 1 < 8; decide)
  have t₁ : Step (push q 47) (.take f) a := .take (fs := [g]) rfl rfl rfl
  have w₁ : Step a (.write f) b := .write rfl rfl
  have t₂ : Step b (.take g) c := .take (fs := []) rfl rfl rfl
  have w₂ : Step c (.write g) out := .write rfl rfl
  have run : Trace {} [.enqueue 47,.enqueue 47,.take f,.write f,.take g,.write g] out :=
    .cons e₁ (.cons e₂ (.cons t₁ (.cons w₁ (.cons t₂ (.cons w₂ .nil)))))
  have one : Step out (.read f) mid := .read (fs := [g]) rfl
  have reach := run.reachable (.start rfl)
  refine ⟨run,one,.read (fs := []) rfl,?_,?_⟩
  · intro t hit
    have bad : 1 = (0 : Nat) := (safe.dispatch reach hit).1.1
    contradiction
  · intro t hit
    have bad : 0 = (1 : Nat) := (safe.dispatch (.next reach one) hit).1.1
    contradiction

-- Minimal countermodel outside the transport. Hold the wire quiescent
-- after a read. Even for monotonically growing, in-order action logs,
-- no fairness or requirement to act follows from the read.
@[coder_level 2] def Follows (s : State α) (acts : Nat → List (Frame α)) : Prop :=
  acts 0 = [] ∧ ∀ n, acts n <+: acts (n+1) ∧ acts (n+1) <+: s.read

@[coder_level 2] theorem inaction (x : α) :
    let f : Frame α := ⟨0,x⟩
    let t : State α := {sent := [f],written := [f],read := [f]}
    Trace {} [.enqueue x,.take f,.write f,.read f] t ∧
    (∃ acts, Follows t acts ∧ f ∈ acts 1) ∧
    ¬ (∀ acts, Follows t acts → ∃ n, f ∈ acts n) := by
  intro f t
  let q := push {} x
  let busy : State α := {sent := [f],writer := some f}
  let out : State α := {sent := [f],written := [f],pipe := [f]}
  have accept : Step {} (.enqueue x) q := .enqueue x rfl (by change 0 < 8; decide)
  have take : Step q (.take f) busy := .take (fs := []) rfl rfl rfl
  have write : Step busy (.write f) out := .write rfl rfl
  have read : Step out (.read f) t := .read (fs := []) rfl
  refine ⟨.cons accept (.cons take (.cons write (.cons read .nil))),?_,?_⟩
  · refine ⟨fun n => if n = 0 then [] else [f],⟨rfl,?_⟩,by simp⟩
    intro n; cases n <;> simp [t]
  · intro eventual
    obtain ⟨n,h⟩ := eventual (fun _ => []) (by simp [Follows])
    contradiction

end Controls
end Coder.System.PermissionWire
