import Coder.System.ChatPortHistory
import Coder.System.ChatReplay

namespace Coder.System.ChatPort
open ChatAttempts (Line Barrier)

-- Expand a peer line only when there is a real peer. The refusal case
-- takes no channel step and cannot manufacture a launch or a receipt.
@[coder_level 3] theorem expand {n key : Nat} {s t : ChatAttempts.State} {ls : List Line}
    (run : ChatAttempts.Trace n key s ls t) (v : ChatAttempts.Valid n s) (call i : Nat) :
    ∃ xs, Trace call n key (idle s i) xs (idle t (i + (ls.filterMap Line.peer).length)) ∧
      lines xs = ls := by
  induction run generalizing i with
  | nil => exact ⟨[],.nil,rfl⟩
  | @cons s l t ls u hit _ ih =>
    obtain ⟨ok,vt,_⟩ := ChatAttempts.preserve v hit
    cases h : l.peer with
    | none =>
      obtain ⟨xs,tail,eq⟩ := ih vt i
      refine ⟨⟨none,some l⟩ :: xs,?_,by simp [lines] at eq ⊢; exact eq⟩
      simp only [List.singleton_append,List.filterMap_cons,h]
      exact .cons (t := idle t i) ⟨h,hit,rfl⟩ tail
    | some p =>
      obtain ⟨xs,tail,eq⟩ := ih vt (i+1)
      have perm := ok.2.2
      rw [h] at perm
      obtain ⟨same,auth,_⟩ := perm
      let k := next call (idle s i)
      have ready : Ready call (idle s i) k := ⟨ok.1,(ChatAttempts.grant s).mpr (by rwa [same] at auth),rfl⟩
      have endBind : l.peer = some ⟨k.key,p.barrier⟩ := by rw [h]; simp [k,next,idle,← same]
      refine ⟨⟨some (.issue k),none⟩ :: ⟨some (.launch k),none⟩ ::
        ⟨some (.produce k p.barrier),none⟩ :: ⟨some (.enqueue k p.barrier),none⟩ ::
        ⟨some (.consume k p.barrier),some l⟩ :: xs,?_,by simp [lines] at eq ⊢; exact eq⟩
      simp only [List.singleton_append,List.filterMap_cons,h,List.length_cons]
      rw [show i + ((ls.filterMap Line.peer).length+1) = i+1+(ls.filterMap Line.peer).length by omega]
      let a : Port.State Tag Barrier := {issued := i+1,retired := i,slot := some (k,.issued)}
      let b := {a with slot := some (k,.working)}
      let c := {a with slot := some (k,.answered p.barrier)}
      let d := {c with queue := some (k,p.barrier)}
      exact .cons (t := State.mk s a) ⟨ready,rfl,Port.Step.issue rfl⟩
        (.cons (t := State.mk s b) ⟨trivial,rfl,Port.Step.launch rfl⟩
        (.cons (t := State.mk s c) ⟨trivial,rfl,Port.Step.produce rfl⟩
        (.cons (t := State.mk s d) ⟨trivial,rfl,Port.Step.enqueue rfl rfl⟩
        (.cons (t := idle t (i+1)) ⟨endBind,hit,Port.Step.consume rfl⟩ tail))))

-- These are lifts of the *closed observations*, not evidence that all
-- intermediate channel cuts were observed by the Rust harness.
@[coder_level 4] theorem replay (call : Nat) (c : ChatReplay.Scenario) (mem : c ∈ ChatReplay.cases) :
    let r := ChatReplay.trial c
    ∃ xs t, Trace call c.limit c.key (start c.limit c.key) xs t ∧ lines xs = r.1 ∧
      t.chat = r.2 ∧ t.chat.stopped = true ∧ t.channel.slot = none ∧
      t.channel.retired = (r.1.filterMap Line.peer).length ∧
      (r.1.filterMap Line.peer) = ((wire xs).filterMap PortHistory.receipt).map decode := by
  intro r
  obtain ⟨path,stop⟩ := ChatReplay.witnesses.2.2.2 c mem
  obtain ⟨xs,h,eq⟩ := expand path ((ChatAttempts.safe ..).initial _ rfl) call 0
  exact ⟨xs,_,h,eq,rfl,stop,rfl,Nat.zero_add _,eq ▸ (project h).2.2⟩

-- At a success the fixture's nonzero usage ordinal counts exactly the
-- retired operations, not launches, retry notices or refused selections.
@[coder_level 3] theorem settled {call n key : Nat} {xs : List Event} {t : State}
    (run : Trace call n key (start n key) xs t) (booked : ChatAttempts.usage (lines xs) ≠ 0) :
    t.chat.stopped = true ∧ t.channel.slot = none ∧ t.channel.queue = none ∧
    t.channel.issued = t.channel.retired ∧ t.channel.retired = ChatAttempts.usage (lines xs) := by
  obtain ⟨host,wireRun,eq⟩ := project run
  obtain ⟨used,len,stop⟩ := ChatAttempts.posted host ((ChatAttempts.safe ..).initial _ rfl) booked
  have v := valid_end run ((safe ..).initial _ ⟨rfl,rfl⟩)
  have empty : t.channel.slot = none := by
    cases h : t.channel.slot with
    | none => rfl
    | some pair => exact absurd (v.2.2.2 _ _ h).1 (by simp [stop])
  have mail : t.channel.queue = none := by
    cases h : t.channel.queue with
    | none => rfl
    | some pair => exact absurd (v.2.1.2 _ _ h) (by simp [empty])
  refine ⟨stop,empty,mail,by simpa [empty] using v.2.1.1,?_⟩
  rw [used,← len,eq,List.length_map]
  simpa using (PortHistory.balance PortHistory.empty wireRun).retired

-- Open cut: no result is assumed. Even an arbitrary line cannot be
-- injected while working. The same key with an old ordinal cannot answer.
@[coder_level 3] theorem silence (call key n : Nat) :
    let s := start n key
    let k := next call s
    let t : State := ⟨s.chat,{issued := 1,slot := some (k,.working)}⟩
    Trace call n key s [⟨some (.issue k),none⟩,⟨some (.launch k),none⟩] t ∧
      (∀ u l, ¬ Step call n key t ⟨none,some l⟩ u) ∧
      (∀ u b, ¬ Step call n key t ⟨some (.produce {k with ordinal := 0} b),none⟩ u) ∧
      (∀ u, ¬ Step call n key s ⟨some (.issue {k with key := key+1}),none⟩ u) := by
  intro s k t
  let a : State := ⟨s.chat,{issued := 1,slot := some (k,.issued)}⟩
  have path : Trace call n key s [⟨some (.issue k),none⟩,⟨some (.launch k),none⟩] t :=
    .cons (t := a) ⟨⟨rfl,(ChatAttempts.grant _).mpr (.inl rfl),rfl⟩,rfl,Port.Step.issue rfl⟩
      (.cons (t := t) ⟨trivial,rfl,Port.Step.launch rfl⟩ .nil)
  have ok := safe call n key
  have init : (system call n key).valid s := ok.initial _ ⟨rfl,rfl⟩
  have v := valid_end path init
  refine ⟨path,?_,?_,?_⟩
  · intro u l h; exact absurd (preserve v h).1.1 (by simp [t])
  · intro u b h
    have bad : (0 : Nat) = 1 := congrArg Tag.ordinal (preserve v h).1.1.2.2
    contradiction
  · intro u h; exact Nat.succ_ne_self _ (preserve init h).1.2

end Coder.System.ChatPort
