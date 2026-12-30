import Coder.System.ChatHistory

namespace Coder.System.ChatAttempts

-- Stop on an exhausted script, or before sampling again once closed.
-- The final hypothetical barrier is ignored if the key gate refuses.
@[coder_level 2] def run (n : Nat) : State → List Barrier → List Line × State
  | s, [] => ([],s)
  | s, b :: bs => if s.stopped then ([],s) else
      let (l,t) := attempt n s b
      let (ls,u) := run n t bs
      (l :: ls,u)

@[coder_level 3] theorem path (n k : Nat) (s : State) (bs : List Barrier) :
    Trace n k s (run n s bs).1 (run n s bs).2 := by
  induction bs generalizing s with
  | nil => exact .nil
  | cons b bs ih =>
    cases h : s.stopped with
    | true => simp [run,h]; exact .nil
    | false =>
      cases eq : attempt n s b with
      | mk l t =>
        simp [run,h,eq]
        exact .cons (e := l) (t := t) ⟨h,b,eq⟩ (ih t)

@[coder_level 1] def keys (xs : List Line) := (xs.filterMap Line.peer).map Post.key
@[coder_level 1] def retries (xs : List Line) := (xs.filter Line.retry).length

@[coder_level 1] def accepted (l : Line) : Bool :=
  l.peer.any fun p => decide (p.barrier.reply = .success)

-- A successful reply closes the call. A usage ordinal in the fixture
-- refers to that final request, not the number of retry notices.
@[coder_level 3] theorem final {n k : Nat} {s t : State} {l : Line} {xs : List Line}
    (trace : Trace n k s (l :: xs) t) (ok : accepted l = true) : xs = [] ∧ t.stopped = true := by
  cases trace with
  | cons hit tail =>
    obtain ⟨_,b,h⟩ := hit
    unfold attempt at h
    split at h
    · cases hr : b.reply <;> simp only [send,hr] at h
      all_goals
        repeat' split at h
        all_goals cases h; simp [accepted,hr] at ok
      have empty := closed tail rfl
      cases empty; cases tail; exact ⟨rfl,rfl⟩
    · cases h; contradiction

@[coder_level 3] theorem settled {n k : Nat} {s t : State} {xs : List Line}
    (trace : Trace n k s xs t) :
    ∀ l ∈ xs, accepted l = true → xs.getLast? = some l ∧ t.stopped = true := by
  induction trace with
  | nil => simp
  | @cons s e t xs u hit tail ih =>
    intro l mem ok
    rcases List.mem_cons.mp mem with rfl|later
    · obtain ⟨empty,stop⟩ := final (Execution.cons (e := l) hit tail) ok
      change xs = [] at empty; subst xs; exact ⟨rfl,stop⟩
    · have result := ih l later ok
      cases xs with
      | nil => contradiction
      | cons => exact result

@[coder_level 1] def usage (xs : List Line) : Nat :=
  if xs.getLast?.any accepted then xs.length else 0

@[coder_level 3] theorem denied {n k : Nat} {s t : State} {xs : List Line}
    (trace : Trace n k s xs t) (valid : Valid n s)
    (missing : (xs.filterMap Line.peer).length < xs.length) :
    t.stopped = true ∧ usage xs = 0 ∧ ∀ a ∈ xs, accepted a = false := by
  rcases balance trace valid with all|⟨_,off,last,atEnd,absent,_⟩
  · omega
  have no : accepted last = false := by simp [accepted,absent]
  refine ⟨off,by simp [usage,atEnd,no],?_⟩
  intro a mem
  cases hit : accepted a with
  | false => rfl
  | true =>
    have same : a = last := Option.some.inj ((settled trace a mem hit).1.symm.trans atEnd)
    rw [same,no] at hit; contradiction

@[coder_level 3] theorem posted {n k : Nat} {s t : State} {xs : List Line}
    (trace : Trace n k s xs t) (valid : Valid n s) (someUsage : usage xs ≠ 0) :
    usage xs = xs.length ∧ (xs.filterMap Line.peer).length = xs.length ∧ t.stopped = true := by
  obtain ⟨a,eq,ok⟩ : ∃ a, xs.getLast? = some a ∧ accepted a = true := by
    unfold usage at someUsage
    cases h : xs.getLast? with
    | none => simp [h] at someUsage
    | some a =>
      cases ha : accepted a with
      | false => simp [h,ha] at someUsage
      | true => exact ⟨a,rfl,ha⟩
  have off := (settled trace a (List.mem_of_getLast? eq) ok).2
  refine ⟨by simp [usage,eq,ok],?_,off⟩
  rcases balance trace valid with full|⟨short,_⟩
  · exact full
  · exact False.elim (someUsage (denied trace valid (by omega)).2.1)

end Coder.System.ChatAttempts
