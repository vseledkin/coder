import Coder.System.PermissionLoop

namespace Coder.System.PermissionLoop

@[coder_level 1] def run (r : Route) : State → List Event → Option State
  | s, [] => some s
  | s, e :: es => (next r s e).bind (fun t => run r t es)

variable {r : Route} {s t : State} {es : List Event}

@[coder_level 2] theorem execution (h : run r s es = some t) :
    Execution (system r) (fun e => [e]) s es t := by
  induction es generalizing s with
  | nil => simp [run] at h; subst t; exact .nil
  | cons e es ih =>
    cases eq : next r s e with
    | none => simp [run,eq] at h
    | some u =>
      have tail : run r u es = some t := by simpa [run,eq] using h
      exact .cons (e := e) (t := u) eq (ih tail)

@[coder_level 2] theorem append (s : State) (xs ys : List Event) (r : Route) :
    run r s (xs ++ ys) = (run r s xs).bind (fun u => run r u ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons e xs ih => cases eq : next r s e <;> simp [run,eq,ih]

-- Offline does not mean the writer is drained. The suffix may deliver old
-- packets but cannot start a new prompt or issue another permission.
@[coder_level 3] theorem detached (v : Valid r s) (off : s.phase = .offline)
    (h : run r s es = some t) : t.phase = .offline ∧ t.picker = s.picker ∧
    accepted t = accepted s ∧ ∀ e ∈ es, e = .receive := by
  induction es generalizing s with
  | nil => simp [run] at h; subst t; simp [off]
  | cons e es ih =>
    have empty := v.2.2.1 off
    cases e <;> simp [run,next,empty,off,processing] at h
    cases eq : s.queued with
    | nil => simp [eq] at h
    | cons p rest =>
      let u := {s with queued := rest,read := s.read ++ [p]}
      have step : next r s .receive = some u := by simp [next,eq,u]
      have hv := ((safe r).transition s .receive u v step).2
      have tail : run r u es = some t := by simpa [eq,u,off,empty] using h
      obtain ⟨done,frame,log,only⟩ := ih hv off tail
      exact ⟨done,frame,log.trans (by simp [accepted,u,eq]),by simpa using only⟩

-- An answer consumed this particular open slot. No test of RPC id freshness
-- or equality of two adjacent normalized callbacks is needed.
@[coder_level 2] theorem pending_source {q : Question} (h : run r s es = some t)
    (now : t.pending = some q) : s.pending = some q ∨
      ∃ xs ys u, es = xs ++ .issue q :: ys ∧ run r s xs = some u ∧ u.pending = none := by
  induction es generalizing s with
  | nil => simp [run] at h; subst t; exact .inl now
  | cons e es ih =>
    cases eq : next r s e with
    | none => simp [run,eq] at h
    | some u =>
      rcases ih (s := u) (by simpa [run,eq] using h) with cur|⟨xs,ys,v,split,pre,free⟩
      · cases e <;> simp [next] at eq
        case issue a =>
          obtain ⟨⟨_,free⟩,rfl⟩ := eq
          have same : a = q := Option.some.inj cur
          subst a; exact .inr ⟨[],_,s,rfl,rfl,free⟩
        all_goals
          left
          repeat' split at eq
          all_goals
            try simp at eq
          all_goals
            first | obtain ⟨_,rfl⟩ := eq | subst u
            first | exact cur | contradiction
      · exact .inr ⟨e :: xs,ys,v,by rw [split]; rfl,by simp [run,eq,pre],free⟩

@[coder_level 2] theorem grows {e p} (step : next r s e = some t) (mem : p ∈ accepted t) :
    p ∈ accepted s ∨ ∃ q yes, e = .answer yes ∧ s.pending = some q ∧ p = make r s q yes := by
  cases e with
  | answer yes =>
    cases h : s.pending with
    | none => simp [next,h] at step
    | some q =>
      simp [next,h] at step; subst t
      change p ∈ s.read ++ (s.queued ++ [make r s q yes]) at mem
      rw [← List.append_assoc] at mem
      rcases List.mem_append.mp mem with old|new
      · exact .inl old
      · exact .inr ⟨q,yes,rfl,rfl,List.mem_singleton.mp new⟩
  | receive =>
    cases h : s.queued <;> simp [next,h] at step
    subst t; left; simpa [accepted,h] using mem
  | _ =>
    left
    simp [next] at step
    repeat' split at step
    all_goals try simp at step
    all_goals obtain ⟨_,rfl⟩ := step; exact mem

@[coder_level 2] theorem emitted {p} (h : run r s es = some t) (mem : p ∈ accepted t) :
    p ∈ accepted s ∨ ∃ xs ys u q yes, es = xs ++ .answer yes :: ys ∧ run r s xs = some u ∧
      u.pending = some q ∧ p = make r u q yes := by
  induction es generalizing s with
  | nil => simp [run] at h; subst t; exact .inl mem
  | cons e es ih =>
    cases eq : next r s e with
    | none => simp [run,eq] at h
    | some u =>
      rcases ih (s := u) (by simpa [run,eq] using h) with prior|⟨xs,ys,v,q,yes,cut,pre,openQ,packet⟩
      · rcases grows eq prior with old|⟨q,yes,rfl,openQ,packet⟩
        · exact .inl old
        · exact .inr ⟨[],es,s,q,yes,rfl,rfl,openQ,packet⟩
      · exact .inr ⟨e :: xs,ys,v,q,yes,by rw [cut]; rfl,by simp [run,eq,pre],openQ,packet⟩

-- A prefix immediately before a peer read determines an actual question and
-- answer cut in this run, not merely a compatible offer in some other run.
@[coder_level 3] theorem at_read {p ps} (h : run r (initial r) es = some t)
    (headQ : t.queued = p :: ps) :
    p.occurrence = t.read.length ∧ p.echo = p.question.id ∧
    ∃ xs mid ys u v, es = xs ++ .issue p.question :: (mid ++ .answer p.yes :: ys) ∧
      run r (initial r) xs = some u ∧ u.pending = none ∧
      run r (initial r) (xs ++ .issue p.question :: mid) = some v ∧
      v.pending = some p.question ∧ p = make r v p.question p.yes ∧
      (∀ i, p.decision = .selected .allow i → processing v.phase = true ∧
        p.question.session = .valid r.session ∧ PermissionChoice.Offered p.question.request .allow i ∧ p.yes = true) := by
  have ok := (safe r).reachable ((execution h).reachable (.start rfl))
  obtain ⟨auth,no⟩ := head ok headQ
  refine ⟨no,(provenance auth 0).1,?_⟩
  rcases emitted (p := p) h (by simp [accepted,headQ]) with old|⟨pre,ys,v,q,yes,rfl,before,ask,rfl⟩
  · simp [accepted,initial] at old
  rcases pending_source before ask with impossible|⟨xs,mid,u,rfl,earlier,free⟩
  · contradiction
  refine ⟨xs,mid,ys,u,v,by simp [make],earlier,free,before,ask,rfl,?_⟩
  intro i good
  obtain ⟨own,turn,offered,positive⟩ := (provenance auth i).2.mp good
  exact ⟨by simpa [make] using turn,own,offered,positive⟩

end Coder.System.PermissionLoop
