import Coder.System.PermissionJoin

/-! Retain the full joint event sequence, including wire-only steps. For a
peer read, locate the actual, uninterrupted dialog on this very prefix. -/
namespace Coder.System.PermissionJoin
open PermissionLoop (Route Question Packet)

@[coder_level 2] abbrev Trace (r : Route) := Execution (system r) (fun e => [e])
variable {r : Route} {s t : State} {xs ys : List Event}

@[coder_level 2] theorem cut (path : Trace r s (xs ++ ys) t) :
    ∃ u, Trace r s xs u ∧ Trace r u ys t := by
  generalize eq : xs ++ ys = es at path
  induction path generalizing xs with
  | nil => simp at eq; obtain ⟨rfl,rfl⟩ := eq; exact ⟨_,.nil,.nil⟩
  | cons hit tail ih =>
    cases xs with
    | nil => rw [List.nil_append] at eq; subst ys; exact ⟨_,.nil,.cons hit tail⟩
    | cons e xs =>
      obtain ⟨rfl,rest⟩ := List.cons.inj eq
      obtain ⟨_,left,right⟩ := ih rest
      exact ⟨_,.cons hit left,right⟩

@[coder_level 3] theorem transport (path : Trace r s xs t) :
    PermissionWire.Trace s.wire (xs.filterMap wireEvent) t.wire := by
  induction path with
  | nil => exact .nil
  | @cons s e t es u step _ ih =>
    change Step r s e t at step
    have h := step.2.2
    cases k : wireEvent e <;> simp [k] at h ⊢
    · rwa [← h]
    · exact .cons h ih

-- Neither answering and then reissuing an identical callback, nor
-- disconnecting and starting over, qualifies as keeping a slot open.
@[coder_level 1] def quiet : Event → Prop
  | .report _ | .take _ | .write _ | .read _ | .fail => True
  | _ => False

@[coder_level 2] theorem slot {q : Question} {e} (edge : Step r s e t)
    (pending : t.client.pending = some q) :
    (e = .issue q ∧ s.client.pending = none) ∨ (quiet e ∧ s.client.pending = some q) := by
  have c := edge.2.1
  cases e <;> simp only [clientEvent] at c
  case issue a =>
    simp [PermissionLoop.next] at c
    rw [← c.2] at pending
    exact .inl ⟨congrArg Event.issue (Option.some.inj pending),c.1.2⟩
  case' answer yes p ok => cases ok <;> simp only at c
  all_goals
    try simp [PermissionLoop.next] at c
    repeat' split at c
    all_goals try simp at c
    all_goals
      first | rw [← c.2] at pending | rw [← c] at pending | rw [c] at pending
      first | contradiction | exact .inr ⟨trivial,pending⟩ | simp_all

@[coder_level 3] theorem opened {q : Question} (path : Trace r s xs t)
    (pending : t.client.pending = some q) :
    (s.client.pending = some q ∧ ∀ e ∈ xs, quiet e) ∨
    ∃ pre mid u, xs = pre ++ .issue q :: mid ∧ Trace r s pre u ∧
      u.client.pending = none ∧ ∀ e ∈ mid, quiet e := by
  induction path with
  | nil => exact .inl ⟨pending,by simp⟩
  | @cons s e t es u edge _ ih =>
    rcases ih pending with ⟨held,rest⟩|⟨pre,mid,v,split,earlier,free,only⟩
    · rcases slot edge held with ⟨rfl,free⟩|⟨silent,prev⟩
      · exact .inr ⟨[],es,s,rfl,.nil,free,rest⟩
      · exact .inl ⟨prev,by simpa using And.intro silent rest⟩
    · exact .inr ⟨e::pre,mid,v,by rw [split]; rfl,.cons edge earlier,free,only⟩

@[coder_level 2] theorem enqueue {p : Packet}
    (h : p ∈ (xs.filterMap wireEvent).filterMap PermissionWire.accepted) :
    ∃ yes, .answer yes p true ∈ xs := by
  obtain ⟨a,mem,h⟩ := List.mem_filterMap.mp h
  obtain ⟨e,has,k⟩ := List.mem_filterMap.mp mem
  cases e <;> simp [wireEvent] at k
  case answer yes q ok =>
    cases ok <;> simp at k <;> subst a <;> simp [PermissionWire.accepted] at h
    subst q; exact ⟨yes,has⟩
  all_goals subst a; contradiction

@[coder_level 2] theorem snoc {e u} (path : Trace r s xs t) (edge : Step r t e u) :
    Trace r s (xs ++ [e]) u := by
  induction path with
  | nil => exact .cons (e := e) edge .nil
  | cons step _ ih => exact .cons step (ih edge)

-- All ordinals are in the permission-only stream, not absolute RPC numbers.
@[coder_level 3] theorem origin {f : Frame} {u : State}
    (path : Trace r ⟨PermissionLoop.initial r,{}⟩ xs s) (read : Step r s (.read f) u) :
    let p := f.payload
    let es := xs.filterMap wireEvent
    f.index = p.occurrence ∧ f.index = (es.filterMap PermissionWire.received).length ∧
    (es.filterMap PermissionWire.accepted)[f.index]? = some p ∧
    (es.filterMap PermissionWire.acquired)[f.index]? = some f ∧
    (es.filterMap PermissionWire.emitted)[f.index]? = some f ∧
    ∃ pre mid post a b, xs = pre ++ .issue p.question :: (mid ++ .answer p.yes p true :: post) ∧
      Trace r ⟨PermissionLoop.initial r,{}⟩ pre a ∧ a.client.pending = none ∧
      (∀ e ∈ mid, quiet e) ∧ Trace r ⟨PermissionLoop.initial r,{}⟩ (pre ++ .issue p.question :: mid) b ∧
      b.client.pending = some p.question ∧ p = PermissionLoop.make r b.client p.question p.yes ∧
      (∀ i, p.decision = .selected .allow i → p.question.session = .valid r.session ∧
        PermissionLoop.processing b.client.phase = true ∧ PermissionChoice.Offered p.question.request .allow i ∧ p.yes = true) := by
  intro p es
  have joint : Trace r ⟨PermissionLoop.initial r,{}⟩ (xs ++ [.read f]) u := by
    exact snoc path read
  have stream := transport joint
  rw [List.filterMap_append] at stream
  change PermissionWire.Trace {} (es ++ [.read f]) u.wire at stream
  obtain ⟨idx,accepted,acquired,emitted⟩ := PermissionWire.provenance stream
  have yes := (safe r).dispatch (path.reachable (.start rfl)) read
  refine ⟨yes.1.2.2.2.1,idx,accepted,acquired,emitted,?_⟩
  obtain ⟨bit,mem⟩ := enqueue (xs := xs) (p := p) (List.mem_of_getElem? accepted)
  obtain ⟨front,post,eq⟩ := List.append_of_mem mem
  obtain ⟨b,left,right⟩ := cut (xs := front) (ys := .answer bit p true :: post) (eq ▸ path)
  cases right with
  | @cons _ _ _ post _ hit _ =>
    have perm := (safe r).dispatch (left.reachable (.start rfl)) hit
    obtain ⟨q,held,same⟩ := perm.2
    have question : p.question = q := congrArg Packet.question same
    have answer : p.yes = bit := congrArg Packet.yes same
    rcases opened left held with ⟨bad,_⟩|⟨pre,mid,a,split,earlier,free,only⟩
    · contradiction
    refine ⟨pre,mid,post,a,b,by rw [question,answer,eq,split,List.append_assoc,List.cons_append]; rfl,
      earlier,free,only,by rw [question,← split]; exact left,by rw [question]; exact held,
      by rw [question,answer]; exact same,?_⟩
    obtain ⟨j,h,_,ok⟩ := perm.1.1
    have equal : j = q := Option.some.inj (h.symm.trans held)
    subst j
    intro i good
    rw [same] at good
    rw [question,answer]
    exact ok i good

end Coder.System.PermissionJoin
