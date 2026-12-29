import Coder.System.ChatPort

namespace Coder.System.ChatPort
open ChatAttempts (Barrier Line Post)

@[coder_level 2] abbrev Trace (call n key : Nat) := Execution (system call n key) (fun e => [e])
@[coder_level 1] def idle (s : ChatAttempts.State) (i : Nat) : State :=
  ⟨s,{issued := i,retired := i}⟩
@[coder_level 1] def start (n key : Nat) := idle (ChatAttempts.start n key) 0
@[coder_level 0] def wire (xs : List Event) := xs.filterMap Event.operation
@[coder_level 0] def lines (xs : List Event) := xs.filterMap Event.line
@[coder_level 0] def decode (p : Tag × Barrier) : Post := ⟨p.1.key,p.2⟩

variable {call n key : Nat} {s t : State} {xs ys : List Event} {k : Tag} {b : Barrier}

@[coder_level 3] theorem project (run : Trace call n key s xs t) :
    ChatAttempts.Trace n key s.chat (lines xs) t.chat ∧ PortHistory.Trace s.channel (wire xs) t.channel ∧
    (lines xs).filterMap Line.peer = ((wire xs).filterMap PortHistory.receipt).map decode := by
  refine ⟨Coupled.project (chat ..) run,Coupled.project (port ..) run,?_⟩
  induction run with
  | nil => rfl
  | @cons s e t xs u hit _ ih =>
    have bind : Bind call s e := hit.1
    obtain ⟨op,l⟩ := e
    unfold lines wire at *
    cases op with
    | none => cases l <;> simp_all [Bind]
    | some op => cases op <;> cases l <;> simp_all [Bind,List.filterMap_cons,PortHistory.receipt,decode]

@[coder_level 3] theorem cut (run : Trace call n key s (xs ++ ys) t) :
    ∃ u, Trace call n key s xs u ∧ Trace call n key u ys t := by
  generalize eq : xs ++ ys = log at run
  induction run generalizing xs with
  | nil => simp at eq; obtain ⟨rfl,rfl⟩ := eq; exact ⟨_,.nil,.nil⟩
  | cons hit tail ih =>
    cases xs with
    | nil => rw [List.nil_append] at eq; subst ys; exact ⟨_,.nil,.cons hit tail⟩
    | cons a as =>
      obtain ⟨rfl,more⟩ := List.cons.inj eq
      obtain ⟨_,left,right⟩ := ih more
      exact ⟨_,.cons hit left,right⟩

@[coder_level 3] theorem valid_end (run : Trace call n key s xs t)
    (v : (system call n key).valid s) : (system call n key).valid t := by
  induction run with
  | nil => exact v
  | cons hit _ ih => exact ih ((safe ..).transition _ _ _ v hit).2

@[coder_level 3] theorem prefix_cut (run : Trace call n key (start n key) (xs ++ ys) t) :
    ∃ u, Trace call n key (start n key) xs u ∧ Trace call n key u ys t ∧
      (system call n key).valid u ∧ PortHistory.Balance {} (wire xs) u.channel ∧
      u.channel.retired = ((lines xs).filterMap Line.peer).length ∧
      u.channel.issued = ((lines xs).filterMap Line.peer).length + u.channel.slot.isSome.toNat := by
  obtain ⟨u,left,right⟩ := cut run
  have v := valid_end left ((safe ..).initial _ ⟨rfl,rfl⟩)
  obtain ⟨_,chan,eq⟩ := project left
  have h := PortHistory.balance PortHistory.empty chan
  have num : u.channel.retired = ((lines xs).filterMap Line.peer).length := by
    rw [eq,List.length_map]; simpa using h.retired
  exact ⟨u,left,right,v,h,num,by rw [v.2.1.1,num]⟩

@[coder_level 3] theorem launch {l : Option Line}
    (run : Trace call n key (start n key) (xs ++ ⟨some (.launch k),l⟩ :: ys) t) :
    l = none ∧ k.call = call ∧ k.key = key ∧
      k.ordinal = ((lines xs).filterMap Line.peer).length + 1 ∧
      ∃ u, Trace call n key (start n key) xs u ∧ u.channel.slot = some (k,.issued) ∧
        k.options = u.chat.options ∧ ChatAttempts.admit u.chat = true := by
  obtain ⟨u,left,right,v,_,num,_⟩ := prefix_cut run
  cases right with
  | cons hit _ =>
    have perm := ((safe ..).transition _ _ _ v hit).1
    obtain ⟨⟨_,ok,eq⟩,owner⟩ := perm.2.2
    have nil : l = none := by cases l <;> first | rfl | exact False.elim hit.1
    exact ⟨nil,by rw [eq]; rfl,owner,by rw [eq]; exact congrArg (·+1) num,
      u,left,perm.2.1.1,by rw [eq]; rfl,ok⟩

@[coder_level 3] theorem source {op : Option (Port.Event Tag Barrier)} {l : Line} {p : Post}
    (run : Trace call n key (start n key) (xs ++ ⟨op,some l⟩ :: ys) t) (seen : l.peer = some p) :
    ∃ tag, op = some (.consume tag p.barrier) ∧ tag.key = p.key ∧ tag.key = key ∧
      tag.call = call ∧ tag.options = l.options ∧ tag.ordinal = ((lines xs).filterMap Line.peer).length + 1 ∧
      ∃ past a b c d, wire xs = past ++ .issue tag :: (a ++ .launch tag :: (b ++
        .produce tag p.barrier :: (c ++ .enqueue tag p.barrier :: d))) ∧
        past.filter PortHistory.effect = ((wire xs).filterMap PortHistory.receipt).flatMap PortHistory.cycle ∧
        a.filter PortHistory.effect = [] ∧ b.filter PortHistory.effect = [] ∧
        c.filter PortHistory.effect = [] ∧ d.filter PortHistory.effect = [] := by
  obtain ⟨u,_,right,v,_,num,_⟩ := prefix_cut run
  cases right with
  | @cons _ _ _ tail _ hit _ =>
    have bind : Bind call u ⟨op,some l⟩ := hit.1
    cases op with
    | none => rw [show l.peer = none from bind] at seen; contradiction
    | some op =>
      cases op <;> try contradiction
      rename_i tag bar
      rw [show l.peer = some ⟨tag.key,bar⟩ from bind] at seen
      cases seen
      have perm := ((safe ..).transition _ _ _ v hit).1
      obtain ⟨⟨_,_,eq⟩,owner⟩ := perm.2.2
      refine ⟨tag,rfl,rfl,owner,by rw [eq]; rfl,?_,by rw [eq]; exact congrArg (·+1) num,?_⟩
      · rw [eq]; exact perm.1.2.1.symm
      · apply PortHistory.provenance (ys := wire tail) (t := t.channel)
        simpa [wire,start,idle] using (project run).2.1

end Coder.System.ChatPort
