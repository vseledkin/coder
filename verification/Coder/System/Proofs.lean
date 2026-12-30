import Coder.System.Session

namespace Coder.System.Session
open Sigil

variable (c : Config)

@[coder_level 2] def goalMachine : Machine Goal.State Event where
  init := fun g => g = (initial c).goal ∧ Admissible c
  valid := GoalValid c
  permitted := fun _ _ => True
  step := fun g e next => next = match e with
    | .send _ => {g with turn := g.turn + 1}
    | .post _ r => Goal.settle g r.amount r.update
    | _ => g

@[coder_level 2] theorem goal_safe : Safe (goalMachine c) := by
  constructor
  · rintro _ ⟨rfl,h⟩; exact ⟨rfl,rfl,fun _ => h⟩
  · intro g e next valid h
    refine ⟨trivial, ?_⟩
    change GoalValid c g at valid
    simp only [goalMachine] at h ⊢
    subst next
    cases e with
    | post _ r =>
      obtain ⟨obj,cap,_⟩ := Goal.model_cannot_rewrite g r.amount r.update
      refine ⟨obj.trans valid.1, cap.trans valid.2.1, ?_⟩
      intro active n mem
      rw [cap] at mem
      have bound : g.budget = some n := mem
      by_cases h : g.status = .active
      · simp only [Goal.settle,h,ne_eq,not_true_eq_false,↓reduceIte,bound,Option.any_some] at active ⊢
        split at active
        · contradiction
        · rename_i below; simpa using below
      · simp [Goal.settle,h] at active
    | _ => exact valid

@[coder_level 1] def ticketMachine : Machine Ledger Visit where
  init := fun l => l = ⟨c.limit, []⟩
  valid := Sigil.Valid c.limit
  permitted := fun l v => v ∉ l.used ∧ 0 < l.left
  step := fun l v next => v ∉ l.used ∧ next.left + 1 = l.left ∧ next.used = v :: l.used

@[coder_level 1] theorem ticket_safe : Safe (ticketMachine c) := by
  constructor
  · rintro _ rfl; simp [ticketMachine, Sigil.Valid]
  · rintro l v next ⟨nd,bound⟩ ⟨new, cost, used⟩
    refine ⟨⟨new, by omega⟩, ?_⟩
    change Sigil.Valid c.limit next
    rw [Sigil.Valid,used,List.nodup_cons,List.length_cons]
    exact ⟨⟨new,nd⟩, by omega⟩

theorem ticket_spec (s : State) (l : Ledger) (h : ticket c s = some l) :
    Permit c s (.send (fresh c s)) ∧ (ticketMachine c).step s.tickets (fresh c s) l := by
  unfold ticket at h
  split at h
  · contradiction
  next idle =>
    have idle' : s.pending = false := by simpa using idle
    split at h
    next first =>
      split at h
      next allowed =>
        obtain ⟨_,new,cost,used⟩ := (claim_iff ..).mp h
        simp [SigilGoal.allowed,gate,and_assoc] at allowed
        obtain ⟨active,room,queue,cancel,price⟩ := allowed
        exact ⟨⟨rfl,new,idle',.inl first,active,of_decide_eq_true room,queue,cancel,
          of_decide_eq_true price⟩,new,cost,used⟩
      · contradiction
    next =>
      obtain ⟨route,new,cost,_⟩ := SigilGoal.fresh_visit _ _ _ _ _ _ h
      obtain ⟨owner,allowed⟩ := (SigilGoal.routes ..).mp route
      exact ⟨⟨rfl,new,idle',.inr owner,allowed⟩,new,cost,((claim_iff ..).mp h).2.2.2⟩

@[coder_level 1] theorem sent {s t : State} {id : Visit} (h : step c s (.send id) = some t) :
    id = fresh c s ∧ ∃ l, ticket c s = some l ∧ t = dispatched s l := by
  simp [step,Option.map_eq_some_iff] at h
  exact ⟨h.1, h.2.imp fun _ p => ⟨p.1,p.2.symm⟩⟩

def goals : Projection (machine c) (goalMachine c) where
  state := State.goal
  event := some
  start := by rintro _ ⟨rfl,h⟩; exact ⟨rfl,h⟩
  simulate := by
    intro s e t h
    change step c s e = some t at h
    cases e with
    | send id => obtain ⟨_,_,_,rfl⟩ := sent c h; rfl
    | post id r => simp [step] at h; rw [← h.2]; rfl
    | _ => simp [step] at h; subst t; rfl

def tickets : Projection (machine c) (ticketMachine c) where
  state := State.tickets
  event := fun | .send id => some id | _ => none
  start := by rintro _ ⟨rfl,_⟩; rfl
  simulate := by
    intro s e t h
    change step c s e = some t at h
    cases e with
    | send id =>
      obtain ⟨rfl,l,hit,rfl⟩ := sent c h
      exact (ticket_spec c s l hit).2
    | post id r => simp [step] at h; rw [← h.2]; rfl
    | _ => simp [step] at h; subst t; rfl

theorem bridge (s : State) (e : Event) (t : State) (valid : (machine c).valid s)
    (h : step c s e = some t) : Permit c s e ∧ Joined c t := by
  obtain ⟨turn,count,view,pending⟩ := valid.2.2
  cases e with
  | send id =>
    obtain ⟨rfl,l,hit,rfl⟩ := sent c h
    obtain ⟨permit,_,_,used⟩ := ticket_spec c s l hit
    refine ⟨permit, ?_⟩
    have idle := permit.2.2.1
    simp [Joined,dispatched,used,turn,count,idle,SigilQueue.delivery,fresh]
  | post id r =>
    simp [step] at h
    obtain ⟨⟨waiting,rfl⟩,rfl⟩ := h
    refine ⟨⟨waiting,rfl,pending waiting⟩,?_⟩
    have unchanged : (Goal.settle s.goal r.amount r.update).turn = s.goal.turn := by
      unfold Goal.settle; split <;> rfl
    simp [Joined,posted,unchanged,turn,count,waiting,Accounting.record,SigilQueue.delivery]
  | _ => simp [step] at h; subst t; exact ⟨trivial,turn,count,view,pending⟩

@[coder_level 3] theorem safe : Safe (machine c) := by
  apply combine (goals c) (tickets c) (goal_safe c) (ticket_safe c) (Joined c)
  · intro s; rfl
  · rintro _ ⟨rfl,_⟩; simp [Joined,initial]
  · exact bridge c

end Coder.System.Session
