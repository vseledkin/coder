import Coder.System.ChatPosting
import Coder.System.Coupled
import Coder.System.PortHistory

/-! Split a completed Chat attempt at the launch, peer outcome and local
return boundaries. Only local refusal can produce a slot with no channel
traffic. Silence after a launch leaves work outstanding, not a rejection.
The key is sampled at issue; no later store observation is assumed. -/
namespace Coder.System.ChatPort
open ChatAttempts (Line Barrier)

@[coder_level 1] structure Tag where
  call : Nat
  ordinal : Nat
  key : Nat
  options : Bool
  deriving DecidableEq

@[coder_level 1] structure State where
  chat : ChatAttempts.State
  channel : Port.State Tag Barrier := {}

@[coder_level 1] structure Event where
  operation : Option (Port.Event Tag Barrier)
  line : Option Line

@[coder_level 1] def next (call : Nat) (s : State) : Tag :=
  ⟨call,s.channel.retired+1,s.chat.key,s.chat.options⟩

@[coder_level 2] def Ready (call : Nat) (s : State) (k : Tag) :=
  s.chat.stopped = false ∧ ChatAttempts.admit s.chat = true ∧ k = next call s

-- The consumer does not recheck the key against a newly selected source.
-- Its identity is obtained from the actual result in the return queue.
@[coder_level 2] def Bind (call : Nat) (s : State) : Event → Prop
  | ⟨none,some l⟩ => l.peer = none
  | ⟨some (.issue k),none⟩ => Ready call s k
  | ⟨some (.consume k b),some l⟩ => l.peer = some ⟨k.key,b⟩
  | ⟨some (.launch _),none⟩ | ⟨some (.produce ..),none⟩ | ⟨some (.enqueue ..),none⟩
  | ⟨some (.reject ..),none⟩ => True
  | _ => False

@[coder_invariant, coder_level 3] def Joined (call key : Nat) (s : State) :=
  (s.chat.stopped = false → ChatAttempts.owner s.chat = key) ∧
  ∀ k p, s.channel.slot = some (k,p) → Ready call s k

@[coder_level 3] def Authority (call key : Nat) (s : State) : Event → Prop
  | ⟨some (.issue k),_⟩ | ⟨some (.launch k),_⟩ | ⟨some (.produce k _),_⟩
  | ⟨some (.enqueue k _),_⟩ | ⟨some (.consume k _),_⟩ => Ready call s k ∧ k.key = key
  | ⟨none,_⟩ => s.channel.slot = none ∧ ChatAttempts.admit s.chat = false
  | _ => True

variable (call n key : Nat)

@[coder_level 3] def Step (s : State) (e : Event) (t : State) :=
  Bind call s e ∧ Coupled.Move (ChatAttempts.system n key) s.chat e.line t.chat ∧
  Coupled.Move (Port.system Tag Barrier) s.channel e.operation t.channel

@[coder_level 3] def system : Machine State Event where
  init s := s.chat = ChatAttempts.start n key ∧ s.channel = {}
  step := Step call n key
  valid s := ChatAttempts.Valid n s.chat ∧ Port.Valid s.channel ∧ Joined call key s
  permitted s e := Coupled.Granted (ChatAttempts.system n key) s.chat e.line ∧
    Coupled.Granted (Port.system Tag Barrier) s.channel e.operation ∧ Authority call key s e

@[coder_level 3] def chat : Projection (system call n key) (ChatAttempts.system n key) :=
  ⟨State.chat,Event.line,fun _ h => h.1,fun _ _ _ h => h.2.1⟩

@[coder_level 3] def port : Projection (system call n key) (Port.system Tag Barrier) :=
  ⟨State.channel,Event.operation,fun _ h => h.2,fun _ _ _ h => h.2.2⟩

variable {call n key} {s t : State} {e : Event}

@[coder_level 3] theorem identity (j : Joined call key s) {k : Tag} (ready : Ready call s k) :
    k.key = key := by
  obtain ⟨live,ok,rfl⟩ := ready
  change s.chat.key = key
  rw [← j.1 live]
  rcases (ChatAttempts.grant _).mp ok with h|h <;> simp [ChatAttempts.owner,h]

@[coder_level 3] theorem carry (j : Joined call key s) (v : ChatAttempts.Valid n s.chat)
    (h : Coupled.Move (ChatAttempts.system n key) s.chat e.line t.chat) :
    t.chat.stopped = false → ChatAttempts.owner t.chat = key := by
  intro live
  cases he : e.line with
  | none => rw [he] at h; change t.chat = s.chat at h; rw [h] at live ⊢; exact j.1 live
  | some l =>
    rw [he] at h
    change ChatAttempts.Step n s.chat l t.chat at h
    exact (ChatAttempts.carry v h live).1.trans (j.1 h.1)

@[coder_level 3] theorem preserve (v : (system call n key).valid s) (h : Step call n key s e t) :
    Authority call key s e ∧ Joined call key t := by
  obtain ⟨c,a,j⟩ := v
  obtain ⟨bind,host,wire⟩ := h
  have same := carry (e := e) (t := t) j c host
  suffices Authority call key s e ∧ (∀ k p, t.channel.slot = some (k,p) → Ready call t k) from
    ⟨this.1,same,this.2⟩
  obtain ⟨sc,sp⟩ := s
  obtain ⟨tc,tp⟩ := t
  obtain ⟨op,line⟩ := e
  cases op with
  | none =>
    cases line with
    | none => contradiction
    | some l =>
      change ChatAttempts.Step n sc l tc at host
      change l.peer = none at bind
      have perm := (ChatAttempts.preserve c host).1.2.2
      rw [bind] at perm
      obtain ⟨_,old,pin,diff⟩ := perm
      change sc.first = some old at pin
      change old ≠ sc.key at diff
      have no : ChatAttempts.admit sc = false := by simp [ChatAttempts.grant,pin,diff,Bool.eq_false_iff]
      have free : sp.slot = none := by
        cases eq : sp.slot with
        | none => rfl
        | some pair => exact absurd (j.2 _ _ eq).2.1 (by simp [no])
      change tp = sp at wire
      subst tp
      exact ⟨⟨free,no⟩,by simp [free]⟩
  | some op =>
    change Port.Step sp op tp at wire
    cases wire with
    | issue empty =>
      cases line with
      | some => contradiction
      | none =>
        change tc = sc at host
        subst tc
        exact ⟨⟨bind,identity j bind⟩,by intro k p eq; cases eq; exact bind⟩
    | launch eq | produce eq | enqueue eq _ =>
      cases line with
      | some => contradiction
      | none =>
        change tc = sc at host
        subst tc
        have ready := j.2 _ _ eq
        exact ⟨⟨ready,identity j ready⟩,by
          intro k p sameSlot
          first | exact j.2 k p sameSlot | cases sameSlot; exact ready⟩
    | consume eq =>
      have ready := j.2 _ _ (a.2 _ _ eq)
      exact ⟨⟨ready,identity j ready⟩,by simp⟩
    | reject =>
      cases line with
      | some => contradiction
      | none =>
        change tc = sc at host
        subst tc
        exact ⟨trivial,j.2⟩

@[coder_level 3] theorem safe (call n key : Nat) : Safe (system call n key) := by
  apply combine (chat ..) (port ..) (ChatAttempts.safe ..) Port.safe (Joined call key) (fun _ => Iff.rfl)
  · rintro ⟨sc,sp⟩ ⟨rfl,rfl⟩
    exact ⟨fun _ => rfl,by simp⟩
  · intro s e t v hit
    obtain ⟨auth,joined⟩ := preserve v hit
    exact ⟨⟨Coupled.granted (ChatAttempts.safe ..) v.1 hit.2.1,
      Coupled.granted Port.safe v.2.1 hit.2.2,auth⟩,joined⟩

end Coder.System.ChatPort
