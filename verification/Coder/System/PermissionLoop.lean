import Coder.System.PermissionChoice
import Coder.System.Refinement

/-! Normalized Antigravity callbacks on one selected connection. A peer
can publish its result while the local loop is still inside a dialog. This
is a processing-phase check, not authentication of an origin prompt. The
FIFO here is the accepted-reply projection; client prompts, peer results
and local interruption remain separate events. -/
namespace Coder.System.PermissionLoop
open PermissionChoice

@[coder_level 1] structure Route where
  native : List Nat
  model : Nat
  session : Nat

@[coder_level 0] inductive Phase where
  | ready
  | live
  | reported (cancelled : Bool)
  | offline
  deriving DecidableEq

@[coder_level 0] def processing : Phase → Bool
  | .live | .reported _ => true
  | _ => false

-- RPC id is not the occurrence number. An idle prepare drain has no prompt.
@[coder_level 1] structure Question where
  id : Nat
  session : Field
  request : Request

@[coder_level 0] def callback (q : Question) : Callback :=
  ⟨.requestPermission,some q.id,q.session,q.request⟩

@[coder_level 1] structure Packet where
  occurrence : Nat
  prompt : Option Nat
  question : Question
  yes : Bool
  echo : Nat
  decision : Decision

@[coder_level 1] structure State where
  picker : AgentPicker.State
  phase : Phase := .ready
  pending : Option Question := none
  queued : List Packet := []
  read : List Packet := []

@[coder_level 1] inductive Event where
  | prompt (text : Nat)
  | issue (q : Question)
  | report (cancelled : Bool)
  | answer (yes : Bool)
  | receive
  | finish
  | interrupt
  | fault

@[coder_level 1] def initial (r : Route) : State :=
  { picker := AgentPicker.start {native := r.native} ((0,0),r.model) 0 [r.model] true }

@[coder_level 1] def accepted (s : State) := s.read ++ s.queued

@[coder_level 1] def make (r : Route) (s : State) (q : Question) (yes : Bool) : Packet :=
  let active := processing s.phase
  ⟨(accepted s).length, if active then some s.picker.prompts.length else none, q, yes, q.id,
    permission q.request (owned (some r.session) (callback q) && active) yes⟩

-- Failure to enqueue goes to fault, never to receive. A successful enqueue
-- need not have a matching receive, even after local disconnection.
@[coder_level 2] def next (r : Route) (s : State) : Event → Option State
  | .prompt text => if s.phase = .ready ∧ s.pending.isNone then
      some { s with phase := .live, picker := AgentPicker.send s.picker text } else none
  | .issue q => if (s.phase = .live ∨ s.phase = .ready) ∧ s.pending.isNone then
      some {s with pending := some q} else none
  | .report cancelled => if s.phase = .live then
      some {s with phase := .reported cancelled} else none
  | .answer yes => match s.pending with
    | none => none
    | some q => some {s with pending := none, queued := s.queued ++ [make r s q yes]}
  | .receive => match s.queued with
    | [] => none
    | p :: ps => some {s with queued := ps, read := s.read ++ [p]}
  | .finish => match s.phase with
    | .reported cancelled => if s.pending.isNone then
        some {s with phase := if cancelled then .offline else .ready} else none
    | _ => none
  | .interrupt => if processing s.phase ∧ s.pending.isNone then
      some {s with phase := .offline} else none
  | .fault => if s.phase ≠ .offline then some {s with phase := .offline, pending := none} else none

@[coder_level 2] def Authorized (r : Route) (p : Packet) : Prop :=
  event (some r.session) p.prompt.isSome (callback p.question) p.yes = .reply p.echo p.decision

@[coder_level 2] theorem authentic (r : Route) (s : State) (q : Question) (yes : Bool) :
    Authorized r (make r s q yes) := by
  unfold Authorized make
  cases processing s.phase <;> rfl

-- Pre-state permission is stated on the actual affirmative choice, not
-- on the acceptance of a queued packet or the continued existence of a peer.
@[coder_level 3] def Allowed (r : Route) (s : State) : Event → Prop
  | .prompt _ => s.phase = .ready ∧ s.picker.agent = some r.model
  | .answer yes => ∃ q, s.pending = some q ∧ s.phase ≠ .offline ∧
      ∀ i, (make r s q yes).decision = .selected .allow i →
        q.session = .valid r.session ∧ processing s.phase = true ∧ Offered q.request .allow i ∧ yes = true
  | .receive => ∃ p ps, s.queued = p :: ps ∧ Authorized r p ∧ p.occurrence = s.read.length
  | _ => True

@[coder_level 3, coder_invariant] def Valid (r : Route) (s : State) : Prop :=
  s.picker.native = r.native ∧ s.picker.agent = some r.model ∧
  (s.phase = .offline → s.pending = none) ∧
  (∀ p ∈ accepted s, Authorized r p) ∧
  (accepted s).map Packet.occurrence = List.range (accepted s).length

@[coder_level 3] def system (r : Route) : Machine State Event :=
  ⟨(· = initial r),fun s e t => next r s e = some t,Valid r,Allowed r⟩

@[coder_level 2] theorem provenance {r : Route} {p : Packet} (ok : Authorized r p) (i : Nat) :
    p.echo = p.question.id ∧ (p.decision = .selected .allow i ↔
      p.question.session = .valid r.session ∧ p.prompt.isSome = true ∧
      Offered p.question.request .allow i ∧ p.yes = true) := by
  unfold Authorized at ok
  have eq := (reply_iff ..).mp ok
  refine ⟨(Option.some.inj eq.2.1).symm,?_⟩
  rw [← eq.2.2,approve_iff,Bool.and_eq_true]
  simp [owned_iff,callback,and_assoc]

@[coder_level 2] theorem head {r s p ps} (v : Valid r s) (eq : s.queued = p :: ps) :
    Authorized r p ∧ p.occurrence = s.read.length := by
  refine ⟨v.2.2.2.1 p (by simp [accepted,eq]),?_⟩
  have h := congrArg (fun l : List Nat => l[s.read.length]?) v.2.2.2.2
  simpa [accepted,eq,List.getElem?_append_right,List.getElem?_range] using h

@[coder_level 3] theorem safe (r : Route) : Safe (system r) := by
  constructor
  · rintro s (rfl : s = initial r)
    change Valid r (initial r)
    simp [Valid,initial,AgentPicker.start,accepted]
  intro s e t v hit
  change Valid r s at v
  change next r s e = some t at hit
  change Allowed r s e ∧ Valid r t
  obtain ⟨native,model,closed,auth,order⟩ := v
  cases e with
  | prompt text =>
    simp [next] at hit
    obtain ⟨⟨idle,_⟩,rfl⟩ := hit
    exact ⟨⟨idle,model⟩,by simp [AgentPicker.send,model,native],by simp [AgentPicker.send,model],
      by simp,auth,order⟩
  | issue q =>
    simp [next] at hit
    obtain ⟨⟨live,_⟩,rfl⟩ := hit
    exact ⟨trivial,native,model,by rcases live with h|h <;> simp [h],auth,order⟩
  | report stop =>
    simp [next] at hit
    obtain ⟨_,rfl⟩ := hit
    exact ⟨trivial,native,model,by simp,auth,order⟩
  | answer yes =>
    cases h : s.pending with
    | none => simp [next,h] at hit
    | some q =>
      simp [next,h] at hit; subst t
      have permit := authentic r s q yes
      refine ⟨⟨q,h,fun off => by rw [closed off] at h; contradiction,?_⟩,
        native,model,fun _ => rfl,?_,?_⟩
      · intro i hi
        have good := (provenance permit i).2.mp hi
        simpa [make] using good
      · change ∀ x ∈ s.read ++ (s.queued ++ [make r s q yes]), Authorized r x
        rw [← List.append_assoc]
        intro x mem
        rcases List.mem_append.mp mem with h|h
        · exact auth _ h
        · rw [List.mem_singleton.mp h]; exact permit
      · unfold accepted; dsimp only
        rw [← List.append_assoc,List.map_append,List.length_append,List.length_singleton,Nat.add_one,List.range_succ]
        rw [show List.map Packet.occurrence (s.read ++ s.queued) = _ from order]
        rfl
  | receive =>
    cases h : s.queued with
    | nil => simp [next,h] at hit
    | cons p ps =>
      simp [next,h] at hit; subst t
      have prior : Valid r s := ⟨native,model,closed,auth,order⟩
      refine ⟨⟨p,ps,h,head prior h⟩,native,model,closed,?_,?_⟩
      · simpa [accepted,h] using auth
      · simpa [accepted,h] using order
  | finish =>
    cases h : s.phase <;> simp [next,h] at hit
    obtain ⟨empty,rfl⟩ := hit
    exact ⟨trivial,native,model,fun _ => empty,auth,order⟩
  | interrupt =>
    simp [next] at hit
    obtain ⟨⟨_,empty⟩,rfl⟩ := hit
    exact ⟨trivial,native,model,fun _ => empty,auth,order⟩
  | fault =>
    simp [next] at hit
    obtain ⟨_,rfl⟩ := hit
    exact ⟨trivial,native,model,fun _ => rfl,auth,order⟩

end Coder.System.PermissionLoop
