import Coder.System.Levels
/-! One push-only Scope channel to a local child viewer, independent of the
v1 reader protocol. Peer and challenge checks are inputs, not claims about
transport authentication. Only the producer supplies stream events. -/
namespace Coder.ScopeAttach

-- This profile filters already validated grants. Only the original bound
-- terminal may observe a workspace grant. Denied also covers /tools off.
@[coder_level 0] inductive Grant where
  | denied | fixture | workspace
  deriving DecidableEq

@[coder_level 1] def allows (launched bound : Bool) (grant : Grant) : Bool :=
  launched == bound && (grant == .denied || (bound && grant == .workspace))

@[coder_level 1] theorem workspace_iff (launch bound : Bool) :
    allows launch bound .workspace = true ↔ launch = true ∧ bound = true := by
  cases launch <;> cases bound <;> decide

@[coder_level 1] theorem fixture_never (launch bound : Bool) : allows launch bound .fixture = false := by
  cases launch <;> cases bound <;> decide

@[coder_level 1] theorem toggle_preserves : allows true true .denied = allows true true .workspace := by decide

@[coder_level 1] structure Guard where
  requested : Bool
  reviewedChat : Bool
  tty : Bool
  grantValid : Bool
  hooksAbsent : Bool
  peerUidOk : Bool
  peerPidOk : Bool
  challengeOk : Bool

@[coder_level 1] def admit (g : Guard) : Bool :=
  g.requested && g.reviewedChat && g.tty && g.grantValid && g.hooksAbsent &&
  g.peerUidOk && g.peerPidOk && g.challengeOk

@[coder_level 1] theorem admit_iff (g : Guard) : admit g = true ↔
    g.requested = true ∧ g.reviewedChat = true ∧ g.tty = true ∧ g.grantValid = true ∧
    g.hooksAbsent = true ∧ g.peerUidOk = true ∧ g.peerPidOk = true ∧ g.challengeOk = true := by
  simp [admit, and_assoc]

-- An ordinary chat opens the same saved-session browser as the shell, but
-- also explains why no execution graph is available. Busy chats use the
-- same local command; neither path submits a model prompt.
@[coder_level 0] inductive OpenFrom | shell | chat (busy : Bool) | live

@[coder_level 1] def guidance : OpenFrom → Bool
  | .chat _ => true
  | _ => false

@[coder_level 1] def openRow (source : OpenFrom) (guard : Guard) : List Nat :=
  let busy := match source with | .chat running => running | _ => false
  let attached := match source with | .live => admit guard | _ => false
  let browse := match source with | .live => false | _ => true
  [busy.toNat, browse.toNat, (guidance source).toNat,
   (browse && guidance source).toNat, attached.toNat, 0]

@[coder_level 1] theorem sessions_only (busy : Bool) (guard : Guard) :
    openRow (.chat busy) guard = [busy.toNat,1,1,1,0,0] := by rfl

@[coder_level 1] theorem guidance_only_in_chat (source : OpenFrom) :
    guidance source = true ↔ ∃ busy, source = .chat busy := by
  cases source <;> simp [guidance]

@[coder_level 0] structure Visit where
  site : Nat
  id : Nat
  frame : Nat
  deriving DecidableEq

@[coder_level 0] structure Event where
  phase : Nat
  visit : Visit

@[coder_level 1] structure State where
  nextId : Nat := 1
  stack : List Visit := []  -- innermost first
  ended : Bool := false

@[coder_level 1] def fits (v : Visit) : List Visit → Bool
  | [] => decide (v.frame = 0 ∧ 1 ≤ v.site ∧ v.site ≤ 31)
  | [root] => decide (v.frame = root.id ∧ 32 ≤ v.site ∧ v.site ≤ 42)
  | _ => false

-- End (0) carries no visit. Running (1) allocates an ID; returned (2) and
-- failed (3) must both name the complete innermost visit.
@[coder_level 1] def step (s : State) (e : Event) : Option State :=
  if s.ended then none else
  match e.phase with
  | 0 => if s.stack = [] then some {s with ended := true} else none
  | 1 => if e.visit.id = s.nextId ∧ fits e.visit s.stack then
           some ⟨s.nextId + 1, e.visit :: s.stack, false⟩ else none
  | phase => if (phase = 2 ∨ phase = 3) ∧ s.stack.head? = some e.visit then
               some {s with stack := s.stack.tail} else none

@[coder_level 1] def advance (s : State) (e : Event) : State := (step s e).getD s

@[coder_level 1] theorem rejected (s : State) (e : Event) (h : step s e = none) : advance s e = s := by
  simp [advance, h]

@[coder_level 1] theorem after_end (s : State) (e : Event) (h : s.ended = true) : step s e = none := by
  simp [step, h]

@[coder_level 1] theorem end_iff (s t : State) (v : Visit) : step s ⟨0, v⟩ = some t ↔
    s.ended = false ∧ s.stack = [] ∧ {s with ended := true} = t := by
  simp [step]

@[coder_level 1] theorem running_iff (s t : State) (v : Visit) : step s ⟨1, v⟩ = some t ↔
    s.ended = false ∧ v.id = s.nextId ∧
    ((s.stack = [] ∧ v.frame = 0 ∧ 1 ≤ v.site ∧ v.site ≤ 31) ∨
      ∃ root, s.stack = [root] ∧ v.frame = root.id ∧ 32 ≤ v.site ∧ v.site ≤ 42) ∧
    (⟨s.nextId + 1, v :: s.stack, false⟩ : State) = t := by
  match h : s.stack with
  | [] | [_] | _ :: _ :: _ => simp [step, h, fits, and_assoc]

@[coder_level 1] theorem terminal_iff (s t : State) (v : Visit) (phase : Nat) (h : phase = 2 ∨ phase = 3) :
    step s ⟨phase, v⟩ = some t ↔
    s.ended = false ∧ ∃ rest, s.stack = v :: rest ∧ {s with stack := rest} = t := by
  rcases h with rfl | rfl <;> cases hs : s.stack <;> simp [step, hs, and_assoc, exists_and_left]

-- Each active visit was allocated after every caller and before the next
-- available ID. Popping a visit never makes its ID available again.
@[coder_invariant, coder_level 1] inductive StackOK : List Visit → Nat → Prop where
  | empty {n} : 0 < n → StackOK [] n
  | push {v : Visit} {rest n} : StackOK rest v.id → fits v rest = true → v.id < n →
      StackOK (v :: rest) n

@[coder_level 1] theorem StackOK.weaken {stack : List Visit} {n m : Nat} (ok : StackOK stack n) (h : n < m) :
    StackOK stack m := by
  cases ok with
  | empty pos => exact .empty (Nat.lt_trans pos h)
  | push prior fit lt => exact .push prior fit (Nat.lt_trans lt h)

@[coder_level 1] theorem StackOK.pop {stack : List Visit} {n : Nat} (ok : StackOK stack n) :
    StackOK stack.tail n := by
  cases ok with
  | empty pos => exact .empty pos
  | push prior _ lt => exact prior.weaken lt

@[coder_level 1] theorem StackOK.depth {stack : List Visit} {n : Nat} (ok : StackOK stack n) :
    stack.length ≤ 2 := by
  cases ok with
  | empty => decide
  | @push v rest _ _ fit _ =>
    match rest with
    | [] | [_] => simp
    | _ :: _ :: _ => simp [fits] at fit

@[coder_invariant, coder_level 2] def Valid (s : State) : Prop := StackOK s.stack s.nextId ∧ (s.ended = true → s.stack = [])

theorem preserves (s : State) (e : Event) (ok : Valid s) : Valid (advance s e) := by
  unfold advance step
  split
  · exact ok
  rename_i live
  split
  · split
    · next empty => exact ⟨ok.1, fun _ => empty⟩
    · exact ok
  · split
    · next h =>
      have prior : StackOK s.stack e.visit.id := h.1.symm ▸ ok.1
      exact ⟨.push prior h.2 (by simp [h.1]), by simp⟩
    · exact ok
  · split
    · exact ⟨ok.1.pop, fun ended => False.elim (live ended)⟩
    · exact ok

theorem stream_invariant (events : List Event) :
    let s := events.foldl advance ({} : State)
    StackOK s.stack s.nextId ∧ s.stack.length ≤ 2 ∧ (s.ended = true → s.stack = []) := by
  have run (s : State) (ok : Valid s) : Valid (events.foldl advance s) := by
    induction events generalizing s with
    | nil => exact ok
    | cons e es ih => exact ih _ (preserves s e ok)
  have valid := run {} ⟨.empty (by decide), by simp⟩
  exact ⟨valid.1, valid.1.depth, valid.2⟩

@[coder_level 1] def guardRow (mask : Nat) : List Nat :=
  let bit := mask.testBit
  let g : Guard := ⟨bit 0, bit 1, bit 2, bit 3, bit 4, bit 5, bit 6, bit 7⟩
  [0, mask, (admit g).toNat]

def streamRows (s : State) (ordinal : Nat) : List Event → List (List Nat)
  | [] => []
  | e :: es =>
    let result := step s e
    [1, ordinal, result.isSome.toNat] :: streamRows (result.getD s) (ordinal + 1) es

@[coder_level 0] def events : List Event :=
  [⟨1,7,1,0⟩, ⟨1,32,2,1⟩, ⟨2,7,1,0⟩, ⟨1,33,3,2⟩, ⟨2,32,2,1⟩,
   ⟨1,33,3,1⟩, ⟨3,33,3,1⟩, ⟨0,0,0,0⟩, ⟨3,7,1,0⟩, ⟨1,8,5,0⟩,
   ⟨1,8,4,0⟩, ⟨2,7,4,0⟩, ⟨2,8,4,0⟩, ⟨0,0,0,0⟩, ⟨1,1,5,0⟩]

end Coder.ScopeAttach

def Coder.scopeAttach : List (List Nat) :=
  [0,255,254,253,251,247,239,223,191,127].map ScopeAttach.guardRow ++
  ScopeAttach.streamRows {} 1 ScopeAttach.events


@[coder_level 1] def Coder.scopeGrant : List (List Nat) :=
  [false,true].flatMap fun launch => [false,true].flatMap fun bound =>
    ([ScopeAttach.Grant.denied, .fixture, .workspace].zipIdx.map fun (grant, i) =>
      [launch.toNat, bound.toNat, i, (ScopeAttach.allows launch bound grant).toNat])


@[coder_level 1] def Coder.scopeGuidance : List (List Nat) :=
  [false,true].map fun busy => ScopeAttach.openRow (.chat busy)
    ⟨true,false,true,true,true,false,false,false⟩
