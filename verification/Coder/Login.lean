import Coder.System.Levels
/- First registration with a remote terminal. The callback listener is
   already bound. A valid grant includes the requested plan scope.
   Treat issuer, audience, expiry and subject checks as successful here. -/
namespace Coder.Login

@[coder_level 0] inductive Callback
  | unrelated
  | wrongState
  | refused
  | missingCode
  | code (issued nonce : Bool)
  deriving DecidableEq

@[coder_level 0] inductive Phase | waiting | failed | exchanging (nonce : Bool)
  deriving DecidableEq

@[coder_level 0] def status : Callback → Nat
  | .unrelated => 404
  | .code .. => 200
  | _ => 400

@[coder_level 1] def handle (p : Phase) (c : Callback) : Phase :=
  if p ≠ .waiting then p else
  match c with
  | .unrelated | .wrongState => .waiting
  | .code true nonce => .exchanging nonce
  | _ => .failed

@[coder_level 0] def exchange : Phase → Bool
  | .exchanging _ => true
  | _ => false

@[coder_level 0] def saved (p : Phase) := p == .exchanging true

@[coder_level 1] theorem ignores_foreign (p : Phase) (events : List Callback)
    (foreign : ∀ e ∈ events, e = .unrelated ∨ e = .wrongState) :
    events.foldl handle p = p := by
  induction events with
  | nil => rfl
  | cons e es ih =>
    have skip : handle p e = p := by
      rcases foreign e (by simp) with h | h <;> subst e <;> cases p <;> rfl
    rw [List.foldl_cons, skip, ih (by intro c hc; exact foreign c (by simp [hc]))]

@[coder_level 1] theorem final (p : Phase) (h : p ≠ .waiting) (more : List Callback) :
    more.foldl handle p = p := by
  induction more with
  | nil => rfl
  | cons e es ih => simp [handle, h, ih]

@[coder_level 1] theorem requires_registration (c : Callback) :
    exchange (handle .waiting c) = true ↔ ∃ n, c = .code true n := by
  cases c with
  | code issued n => cases issued <;> simp [handle, exchange]
  | _ => simp [handle, exchange]

@[coder_level 1] theorem requires_nonce (c : Callback) :
    saved (handle .waiting c) = true ↔ c = .code true true := by
  cases c with
  | code i n => cases i <;> cases n <;> decide
  | _ => decide

-- Fresh registration. No client ID and the dynamic placeholder are both
-- unissued IDs. The forwarding instruction must name the redirect listener
-- in both cases (port zero and a requested port that is already taken).
def runs : List (List Nat) :=
  let cases : List Callback := [.refused, .missingCode, .code false true,
    .code false true, .code true false, .code true true]
  [false,true].flatMap fun busy =>
    cases.zipIdx.map fun (c,i) =>
      let p := [Callback.unrelated, .wrongState, c].foldl handle .waiting
      [busy.toNat, i, 1, status .unrelated, status .wrongState, status c,
        (exchange p).toNat, (saved p).toNat, (saved p).toNat]

-- Codex owns its session. An explicit replacement or missing session
-- starts login. Only successful ChatGPT sign-in can select the new profile.
namespace Codex

@[coder_level 0] inductive Current | chatgpt | missing | apiKey | broken
  deriving DecidableEq

@[coder_level 0] structure Attempt where
  current : Current
  replace : Bool
  device : Bool
  cancel : Bool

@[coder_level 1] def launch (a : Attempt) := a.replace || a.current == .missing

@[coder_level 1] def linked (a : Attempt) :=
  if launch a then !a.cancel else a.current == .chatgpt

@[coder_level 1] theorem reuse (device cancel : Bool) :
    let a : Attempt := ⟨.chatgpt, false, device, cancel⟩
    launch a = false ∧ linked a = true := by
  exact ⟨rfl, rfl⟩

@[coder_level 1] theorem reject_key (device cancel : Bool) :
    linked ⟨.apiKey, false, device, cancel⟩ = false := rfl

@[coder_level 1] theorem cancelled (a : Attempt) (h : launch a = true) (c : a.cancel = true) :
    linked a = false := by simp [linked, h, c]

@[coder_level 0] def cases : List Attempt := [
  ⟨.chatgpt,false,false,false⟩, ⟨.missing,false,false,false⟩,
  ⟨.missing,false,true,false⟩, ⟨.chatgpt,true,false,true⟩,
  ⟨.missing,false,false,true⟩, ⟨.apiKey,false,false,false⟩,
  ⟨.broken,false,false,false⟩, ⟨.apiKey,true,true,false⟩]

@[coder_level 1] def runs := cases.map fun a =>
  let success := (linked a).toNat
  [(launch a).toNat, (launch a && a.device).toNat, success, success, success]

-- Source selection after Coder creates a private sign-in. A matching user
-- AND workspace is required for automatic adoption of a standalone login.
@[coder_level 0] inductive External | absent | same | otherUser | otherWorkspace
  deriving DecidableEq
@[coder_level 0] inductive Source | disconnected | owned | shared
  deriving DecidableEq
@[coder_level 0] inductive Action | keep | disconnect | forget
  deriving DecidableEq

@[coder_level 1] def prefer (s : Source) (e : External) : Source :=
  if s == .owned && e == .same then .shared else s

@[coder_level 1] def finish (s : Source) (a : Action) : Source :=
  if a == .disconnect || (a == .forget && s == .owned) then .disconnected else s

@[coder_level 1] theorem adopt_iff (e : External) : prefer .owned e = .shared ↔ e = .same := by
  cases e <;> decide

@[coder_level 1] theorem no_fallback (e : External) : prefer .shared e = .shared := by
  cases e <;> rfl

@[coder_level 1] theorem stays_disconnected (e : External) :
    prefer .disconnected e = .disconnected := by cases e <;> rfl

@[coder_level 1] theorem unlink_all (s : Source) : finish s .disconnect = .disconnected := by
  cases s <;> rfl

@[coder_level 1] theorem forget_owned_only (s : Source) :
    finish s .forget = if s = .owned then .disconnected else s := by
  cases s <;> decide

@[coder_level 0] def code : Source → Nat
  | .disconnected => 0
  | .owned => 1
  | .shared => 2

-- Last two columns assert preservation of external bytes and native accounts.
def lifecycle : List (List Nat) :=
  [External.absent,.same,.otherUser,.otherWorkspace].zipIdx.flatMap fun (e,i) =>
    [Action.keep,.disconnect,.forget].zipIdx.map fun (a,j) =>
      let s := prefer .owned e
      [i,j,code s,code (finish s a),(a != .forget).toNat,1,1]

end Codex
end Coder.Login
