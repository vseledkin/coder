/- First registration with a remote terminal. The callback listener is
   already bound. A valid grant includes the requested plan scope.
   Treat issuer, audience, expiry and subject checks as successful here. -/
namespace Coder.Login

inductive Callback
  | unrelated
  | wrongState
  | refused
  | missingCode
  | code (issued nonce : Bool)
  deriving DecidableEq

inductive Phase | waiting | failed | exchanging (nonce : Bool)
  deriving DecidableEq

def status : Callback → Nat
  | .unrelated => 404
  | .code .. => 200
  | _ => 400

def handle (p : Phase) (c : Callback) : Phase :=
  if p ≠ .waiting then p else
  match c with
  | .unrelated | .wrongState => .waiting
  | .code true nonce => .exchanging nonce
  | _ => .failed

def exchange : Phase → Bool
  | .exchanging _ => true
  | _ => false

def saved (p : Phase) := p == .exchanging true

theorem ignores_foreign (p : Phase) (events : List Callback)
    (foreign : ∀ e ∈ events, e = .unrelated ∨ e = .wrongState) :
    events.foldl handle p = p := by
  induction events with
  | nil => rfl
  | cons e es ih =>
    have skip : handle p e = p := by
      rcases foreign e (by simp) with h | h <;> subst e <;> cases p <;> rfl
    rw [List.foldl_cons, skip, ih (by intro c hc; exact foreign c (by simp [hc]))]

theorem final (p : Phase) (h : p ≠ .waiting) (more : List Callback) :
    more.foldl handle p = p := by
  induction more with
  | nil => rfl
  | cons e es ih => simp [handle, h, ih]

theorem requires_registration (c : Callback) :
    exchange (handle .waiting c) = true ↔ ∃ n, c = .code true n := by
  cases c with
  | code issued n => cases issued <;> simp [handle, exchange]
  | _ => simp [handle, exchange]

theorem requires_nonce (c : Callback) :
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

end Coder.Login
