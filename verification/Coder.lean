import Coder.Design
import Coder.Effort

/- Each receipt includes the input where it varies. Exact list equality
   checks the case inventory, order, multiplicity and all projected results. -/
namespace Coder

open Agent Reply in
def agentCases : List (Bool × Nat × List Reply) :=
  [(false, 1, [answer]),
   (true, 3, [empty, empty, answer]),
   (false, 4, [empty, empty, empty]),
   (true, 1, [cutoff]),
   (true, 2, [cutoff, answer]),
   (false, 2, [bash, answer]),
   (true, 2, [bash, answer]),
   (true, 2, [incomplete, answer]),
   (true, 3, [bash, incomplete, bash]),
   (true, 6, [empty, empty, bash, empty, empty, answer])]

def agent : List (List Nat) := agentCases.map fun (allow, limit, rs) =>
  let exchanges := rs.map fun r => Design.Exchange.mk false (some r)
  let t := (exchanges.foldl (Design.step limit allow) (Design.start false)).turn
  [allow.toNat, limit] ++ rs.map (·.ctorIdx) ++ [t.status.ctorIdx, t.calls, t.tools, t.runs]

def recovery : List (List Nat) :=
  let events : List Journal.Event := [.reserve, .launch, .resume false]
  let s := events.foldl Journal.step {permission := true}
  [[s.permission.toNat, (s.slot == .interrupted).toNat, s.executions]]

def tls : List (List Nat) :=
  let s := Design.step 1 true (Design.start true) ⟨true, none⟩
  -- TLS record type 22 and handshake type 1, followed by a responsive /status.
  [List.replicate s.connection.attempts [22, 1] |>.flatten,
   [(s.connection.phase == .ready).toNat, s.turn.calls]]

def fallback : List (List Nat) :=
  let first := Transport.step (Transport.start none true) .submit
  let retry := Transport.step first .reject
  let second := Transport.step (Transport.step retry .answer) .submit
  -- GET on upgrade, POST otherwise.
  [[first, retry, second].map fun s => if s.phase == .socket then 0 else 1]

def effort : List (List Nat) := (List.range 64).map Effort.casesFor

end Coder
