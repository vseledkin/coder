import Coder.System.Levels
/-! Read-only provenance for one frame. In contrast to the viewer's graph walk,
model the interpreter as replacing the value stored under each site at return.
Only numbered handles appear here, never their contents. -/
namespace Coder.ScopeInspector

@[coder_level 0] inductive Site where
  | context | fit | ask | reason | prior | decode
  deriving DecidableEq

@[coder_level 0] abbrev Env := Site → Option Nat

@[coder_level 0] def fresh : Env := fun _ => none

@[coder_level 0] def publish (env : Env) (s : Site) (id : Nat) : Env :=
  fun key => if key = s then some id else env key

@[coder_level 0] theorem latest (env : Env) (s : Site) (old new : Nat) :
    publish (publish env s old) s new s = some new := by simp [publish]

@[coder_level 0] theorem independent (env : Env) (s key : Site) (id : Nat) (h : key ≠ s) :
    publish env s id key = env key := by simp [publish, h]

-- A new invocation or missing prefix starts without local producers.
@[coder_level 0] theorem boundary (s : Site) : fresh s = none := rfl

-- Project the context and attempt ports of the retry fixture.
@[coder_level 1] def reads : Site → Option Site
  | .ask | .fit => some .context
  | .reason | .prior | .decode => some .ask
  | .context => none

@[coder_level 0] structure Evidence where
  id : Nat
  site : Site
  origin : Option Nat

def run (env : Env) (id : Nat) : List Site → List Evidence
  | [] => []
  | s :: rest => ⟨id, s, (reads s).bind env⟩ :: run (publish env s id) (id + 1) rest

def retry := run fresh 1 [.context, .fit, .ask, .reason, .context, .fit, .ask, .prior, .decode]

@[coder_level 0] def row (trace : List Evidence) (ask : Evidence) : List Nat :=
  ask.id :: ask.origin.getD 0 :: (trace.filter (fun use => use.origin == some ask.id)).map Evidence.id

@[coder_level 0] theorem distinct (trace : List Evidence) (a b : Evidence) (h : a.id ≠ b.id) :
    row trace a ≠ row trace b := by simp [row, h]

end Coder.ScopeInspector

open Coder.ScopeInspector in
def Coder.scopeInspector : List (List Nat) :=
  -- Selecting the definition instead exposes coder.sgl line 22, not a visit.
  (retry.filter (fun v => decide (v.site = .ask))).map (row retry) ++ [[0,22]]
