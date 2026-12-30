import Coder.System.Levels
import Coder.Sigil.Session
import Coder.Sigil.Hosts
import Coder.Sigil.ToolCut

/-! One reviewed terminal prompt and an editor reload of the same chat.
A blocked menu must not change grants. Admitting the editor must precede
any replay or registration of its server names. -/
namespace Coder.SigilAuthority
open SigilSession SigilHosts BashGrants

-- Even a request to enable Bash cannot unlock a reviewed session.
@[coder_level 3] def tools (c : Chat) (k id : Nat) (pick : Option Bool) :=
  menu c k id true (admit {bash := true}) true pick

@[coder_level 3] theorem locked (c : Chat) (k id : Nat) (pick : Option Bool) :
    tools c k id pick = c :=
  no_consent _ _ _ _ _ _ _ (.inl rfl)

@[coder_level 0] structure Load where
  rejected : Bool
  replay : History
  registered : Bool

@[coder_level 1] def load (history : History) (servers : Bool) : Load :=
  if admit {editorTools := servers} then ⟨false, history, servers⟩ else ⟨true, [], false⟩

@[coder_level 1] theorem no_leak (history : History) :
    load history true = ⟨true, [], false⟩ ∧ load history false = ⟨false, history, false⟩ :=
  ⟨rfl, rfl⟩

@[coder_level 3] def row : List Nat :=
  let c := tools ⟨fun _ => none, false⟩ 1 1 (some true)
  let chat := run .graph 1 [(1, .submit 2), (1, .answer 3)]
  let bad := load chat.common.saved true
  let clean := load chat.common.saved false
  [(!admit {bash := true}).toNat, c.active.toNat, (c.grants 1).isSome.toNat,
   chat.exits.count .success, bad.rejected.toNat, bad.replay.length,
   bad.registered.toNat, clean.replay.length]

-- The pending tail belongs to the *previous* native prompt. The current
-- invocation controls the advertised tool set, even on a stale tail.
@[coder_level 3] def handoff (point : Nat) (grants : Grants) : List Nat :=
  let grant := enabled grants (graphSelection 1 1 false)
  let chat := run .graph 1 [(1, .submit 2), (1, .answer 3)]
  SigilToolCut.observe point grant ++ [grant.toNat, chat.exits.count .success]

@[coder_level 3] theorem no_inheritance (point : Nat) (grants : Grants) :
    handoff point grants = SigilToolCut.row point ++ [0, 1] := by
  dsimp only [handoff]
  rw [(grant_isolation grants 1 1 false).1, SigilToolCut.recovery_independent]
  rfl

end Coder.SigilAuthority

@[coder_level 3] def Coder.sigilAuthority := [SigilAuthority.row]

@[coder_level 3] def Coder.sigilHandoff := (List.range 7).map fun i => SigilAuthority.handoff (i+1) (fun _ => none)
