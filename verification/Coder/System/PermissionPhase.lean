import Coder.System.PermissionPath

/-! Same question twice: first handled by prepare (no prompt yet),
then by call during a live prompt. The peer waits for the first reply. -/
namespace Coder.System.PermissionPhase
open PermissionReplay PermissionLoop

@[coder_level 1] def question := (offer 1 true).question

@[coder_level 4] def events : List Event :=
  [.issue question,.answer false,.receive,.prompt 1,.issue question,.answer true,.receive,
    .report true,.finish]

@[coder_level 4] theorem contrast :
    ∃ t, Execution (PermissionJoin.system route) PermissionJoin.observe ⟨initial route,{}⟩ events t ∧
      t.client.read.map Packet.question = [question,question] ∧
      t.client.read.map Packet.occurrence = [0,1] ∧
      t.client.read.map Packet.prompt = [none,some 1] ∧
      t.client.read.map Packet.decision = [.cancelled,.selected .allow 11] ∧
      t.wire.read.map PermissionWire.Frame.payload = t.client.read ∧
      t.client.picker.prompts = [1] ∧ t.client.phase = .offline := by
  have runs : ∃ t, run route (initial route) events = some t ∧
      t.read.map Packet.question = [question,question] ∧
      t.read.map Packet.occurrence = [0,1] ∧
      t.read.map Packet.prompt = [none,some 1] ∧
      t.read.map Packet.decision = [.cancelled,.selected .allow 11] ∧
      t.picker.prompts = [1] ∧ t.phase = .offline := ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
  obtain ⟨s,h,a,b,c,d,tail⟩ := runs
  obtain ⟨w,path,_⟩ := PermissionJoin.lift rfl h {} ⟨rfl,rfl,rfl,rfl⟩
  have valid := (PermissionJoin.safe route).reachable (path.reachable (.start rfl))
  exact ⟨_,path,a,b,c,d,valid.2.2.2,tail⟩

-- The fixture has no intervening peer updates: handshake, one callback
-- exchange, one prompt frame and the repeated exchange.
@[coder_level 4] def row (p : Packet) : List Nat :=
  let handshake := 6
  let start := handshake+2+1
  let issued := handshake+2*p.occurrence+1+p.prompt.isSome.toNat
  let selection := match p.decision with
    | .cancelled => 0
    | .selected _ i => position (p.question.request.options.getD []) (·.id == PermissionChoice.Field.valid i)
  [issued,issued+1,selection,start]

end Coder.System.PermissionPhase

namespace Coder
open System.PermissionReplay System.PermissionLoop System.PermissionPhase
@[coder_level 4] def permissionPhase : List (List Nat) :=
  match run route (initial route) events with
  | none => []
  | some t => t.read.map System.PermissionPhase.row
end Coder
