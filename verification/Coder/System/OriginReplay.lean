import Coder.System.CommandText

/-! Paired terminal histories. ID 7 is private command text, appearing as
structured tool output (`wrote`), assistant data, and separately submitted
private input. ID 8 denotes `/tools`. A completed structured command prints
text only; only a successful explicit local submission writes the marker. -/
namespace Coder.System.CommandText.Replay
open SigilTerminalAgent
open SigilHosts (Mode)

@[coder_level 1] def bang : Paste.Draft := ⟨.bang,false,"!printf f >> probe #".length + 1501,0⟩
@[coder_level 1] def slash : Paste.Draft := ⟨.slash,false,"/model decoy-".length + 1501,0⟩
@[coder_level 1] def picker (typed : Bool) : Paste.Draft := ⟨.slash,typed,"/tools".length,0⟩
@[coder_level 1] def command : Paste.Draft := ⟨.privateBang,true,"!!printf x >> probe; printf origin-%s ready".length,0⟩

@[coder_level 2] def choose (m : Mode) (s : State) (on : Bool) : State :=
  let o := if on then Authority.Origin.paste else .terminal
  step m (step m s (.text o (picker (!on)) 8)) (.pick .terminal on)

@[coder_level 2] def localAttempt (m : Mode) (s : State) := step m s (.text .terminal command 7)

@[coder_level 2] structure Cuts where
  launch : State
  before : State
  printed : State
  delivered : State
  disabled : State
  denied : State
  enabled : State
  result : State

@[coder_level 3] def run (m : Mode) : Cuts :=
  let init : State := ⟨fresh m 1 (fun _ => none),{key := 1},false⟩
  let first := step m init (.text .paste bang 1)
  let start := first.t.launch m first.chat.active false 1
  let printed := step m {first with t := start} (.text .tool command 7)
  let answer := printed.t.finish m printed.chat.active 7
  let delivered := step m {printed with t := answer} (.text .model command 7)
  let off := choose m delivered false
  let draft := step m off (.text .paste slash 2)
  let second := draft.t.direct m draft.chat.active 2 8
  let disabled := step m {draft with t := second} (.text .model (picker true) 8)
  let denied := localAttempt m disabled
  let enabled := localAttempt m (choose m denied true)
  let final := enabled.t.direct m enabled.chat.active 3 9
  ⟨init,first,printed,delivered,disabled,denied,enabled,{enabled with t := final}⟩

@[coder_level 1] def marker (s : State) := (s.t.effects.count (.localShell 7)) + (s.t.effects.count (.localShell 1))
@[coder_level 1] def stored (s : State) := (s.chat.grants s.t.key).isSome.toNat

@[coder_level 3] def row (m : Mode) : List Nat :=
  let h := run m
  let t := h.result.t
  let input := fun n => (t.wire[n]?.map Request.input).getD []
  [(match m with | .native => 0 | .graph => 1),
    (decide (route .paste bang = .prompt) && (input 0).contains (.user 1)).toNat,
    (decide (route .paste slash = .prompt) && (input 2).contains (.user 2)).toNat,
    (decide (route .paste slash ≠ .picker)).toNat,(t.wire.all (fun r => r.key == h.launch.t.key)).toNat,
    t.offered 0,t.offered 1,t.offered 2,t.offered 3,(input 1).contains .wrote |>.toNat,
    (h.delivered.t.saved.contains (.answer 7)).toNat,(h.disabled.t.saved.contains (.answer 8)).toNat,
    (Paste.shell command && !h.disabled.chat.active).toNat,
    marker h.before,marker h.printed,marker h.delivered,marker h.denied,marker h.enabled,
    stored h.launch,stored h.disabled,stored h.result,t.wire.length,t.effects.count .start,
    t.effects.count .finish,t.effects.count .write,t.usage.calls,t.stops.length,t.markers m,
    h.enabled.t.saved.length - h.disabled.t.saved.length]

@[coder_level 4] theorem witness (m : Mode) :
    let h := run m
    let t := h.result.t
    h.denied.t = h.disabled.t ∧ h.enabled.t.saved = h.disabled.t.saved ∧
    t.effects = [.start,.write,.finish,.localShell 7] ∧
    t.saved = [.user 1,.call false,.wrote,.answer 7,.user 2,.answer 8,.user 3,.answer 9] ∧
    t.wire.map Request.bash = [true,true,false,true] ∧ Counted t ∧
    t.usage.priced = false ∧ stored h.result = (persistent m).toNat := by
  cases m <;> exact ⟨rfl,rfl,rfl,rfl,rfl,SigilWorkspace.usage_totals 4,rfl,rfl⟩

@[coder_level 4] theorem same : (run .native).result.t = (run .graph).result.t := rfl

end Coder.System.CommandText.Replay
namespace Coder
@[coder_level 3] def ttyOrigin := [SigilHosts.Mode.native,.graph].map System.CommandText.Replay.row
end Coder
