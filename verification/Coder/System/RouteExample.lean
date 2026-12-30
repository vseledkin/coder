import Coder.System.RouteWriter
import Coder.System.ScreenReplay

namespace Coder.System.RouteWriter
open Handles HandlePath ForegroundSpine ScreenReplay

-- Same enrolled producer and paid receipt; only withdrawal differs.
@[coder_level 4] theorem cases :
    let p := profile true
    let a := PairAuthority.Controls.registered
    let begin := Node.final (frame p).host
    let valid := paid true true
    let waiting := paid true false
    let t := session p plan true valid.edits
    let ms := (script p.cfg t 0).take 2
    let halt := Node.halt (idle 1 p.cfg.limit) .abandon
    Reachable (system p plan a true) valid ∧ Reachable (system p plan a true) waiting ∧
    (∃ fs y, Issue p plan a true valid [] begin fs y) ∧ Run p.cfg t begin ms halt ∧
    (∀ fs y, ¬Issue p plan a true valid ms halt fs y) ∧
    (∀ fs y, ¬Issue p plan a true waiting [] begin fs y) := by
  intro p a begin valid waiting t ms halt
  obtain ⟨ok,on,_⟩ := witness true
  obtain ⟨no,off,_⟩ := witness false
  obtain ⟨go,cut,stop⟩ := abandoned p plan a true ok on
  refine ⟨ok,no,go,cut,stop,?_⟩
  intro fs y hit
  have bad := (entry p plan a true no).mpr ⟨fs,y,hit⟩
  exact Bool.false_ne_true (off.symm.trans bad)

end Coder.System.RouteWriter
