import Coder.System.RouteClaim

/-! A public callback log erases PrepareView. At the *actual* prepared
node the projection on private bindings suffices even before an ask.
Dropping that last binding preserves public callbacks but loses the claim. -/
namespace Coder.System.RouteReady
open Route RouteClaim Session Handles HandlePath

@[coder_level 3] theorem preclaim {c : Config} {i : Nat} {s p : State} {r : Reply} {f : Frame}
    {ms : List Mark} {h t v} (w : Window c i s p r f)
    (path : Run c (observe c p r) (.final f.host) ms (.prepared h t v)) :
    let u := observe c p r
    let k := readGate c s r (sealed f)
    let a := request c (f.host.turns+1)
    let bad := ms.take 3
    let claim := fun data => SigilGoal.ask u.goal k u.tickets (store c data) a
    Permit c u (.send a.visit) ∧
    (∀ tail, (bad ++ tail).filterMap (emit c i) = (ms ++ tail).filterMap (emit c i)) ∧
    claim bad = none ∧ (∀ node, ¬Run c u (.final f.host) bad (.prepared node t v)) ∧
    ∃ l, claim ms = some l ∧ ticket c u = some l ∧
      Step c u (.prepared h t v) [.ask (expected c.limit (i+1)).ask.value a.visit]
        (.sent (pending c.limit (i+1)) (expected c.limit (i+1)).ask.value (some (dispatched u l))) := by
  intro u k a bad claim
  have al := (align w).2.2.2
  obtain ⟨word,_,_,_,allow,l,grant,go⟩ := preflight al path
  obtain ⟨key,eq,_⟩ := equivalent w l
  change a.visit = fresh c u at key
  have absent : Mark.prepared (.view (f.host.turns+1) (f.host.turns+1)) ∉ bad := by
    unfold bad; rw [word]; simp [script]
  have no : claim bad = none := missing c _ _ _ _ _ (.inr absent)
  have data : store c ms = store c (script c u i) := by
    rw [word]; funext j; rfl
  have enough : claim ms = some l := by unfold claim; rw [data]; exact eq.trans grant
  refine ⟨by rw [key]; exact allow,?_,no,?_,l,enough,grant,by rw [key]; exact go⟩
  · intro tail
    unfold bad; rw [word,List.filterMap_append,List.filterMap_append]; rfl
  · intro node forged
    have wrong : bad = ms := (preflight al forged).1.trans word.symm
    rw [wrong,enough] at no; contradiction

end Coder.System.RouteReady
