import Coder.System.PeerSource
import Coder.System.PeerDispatch

/-! Use the same indexed lifetime cut for the live grant, loaded history,
lease, offer and synthetic request. This is not execution of a shell tool. -/
namespace Coder.System.Authority.PeerReplay.PeerSource
open PeerReplay.Lifetime PeerReplay.Dispatch

@[coder_level 3] theorem launch {es pre tail : List Input} {e : Input}
    (hit : Lifetime.take start (fun _ => false) es = pre ++ e :: tail)
    (idle : e.request.opening = none)
    (shown : ((rows start ((Lifetime.take start (fun _ => false) es).map Input.request))[pre.length]?.bind
      (fun row => row[3]?)) = some 1) :
    let s := book pre
    let r := e.request
    let c := context s r
    let g := grant s r
    let u := ready s r
    let v := reserved s r
    Latest r.alias pre ∧ g.tools = true ∧ u.writer.selection.checkpoint = pre.length ∧
    g.binding.lease.epoch = pre.length + 1 ∧ Current c u g ∧ Current c v g ∧
    Step c u (.work (.reserve none (question s r)) true) v ∧
    Step c v (.work (.send (request s r)) true) (Cases.act v (.send (request s r))) := by
  intro s r c g u v
  have source := rowSource hit idle shown
  obtain ⟨_,_,_,_,count,reserve,send,first,next,epoch,_⟩ := participant es (pre.map Input.request) r
    (tail.map Input.request) (by rw [hit,List.map_append,List.map_cons])
  rw [List.length_map] at count epoch
  refine ⟨source,?_,count,epoch,first,next,reserve,send⟩
  obtain ⟨before,sel,gap,split,_,_,_,_,_,_,all⟩ := source
  have on : Granted r.alias pre := by rw [split]; exact all gap [] (by simp)
  change (view s r).shell.active = true
  have yes : s.chats.live r.alias = some true := on.2
  have stay : r.opening = none := idle
  simp [view,PeerSessions.update,stay,yes]

end Coder.System.Authority.PeerReplay.PeerSource
