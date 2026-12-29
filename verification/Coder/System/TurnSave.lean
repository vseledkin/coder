import Coder.System.TurnClose
import Coder.System.ForegroundSave

/-! A legal publication for the same private edge, not a post from a
second independently selected session. Reservation needs a fresh sample;
a stopped session's willingness to pay does not grant that authority. -/
namespace Coder.System.TurnEdge
open ForegroundSpine RouteCursor RouteLive SecondWriter Continuation Session

variable (p : Bridge.Profile) (q : Plan) (a : PairAuthority.Scope) (screen : Bool)
variable {z u : Cursor} {v : Handles.Value} {id : Sigil.Visit}

@[coder_level 4] theorem saved (here : Reachable (RouteCursor.machine p q a screen) z)
    (go : Move p q a screen z (.send v id) u) (done : q.turn.receipt.update = .complete)
    (dst : Fence.Address) :
    let suffix := ForegroundSave.retryWord p q a dst u.writer.live.tickets
    ∃ endState d k, ForegroundSave.Through p q a dst screen z.writer u.writer suffix endState ∧
      endState.io.host = .published d k ∧ PairAuthority.intact a endState.auth.observed = false ∧
      let disk := d.lock.core.disk.state
      step p.cfg u.writer.live (.post id q.turn.receipt) = some disk ∧
      (∀ graph, let replay := play p.cfg graph q.text [q.turn]
        disk = replay.state ∧ replay.journal = [10,20,30,20] ∧ replay.offers = [2,2]) ∧
      disk.tickets.left + 2 = p.cfg.limit ∧
      disk.bill = Accounting.record z.writer.live.bill q.turn.receipt.call ∧
      (∀ key, step p.cfg disk (.send key) = none) ∧
      (∀ key r, step p.cfg disk (.post key r) = none) := by
  intro suffix
  obtain ⟨_,edge,_,_,_,_,key,_⟩ := CursorTrace.origin p q a screen here go
  obtain ⟨endState,run,pub,_,_,_,_,lost⟩ := ForegroundSave.success p q a dst screen
    ((RouteCursor.safe p q a screen).reachable here).1 edge done
  obtain ⟨_,post,_,_,once,_⟩ := ForegroundSave.settlement p q a dst screen run pub
  rw [key]
  refine ⟨endState,_,_,run,pub,lost,post,?_⟩
  have same (s : Session.State) : PendingInputs.latched s [] = s := by simp [PendingInputs.latched]
  have link (graph : Bool) := close p q a screen here go [] [.post id q.turn.receipt] done
    (by simp [TurnFrame.matching]) graph
  have after := (RouteCursor.safe p q a screen).reachable (.next here go)
  have reach := ((ForegroundSpine.safe p q a screen).reachable after.1).2.1
  have eq := (Attempts.agrees p.cfg reach [.post (two p q) q.turn.receipt]).1
  simp only [List.foldl_cons,List.foldl_nil,Progress.attempt,post,Option.getD_some] at eq
  have addr : id = two p q := key
  simp only [addr,List.map_nil,same,eq,List.filterMap_cons,Continuation.input,
    List.filterMap_nil,List.nil_append] at link
  obtain ⟨_,_,_,_,_,_,left,_,_,_,bill,nosend,_⟩ := link true
  exact ⟨fun graph => ⟨(link graph).2.1,(link graph).2.2.1,(link graph).2.2.2.1⟩,
    left,bill,nosend,once⟩

-- Even though the lower session will take the matching receipt, a
-- failed pre-reservation sample forbids publication on this path.
@[coder_level 3] theorem withheld (here : Reachable (RouteCursor.machine p q a screen) z)
    (go : Move p q a screen z (.send v id) u) (dst : Fence.Address) :
    Session.Permit p.cfg u.writer.live (.post id q.turn.receipt) ∧
    ∀ events last, ForegroundSave.Through p q a dst screen z.writer u.writer
      (.sample none :: .sample (some a) :: events) last →
      ∀ d k, last.io.host ≠ .published d k := by
  obtain ⟨_,_,key,_,_,h⟩ := issued p q a screen here go []
  refine ⟨?_,fun _ _ run => ForegroundSave.poisoned p q a dst screen run (by simp)⟩
  have post := h.permitPost
  rw [key]
  simp only [List.map_nil, show ∀ s, PendingInputs.latched s [] = s by intro s; simp [PendingInputs.latched]] at post
  exact post

@[coder_level 4] theorem completed (dst : Fence.Address) :
    let p := PairAuthority.Controls.profile
    let q := PairAuthority.Controls.plan
    let a := PairAuthority.Controls.registered
    ∃ z u v id endState d k, Reachable (RouteCursor.machine p q a true) z ∧
      Move p q a true z (.send v id) u ∧
      ForegroundSave.Through p q a dst true z.writer u.writer
        (ForegroundSave.retryWord p q a dst u.writer.live.tickets) endState ∧
      endState.io.host = .published d k ∧
      (∀ graph, let replay := play p.cfg graph q.text [q.turn]
        d.lock.core.disk.state = replay.state ∧ replay.journal = [10,20,30,20] ∧ replay.offers = [2,2]) ∧
      (∀ key, step p.cfg d.lock.core.disk.state (.send key) = none) := by
  intro p q a
  obtain ⟨desk,start⟩ := SecondWriter.acquire p q rfl rfl
  obtain ⟨s,_,t,pre,_,_,_,_,_,edge,_⟩ := competing p q a
    PairAuthority.Controls.eligible start rfl rfl (by decide) rfl rfl 52
  have paid : s.auth.writer.2 = .paid := stage p q a true edge
  have sent : Sent p q a true (RouteCursor.begin p s) := by
    rcases s with ⟨⟨⟨d,m⟩,obs,b⟩,live,edits⟩
    change m = .paid at paid
    subst m
    exact fromEntry p q a true pre (by rw [edge]; rfl)
  obtain ⟨here,_,_,_,path,one,_⟩ := sent
  obtain ⟨_,z,v,id,_,_,_,reach,_,go⟩ := atSend p q a true here path one
  obtain ⟨_,_,_,run,pub,_,_,both,_,_,stop,_⟩ := saved p q a true reach go rfl dst
  exact ⟨z,_,v,id,_,_,_,reach,go,run,pub,both,stop⟩

end Coder.System.TurnEdge
