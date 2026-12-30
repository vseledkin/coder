import Coder.System.DrawJoin

/-! Concrete two-session desktop. Slots follow first arrival, not alias
value. A replacement for the background lane does not take focus. -/
namespace Coder.System.DrawOrder.Demo
open Selection Selection.Demo Observe.Example

@[coder_level 1] def lane (i : Nat) : List (Action Session.Event) :=
  [.feed i (.viewer (.attach allowed)),.ui (.arrive i),.feed i (.viewer .snapshot)]

@[coder_level 3] def desk := (lane 1 ++ lane 2).foldl advance start

@[coder_level 3] theorem close {s t xs} (path : Trace hostsAt config s xs t)
    (h : Reachable app s) : Reachable app t := by
  induction path with
  | nil => exact h
  | cons hit _ ih => exact ih (.next h hit)

@[coder_level 4] theorem initial :
    Trace hostsAt config start (lane 1 ++ lane 2) desk ∧ Reachable app desk ∧
    Joined hostsAt 1 {} desk ∧ desk.desk.count = 2 ∧ desk.desk.window.graph = 2 ∧
    hosts desk = hosts start := by
  have path : Trace hostsAt config start (lane 1 ++ lane 2) desk :=
    execute (by repeat first | exact True.intro | constructor)
  have reach := close path (.start Selection.Demo.witnesses.1)
  refine ⟨path,reach,⟨by simp [Sound],Selection.Demo.witnesses.2.1.reachable reach,
    ⟨by decide,by change 1 ≤ 2; decide⟩,rfl,rfl⟩,rfl,rfl,?_⟩
  funext i
  by_cases h : i = 1 <;> by_cases k : i = 2 <;>
    simp [desk,lane,advance,put,mutate,hosts,h,k,start]

@[coder_level 1] def script (early : Bool) : List Event :=
  if early then [.poll,.ready,.writeEnd,.take,.receiveEnd,.poll]
  else [.ready,.writeEnd,.take,.poll]

@[coder_level 1] def outcome (early : Bool) : Cut :=
  if early then ⟨.ended,false⟩ else ⟨.refused,true⟩

@[coder_level 4] theorem orders (early : Bool) :
    run 1 2 (script early) = some (outcome early) ∧
    ∃ u xs, Flow 1 allowed 2 {} (script early) (outcome early) xs ∧
      Trace hostsAt config desk xs u ∧ Reachable app u ∧
      Joined hostsAt 1 (outcome early) u ∧ u.desk = desk.desk ∧
      screen u = screen desk ∧ hosts u = hosts start ∧
      (u.lanes 1).2.feed.reader.mode = (if early then .snapshot else .offline) := by
  have path : run 1 2 (script early) = some (outcome early) := by
    cases early
    · exact (race 1 2).1
    · exact (race 1 2).2.2.2
  obtain ⟨_,reach,v,count,selected,unchanged⟩ := initial
  obtain ⟨u,xs,flow,join,tr,eq,h,other⟩ := history hostsAt config 1 allowed
    (fun _ => Session.safe c) rfl v (es := script early) (t := outcome early)
    (by rw [count];exact path)
  rw [count] at flow
  refine ⟨path,u,xs,flow,tr,close tr reach,join,eq,?_,h.trans unchanged,?_⟩
  · simp [screen,eq,selected,other 2 (by decide)]
  · rw [join.aligned]; cases early <;> rfl

end Coder.System.DrawOrder.Demo
