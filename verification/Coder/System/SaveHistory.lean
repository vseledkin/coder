import Coder.System.SaveDelivery
import Coder.System.PortHistory

/-! At each consumption cut in the actual parent history, the held writer
and queued result are simultaneous, and the history of the same channel
identifies the producer occurrence. No independent reachability hypotheses. -/
namespace Coder.System.SavePort
open PortHistory (Balance issuedAt retiredAt outstanding)
variable (p : Bridge.Profile) (dst : Fence.Address)

@[coder_level 0] def operations (xs : List Event) := xs.filterMap Coupled.channelEvent

@[coder_level 2] theorem split {s t : State} {xs ys} (run : Trace p dst s (xs ++ ys) t) :
    ∃ u, Trace p dst s xs u ∧ Trace p dst u ys t := by
  generalize eq : xs ++ ys = log at run
  induction run generalizing xs with
  | nil => simp at eq; obtain ⟨rfl,rfl⟩ := eq; exact ⟨_,.nil,.nil⟩
  | cons hit tail ih =>
    cases xs with
    | nil => rw [List.nil_append] at eq; subst ys; exact ⟨_,.nil,.cons hit tail⟩
    | cons a as =>
      obtain ⟨rfl,more⟩ := List.cons.inj eq
      obtain ⟨_,left,right⟩ := ih more
      exact ⟨_,.cons hit left,right⟩

@[coder_level 3] theorem prefix_balance {s t : State} {xs ys}
    (init : (system p dst).init s) (run : Trace p dst s (xs ++ ys) t) :
    ∃ u, Trace p dst s xs u ∧ Trace p dst u ys t ∧
      Coupled.Valid (profile p dst) u ∧ Balance {} (operations xs) u.channel ∧
      ∀ k, issuedAt k (operations xs) = retiredAt k (operations xs) + outstanding k u.channel := by
  obtain ⟨u,left,right⟩ := split p dst run
  have h : PortHistory.Trace s.channel (operations xs) u.channel :=
    Coupled.project (Coupled.channel (profile p dst)) left
  rw [init.2] at h
  have b := PortHistory.balance PortHistory.empty h
  refine ⟨u,left,right,(safe p dst).reachable (left.reachable (.start init)),b,?_⟩
  intro k
  simpa [show outstanding k ({} : Port.State Key Bridge.Ack) = 0 by simp [outstanding]] using b.per_key k

@[coder_level 3] theorem at_consume {s t : State} {xs ys k r}
    (init : (system p dst).init s)
    (run : Trace p dst s (xs ++ .operation (.consume k r) :: ys) t) :
    ∃ u v, Trace p dst s xs u ∧ (system p dst).step u (.operation (.consume k r)) v ∧
      Trace p dst v ys t ∧ Pending dst u.host k ∧ Bridge.Owns p u.host.desk k.writer ∧
      Fence.Accept dst u.host (packet k r) ∧ u.channel.queue = some (k,r) ∧
      Bridge.Retired k.attempt t.host.window ∧
      ∃ past a b c d, operations xs = past ++ .issue k :: (a ++ .launch k :: (b ++
        .produce k r :: (c ++ .enqueue k r :: d))) ∧
        past.filter PortHistory.effect = ((operations xs).filterMap PortHistory.receipt).flatMap PortHistory.cycle ∧
        a.filter PortHistory.effect = [] ∧ b.filter PortHistory.effect = [] ∧
        c.filter PortHistory.effect = [] ∧ d.filter PortHistory.effect = [] := by
  have h : PortHistory.Trace s.channel
      (operations (xs ++ .operation (.consume k r) :: ys)) t.channel :=
    Coupled.project (Coupled.channel (profile p dst)) run
  rw [init.2] at h
  unfold operations at h
  rw [List.filterMap_append] at h
  have origin := PortHistory.provenance (xs := operations xs) (ys := operations ys) (k := k) (r := r) h
  obtain ⟨u,left,right⟩ := split p dst run
  cases right with
  | cons hit tail =>
    have reach := left.reachable (.start init)
    obtain ⟨pass,q,owns⟩ := ((safe p dst).dispatch reach hit).2.2
    exact ⟨u,_,left,hit,tail,(evidence p dst reach q).2.1,owns,pass,q,(retired p dst hit tail).1,origin⟩
end Coder.System.SavePort
