import Coder.System.PairJoin

/-! Trace induction, not endpoint matching. Project every synchronized
writer edge, including its callbacks. Remember the samples used at dispatch
and reservation, not the possibly revoked samples at publication. -/
namespace Coder.System.PairAudit
open PairJoin
open SecondWriter (Plan deliver reserve settle)

@[coder_level 1] def entry (e : Event) : Option SecondWriter.Event :=
  match authEvent e with
  | some (.act f) => some f
  | _ => none

variable (p : Bridge.Profile) (q : Plan) (a : PairAuthority.Scope) (dst : Fence.Address)
  (i : WriterGate.Inputs)

@[coder_level 3] def Sent (d : Refresh.State) (l : Sigil.Ledger) :=
  ∃ xs, Reachable (PairAuthority.system p q a) ⟨(d,.paid),xs,true⟩ ∧
    WriterGate.Send p q a d xs true i l

@[coder_level 3] def Reserved (d : Refresh.State) (l : Sigil.Ledger) :=
  ∃ xs, Reachable (PairAuthority.system p q a) ⟨(d,.sent l),xs,true⟩ ∧
    PairAuthority.Access p q a d xs ∧
    PairAuthority.Step p q a ⟨(d,.sent l),xs,true⟩ (.act (reserve p q l)) ⟨(d,.held l),xs,false⟩

@[coder_invariant, coder_level 3] def Record (log : List SecondWriter.Event) (x : SecondWriter.Node) :=
  match x.2 with
  | .first => False
  | .paid => log = []
  | .sent l => log = [deliver p q] ∧ Sent p q a i x.1 l
  | .held l => log = [deliver p q,reserve p q l] ∧ Sent p q a i x.1 l ∧ Reserved p q a x.1 l
  | .done l => log = [deliver p q,reserve p q l,settle p q l] ∧
      Sent p q a i x.1 l ∧ Reserved p q a x.1 l

@[coder_level 3] theorem record {s e t log} (pre : Reachable (PairJoin.system p q a dst i) s)
    (ok : Record p q a i log s.auth.writer) (step : Step p q a dst i s e t) :
    Record p q a i (log ++ (entry e).toList) t.auth.writer := by
  have r := ((safe p q a dst i).reachable pre).1
  have hit := step.2.1
  unfold entry
  cases ev : authEvent e with
  | none =>
    rw [ev] at hit
    change t.auth = s.auth at hit
    simpa [hit] using ok
  | some f =>
    rw [ev] at hit
    change PairAuthority.Step p q a s.auth f t.auth at hit
    obtain ⟨x,c⟩ := s
    obtain ⟨y,g⟩ := t
    change PairAuthority.Step p q a x f y at hit
    cases hit with
    | sample => simpa using ok
    | @act u v w xs b edge clean fresh =>
      cases edge with
      | answer => contradiction
      | @deliver d l gate delivered grant =>
        have sample : b = true := fresh rfl
        subst b
        have yes := step.1 rfl ⟨_,ev⟩
        change log = [] at ok
        exact ⟨by rw [ok]; rfl,xs,r,yes,.act (.deliver gate delivered grant) clean fresh⟩
      | @reserve d l gate tool =>
        have sample : b = true := fresh rfl
        subst b
        have book : PairAuthority.Step p q a ⟨(d,.sent l),xs,true⟩ (.act (reserve p q l))
            ⟨(d,.held l),xs,false⟩ := .act (.reserve gate tool) clean fresh
        have access := ((PairAuthority.safe p q a).dispatch r book).2.1.2.1
        exact ⟨by rw [ok.1]; rfl,ok.2,xs,r,access,book⟩
      | settle => exact ⟨by rw [ok.1]; rfl,ok.2⟩

@[coder_level 3] abbrev Trace := Execution (PairJoin.system p q a dst i) (fun e => [e])

@[coder_level 3] theorem history {s es t} (start : Init p q a s) (path : Trace p q a dst i s es t) :
    Record p q a i (es.filterMap entry) t.auth.writer ∧
    PairAuthority.Trace p q a s.auth (es.filterMap authEvent) t.auth ∧
    PairPort.Trace p q dst s.io (es.filterMap portEvent) t.io := by
  have loop (log) (reach : Reachable (PairJoin.system p q a dst i) s)
      (ok : Record p q a i log s.auth.writer) :
      Record p q a i (log ++ es.filterMap entry) t.auth.writer := by
    clear start
    induction path generalizing log with
    | nil => simpa using ok
    | @cons u e v ys z step _ ih =>
      have h := ih _ (.next reach step) (record p q a dst i reach ok step)
      cases eq : entry e <;> simpa [eq] using h
  have init : Record p q a i [] s.auth.writer := by simp [Record,start.2.1]
  refine ⟨loop [] (.start start) init,?_,Coupled.project (port p q a dst i) path⟩
  have run := Coupled.project (auth p q a dst i) path
  clear path start loop init
  change Execution (segment p q a) (fun e => [e]) s.auth (es.filterMap authEvent) t.auth at run
  suffices ∀ u xs v, Execution (segment p q a) (fun e => [e]) u xs v → PairAuthority.Trace p q a u xs v from
    this _ _ _ run
  intro u xs v h
  induction h with
  | nil => exact .nil
  | cons step _ ih => exact .cons step ih

end Coder.System.PairAudit
