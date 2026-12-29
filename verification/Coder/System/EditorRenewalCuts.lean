import Coder.System.EditorPaidReplay
import Coder.System.EditorCorrespondence

namespace Coder.System.EditorPaidReplay
open EditorPayment SigilEditorRenewal EditorConnection

variable {s : State} {cap : Option Nat} {mode : SigilHosts.Mode}

@[coder_level 3] theorem answered {id : Nat} {action : SigilEditor.Action}
    (h : History lease cap s xs) (hit : ask mode s cap id action = some t) :
    ∃ req, History lease cap t (xs ++ [(req,receipt s.log.usage.calls)]) := by
  have r := hit
  unfold ask receive at r
  split at r <;> try contradiction
  cases e : (SigilEditor.route (SigilEditor.engine mode) (key lease) s.log.chat
      ⟨key lease,lease.peer,action⟩).2 with
  | none => simp [e] at r
  | some input => exact ⟨_,.answer h hit e⟩

-- Construct the reference trace from execution, without postulating an
-- initial debt, assuming cardinality or picking a matching history later.
@[coder_level 3] theorem starts (hit : cue mode cap = some s) :
    ∃ xs, History lease cap s xs ∧ xs.length = 1 ∧ s.debt.isSome := by
  cases a : ready opened cap 3 with
  | none => simp [cue,a] at hit
  | some u =>
    have h : History lease cap u [] := .prepareJob .start a
    cases b : ask mode u cap 3 (.launch 3 .counter) with
    | none => simp [cue,a,b] at hit
    | some t =>
      obtain ⟨_,paid⟩ := answered h b
      simp [cue,a,b] at hit
      exact ⟨_,.batch paid hit,rfl,(same_answer (exact_history paid).1 hit).2.2.2.2.2.1⟩

-- The guard cuts off both the missing and the retained broker cases.
@[coder_level 3] theorem refused (mode : SigilHosts.Mode) (id : Nat) (wrong : Bool)
    (stop : admission s cap id = .reached) : prompt mode s cap id wrong = some (1,s) := by
  have no : ready s cap id = none := by
    cases h : ready s cap id with
    | none => rfl
    | some t => have := (authorized h).2.2.1; simp [stop] at this
  simp [prompt,no,stop]

-- Submission fails after publication. Even though this local failure and
-- the spending denial share a numeric error code, their effects disagree.
@[coder_level 3] theorem strict_failure {id : Nat} (mode : SigilHosts.Mode)
    (off : dropped lease s.log) (free : s.debt = none) (allow : admission s cap id = .start) :
    let t := publish lease s
    prompt mode s cap id true = some (2,t) ∧ broker lease s.log = none ∧
    broker lease t.log = some (atGeneration lease (rotations s.log + 1)) ∧
    t.log.wire = s.log.wire ∧ t.log.usage = s.log.usage ∧ t.booked = s.booked ∧
    t.log.chat.saved = s.log.chat.saved ∧ (probe lease t).1 = 1 := by
  obtain ⟨tools,own,idle,_⟩ := (drop_iff ..).mp off
  have grant : SigilEditorGuard.select lease.request = .workspace := rfl
  have yes : ready s cap id = some (publish lease s) := by
    simp [ready,prepare,free,idle,checked,grant,allow,off,permit,exactSamples,sampleAt]
  refine ⟨by simp [prompt,yes],absent off,?_,rfl,rfl,rfl,rfl,?_⟩
  all_goals simp [probe,socket,broker,bound,publish,rotations,ordinal,tools,own]

@[coder_level 4] theorem contrast (g : Bool) :
    row g 15625 false = some [g.toNat,15625,0,1,1,1,0,15625,1,0,0,0,0,0,0,1] ∧
    row g 15625 true = some [g.toNat,15625,1,1,1,1,0,15625,1,0,0,0,0,0,0,1] ∧
    row g 46875 true = some [g.toNat,46875,1,1,1,1,0,15625,2,1,1,0,0,1,2,1] ∧
    row g 46875 false = some [g.toNat,46875,0,1,1,1,0,15625,0,1,1,2,2,2,1,1] := by
  cases g <;> exact ⟨rfl,rfl,rfl,rfl⟩


-- A matched history at both spending cuts, including a denied attempt to
-- prepare another worker while the usage stamp is still outstanding.
@[coder_level 4] theorem paid_cut (mode : SigilHosts.Mode) (small : Bool) :
    let cap := some (if small then 15625000 else 46875000)
    ∃ u s xs, cue mode cap = some u ∧ s = interrupt lease u ∧
      History lease cap s xs ∧ xs.length = 1 ∧ ready u cap 4 = none ∧
      s.log.usage.calls = 1 ∧ s.log.usage.cost = 15625000 ∧ s.log.usage.extra = 0 ∧
      dropped lease s.log ∧ s.debt = none ∧
      admission s cap 4 = (if small then .reached else .start) := by
  intro limit
  let u := (cue mode limit).getD {}
  have ok : cue mode limit = some u := by cases mode <;> cases small <;> rfl
  obtain ⟨xs,h,len,paid⟩ := starts ok
  obtain ⟨r,hr⟩ := Option.isSome_iff_exists.mp paid
  have active : u.log.chat.pending.isSome := by cases mode <;> cases small <;> rfl
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp active
  have live : bound lease u.log false := by cases mode <;> cases small <;> rfl
  have after := History.cancelJob h live hp hr
  refine ⟨u,interrupt lease u,xs,ok,rfl,after,len,by simp [ready,prepare,paid],?_,?_,?_,?_,?_,?_⟩
  all_goals clear after live hp p active hr r paid len h xs ok
  all_goals cases mode <;> cases small <;> decide +kernel
end Coder.System.EditorPaidReplay
