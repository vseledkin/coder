import Coder.System.PendingDestination
import Coder.System.SubjectTrail

/-! One fixed explicit-plan destination, no other chat edits. Account
operations in the dialog include outstanding logins begun before it. -/
namespace Coder.System.DialogTrail
open KeyHistory SplitLogin SubjectTrail
open PendingDestination (Dialog Context Pending beginDialog carries finish)

@[coder_level 2] def read (s : Store) (xs : List Action) := (run (init s) xs).store

@[coder_level 3] def screen (s : Store) (p : Pending) (pre label wait : List Action) : Dialog :=
  ⟨if (select (read s (pre ++ label))).isSome then .planMethod else .notSignedIn,
    {p with live := read s (pre ++ label ++ wait)}⟩

-- The credential and chat projections are different. Only the latter
-- stutters while the account lock can be reacquired by other processes.
@[coder_level 3] theorem project (s : Store) (chat : Connection.State) (m : Context)
    (pre label wait : List Action) (p : Pending)
    (started : beginDialog m ⟨read s pre,chat⟩ = some p) (a : PendingDestination.Answer) :
    finish (screen s p pre label wait) a =
      ⟨read s (pre ++ label ++ wait), Connection.step chat
        (PendingDestination.attempt ⟨read s pre,chat⟩ a)⟩ := by
  have old := PendingDestination.frozen started []
  have h := (PendingDestination.projects (d := ⟨.planMethod,PendingDestination.wait p []⟩) old a).1
  exact congrArg (fun c => KeyHistory.State.mk (read s (pre ++ label ++ wait)) c.chat) h

@[coder_level 3] theorem carry (s : Store) (chat : Connection.State) (m : Context)
    (pre label wait : List Action) (p : Pending)
    (started : beginDialog m ⟨read s pre,chat⟩ = some p) (ok : carries chat) :
    (finish (screen s p pre label wait) .switch).chat = converted chat := by
  have eq := (PendingDestination.begin_iff _ _ _).mp started
  simp [finish,screen,PendingDestination.outcome,eq.2.2.2.1,ok]

-- What a first successful mint can rely on after conversion. The two
-- publication witnesses belong to prefixes of ONE account execution.
@[coder_level 4] theorem disclose (s : Store) (chat : Connection.State) (m : Context)
    (pre label wait : List Action) (p : Pending) (a : PendingDestination.Answer)
    (started : beginDialog m ⟨read s pre,chat⟩ = some p) (off : select s = none)
    (d : Demand) (u : RequestPin.State) (c : RequestPin.Source) (t : Option Nat)
    (sent : (request (finish (screen s p pre label wait) a) none [] d).2 = some (u,.dispatch c t)) :
    let z := finish (screen s p pre label wait) a
    a = .switch ∧ carries chat ∧ z.chat = converted chat ∧
    Authorized s pre p.sampled ∧ ∃ id, ∃ pair : Pair, Authorized s (pre ++ label ++ wait) id ∧
      c = .plan id ∧ u = ⟨some (.plan id),false⟩ ∧ t = some pair.access ∧
      (request z none [] d).1.saved id = some (pair,true) := by
  intro z
  have origin (xs : List Action) (id : Nat) (hit : select (read s xs) = some id) : Authorized s xs id := by
    rcases lineage s xs id hit with live | sign
    · have h : select s = some id := first live; rw [off] at h; contradiction
    · exact sign
  obtain ⟨id,pair,route,hit,_,_,rfl,bearer,pin,saved,_⟩ := dispatch _ _ _ _ _ _ _ sent
  obtain ⟨ready,other,_,same,_⟩ := (PendingDestination.begin_iff _ _ _).mp started
  have accepted : a = .switch ∧ carries chat := by
    change z.chat.route.identity = plan.identity at route
    change chat.route.identity ≠ plan.identity at other
    change p.chat = chat at same
    cases a <;> cases valid : carries chat <;>
      simp [z,finish,screen,PendingDestination.outcome,same,valid,other] at route ⊢
  obtain ⟨rfl,ok⟩ := accepted
  exact ⟨rfl,ok,carry s chat m pre label wait p started ok,origin pre p.sampled ready,
    id,pair,origin _ id hit,rfl,pin,bearer,saved⟩

namespace Controls
open SplitLogin.Controls (replacement returning)
open KeyHistory.Controls (start)

@[coder_level 1] def seed : Action :=
  .finish 1 ⟨1,1,[.code true true],KeyHistory.Controls.first.grant,true⟩

-- The original A login remains in flight when B becomes active.
@[coder_level 2] def past : List Action := [.begin 1 false,seed,.begin 7 false] ++ replacement
@[coder_level 2] def pending : Pending := ⟨2,start.chat,read start.auth past⟩
@[coder_level 2] def laterA : Dialog := screen start.auth pending past [] [.finish 7 returning]
@[coder_level 2] def absent : Dialog := screen start.auth pending past [] [.logout]

-- One label and one portable chat; three distinct first-request outcomes.
@[coder_level 4] theorem choices :
    let same := screen start.auth pending past [] []
    let mint := fun d => (request (finish d .switch) none [] ⟨0,none,.transient⟩).2
    PendingDestination.beginDialog {} ⟨read start.auth past,start.chat⟩ = some pending ∧
    same.label = .planMethod ∧ same.label = laterA.label ∧ same.label = absent.label ∧
    (finish same .switch).chat = converted start.chat ∧
    (finish absent .switch).chat = converted start.chat ∧
    (finish laterA .switch).chat = converted start.chat ∧
    mint same = some (⟨some (.plan 2),false⟩,.dispatch (.plan 2) (some 20)) ∧
    mint laterA = some (⟨some (.plan 1),false⟩,.dispatch (.plan 1) (some 30)) ∧
    mint absent = some (⟨none,true⟩,.refuse .missing) ∧
    (finish laterA .keep).chat = start.chat ∧
    select (finish laterA .keep).auth = some 1 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Controls
end Coder.System.DialogTrail
