import Coder.System.EditorIsolation
import Coder.System.EditorReplay

/-! Adversarial schedules. Reply barriers do not observe every posting,
and equal accounting calls need not prove the same cache evidence. -/
namespace Coder.System.EditorChallenge
open EditorSlot EditorConnection EditorReplay

@[coder_level 4] theorem retarget :
    let xs := [submit 0 4 2, submit 1 5 4]
    let s := play xs
    let b := {book 0 with target := 1}
    let t := play (xs ++ [book 0,book 1])
    Reachable (machine 2 cap) s ∧ Reachable (machine 2 cap) t ∧
    (process cap s (book 0)).1 = .posted ∧ process cap s b = (.refused,s) ∧
    process cap t {finish 0 with target := 1} = (.refused,t) ∧
    (process cap t (finish 1)).1 = .released ∧
    ¬ permits cap s (submit 0 4 0) .refused ∧ permits cap s (submit 0 4 0) (.prompt .duplicate) := by
  exact ⟨history _ _,history _ _,rfl,rfl,rfl,rfl,id,⟨rfl,rfl⟩⟩

@[coder_level 4] theorem ordering :
    let held := play [submit 0 4 2]
    let paid := next cap held (book 0)
    let idle := next cap paid (finish 0)
    (process cap held (finish 0)).1 = .refused ∧
    (process cap paid (book 0)).1 = .refused ∧
    guard cap paid 1 ⟨4,9⟩ = .duplicate ∧ guard cap paid 0 ⟨5,9⟩ = .busy ∧
    guard cap idle 0 ⟨4,9⟩ = .reached ∧ guard cap idle 1 ⟨4,9⟩ = .start ∧
    next cap idle (submit 0 4 9) = idle ∧ reopened idle (submit 0 4 9) = [0] ∧
    opens cap idle [submit 0 4 9,submit 0 4 9] = [0,0] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- Empty normalized call: unknown cost vs absence of a cap.
@[coder_level 4] theorem unpriced :
    let xs := [submit 0 4 2, (⟨0,.debit 0 0 ⟨none,none,none,.progress,none,false⟩⟩ : Input 2), finish 0]
    let s := play xs
    Reachable (machine 2 cap) s ∧ (s 0).completed = [⟨4,2⟩] ∧
    spent (s 0) = none ∧ guard cap s 0 ⟨4,3⟩ = .unknown ∧ guard none s 0 ⟨4,3⟩ = .start ∧
    opens cap s [submit 0 4 3] = [0] ∧ ∀ suffix : List (Input 2), suffix.foldl (next cap) s 0 = s 0 := by
  dsimp only
  refine ⟨history _ _,rfl,rfl,rfl,rfl,rfl,stopped rfl ?_⟩
  change Spending.Decision.unknown ≠ .allow
  decide

-- Same history with a resubmitted ID. Refusal and a posting differ but are silent.
@[coder_level 2] def second := schedule ++ [submit 1 7 4]
@[coder_level 2] def fresh : Input 2 := ⟨1,.debit 1 1 (receipt 1)⟩

@[coder_level 4] theorem invisible (graph : Bool) :
    let s := play second
    let a := second ++ [book 1]
    let b := second ++ [fresh]
    Reachable (machine 2 cap) (play a) ∧ Reachable (machine 2 cap) (play b) ∧
    (process cap s (book 1)).1 = .refused ∧ (process cap s fresh).1 = .posted ∧
    (play a 1).bill.calls = 1 ∧ (play b 1).bill.calls = 2 ∧
    opens cap (fun _ => {}) a = opens cap (fun _ => {}) b ∧
    observe graph (fun _ => {}) a = observe graph (fun _ => {}) b ∧
    (process cap (play a) ⟨1,.release 1 1⟩).1 = .refused ∧
    (process cap (play b) ⟨1,.release 1 1⟩).1 = .released := by
  dsimp only
  exact ⟨history _ _,history _ _,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- Session.Receipt.call forgets read-measurement evidence and write duration.
@[coder_level 4] theorem erased :
    let a := receipt 1
    let b := {a with readsMeasured := false}
    let c := receipt 0
    let d := {c with counts := some {counts 0 with written := 0, extended := 0}}
    a.cacheMeasured = true ∧ b.cacheMeasured = false ∧ a.call = b.call ∧
    c.call = d.call ∧ (c.sample.map (·.written)) = some 5 ∧ d.sample.map (·.written) = some 0 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

-- Check that the top-level projection contains five replies per renderer.
@[coder_level 4] theorem notEnough :
    let xs := [submit 0 4 2, book 0, finish 0, submit 0 4 2]
    let s := xs.foldl (next none) (fun _ => {})
    Reachable (machine 2 none) s ∧ Joined s ∧ ¬Reachable (machine 2 cap) s := by
  have h := history none [submit 0 4 2,book 0,finish 0,submit 0 4 2]
  refine ⟨h,(safe _ _).reachable h,?_⟩
  intro bad
  have contradiction := below bad 0 (j := ⟨⟨4,2⟩,1,false⟩) rfl rfl
  change Spending.Decision.reached = .allow at contradiction
  cases contradiction
@[coder_level 2] def visible (r : List Nat) := (r.drop 1).take 14 ++ r.drop 16

@[coder_level 4] theorem renderer (s : Pool 2) (xs : List (Input 2)) :
    (observe false s xs).map visible = (observe true s xs).map visible := by
  induction xs generalizing s with
  | nil => rfl
  | cons e es ih =>
    simp only [observe]
    cases h : process cap s e with
    | mk v t =>
      cases h' : response s e v with
      | none => simp [ih]
      | some p => simp [ih]; rfl

-- A complete request may be released without measured usage or price.
@[coder_level 4] theorem cacheFlag :
    let xs := [submit 0 4 2, (⟨0,.debit 0 0 ⟨none,none,none,.progress,none,false⟩⟩ : Input 2), finish 0]
    let s := play xs
    let answer := (observe false (fun _ => {}) xs).headD []
    Reachable (machine 2 cap) s ∧ (s 0).bill.complete = false ∧
    (s 0).bill.priced = false ∧ answer[20]? = some 0 ∧ answer[24]? = some 0 ∧
    response s (submit 0 5 3) (.prompt .unknown) =
      response s (submit 0 5 3) (.prompt .reached) := by
  dsimp only
  exact ⟨history _ _,rfl,rfl,rfl,rfl,rfl⟩
end Coder.System.EditorChallenge
