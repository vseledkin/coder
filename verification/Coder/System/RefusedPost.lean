import Coder.System.DeferredBridge

/-! Drain the original, *unperformed* reservation. No action result or goal
update is available, so preserve the interrupted output and use progress.
These cuts concern the single writer and atomic durable publications. -/
namespace Coder.System.RefusedPost
open Recovery
variable (j : Job)

@[coder_level 0] inductive Cut | reserved | debited | logged | merged | parked

@[coder_level 2] def image (k : Cut) : Disk :=
  let start := interrupt j .reserved
  let paid := commit j start false
  let logged := {paid with billing := Billing.append paid.billing}
  let done := merge j (repair logged)
  match k with
  | .reserved => start
  | .debited => paid
  | .logged => logged
  | .merged => done
  | .parked => {done with pending := false,session := park done.session}

@[coder_level 1] def repairs : Cut → Nat
  | .merged | .parked => 0
  | _ => 1

@[coder_level 3] theorem eq (k : Cut) :
    reopen j (image j k) = {DeferredGoal.correct j with repairs := repairs k} := by
  rw [(DeferredGoal.normal j).1]
  have stop (g : Goal.State) : Goal.reopen (Goal.reopen g) = Goal.reopen g :=
    ite_eq_right (Goal.no_unattended_restart g)
  cases k <;> simp [image,repairs,reopen,interrupt,settled,committed,commit,merge,repair,
    Billing.debitCall,Billing.clear,Billing.append,tail,Journal.recovered_prefix,park,stop] <;> decide

@[coder_level 3] theorem live :
    image j .parked = {DeferredGoal.correct j with repairs := 0} := by
  rw [(DeferredGoal.normal j).1]
  simp [image,interrupt,settled,committed,commit,merge,repair,Billing.debitCall,
    Billing.clear,Billing.append,tail,Journal.recovered_prefix,park]

@[coder_level 3] theorem repeated (n : Nat) :
    (List.replicate n j).foldl (fun d t => reopen t d) (image j .parked) = image j .parked := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.foldl_cons,eq,show repairs .parked = 0 from rfl,← live,ih]

@[coder_level 3] theorem conserve (h : DeferredGoal.Pending j) (k : Cut) :
    let d := reopen j (image j k)
    {d with repairs := 1} = DeferredGoal.correct j ∧
    DeferredGoal.Settled j {d with repairs := 1} ∧
    d.billing.last = some j.stamp ∧ d.billing.entries = 1 ∧ d.billing.merged = 1 ∧
    d.transcript = (DeferredGoal.correct j).transcript ∧ d.saved = false ∧
    d.session.goal.used = j.source.goal.used + j.receipt.amount.getD 0 ∧
    d.session.goal.status ≠ .active ∧ d.session.bill.calls = j.source.bill.calls + 1 := by
  intro d
  have ok := DeferredGoal.once j h
  have same : {d with repairs := 1} = DeferredGoal.correct j := by
    dsimp [d]; rw [eq,← ok.repairs]
  rw [same]
  have no : (DeferredGoal.correct j).saved = false := by rw [(DeferredGoal.normal j).1]; rfl
  dsimp only [d]; rw [eq]
  exact ⟨rfl,ok,ok.last,ok.entries,ok.merged,rfl,no,ok.used,ok.parked,ok.calls⟩

end Coder.System.RefusedPost
