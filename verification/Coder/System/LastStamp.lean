import Coder.System.DirtyRefresh
import Coder.System.SummaryAttempts

/-! Manual compaction after an ordinary debit whose usage append failed.
The summary is charged but not installed: it changes the last receipt
without advancing transcript generation. A last-ID guard protects only a
serialized interval. Inputs here are local amounts, not price estimates. -/
namespace Coder.System.DirtyRefresh
open SummaryAttempts (Stamp)
open Recovery
variable (j : Job) (s : Stamp) (o : Billing.Outcome)

-- submit_summary repairs the outstanding usage receipt, not the tool tail.
-- Keep a separate ordered suffix because Billing.Pending.entries is local
-- to the original stamp and cannot count repeated live usage appends.
@[coder_level 2] structure Combined where
  disk : Disk
  ids : List Nat

@[coder_level 3] def summarize (d : Disk) : Combined :=
  let clean := repair d
  let b := clean.billing
  let t := SummaryAttempts.repair (SummaryAttempts.settle (SummaryAttempts.reserve b.meter s) o)
  let posted := t.last.map Stamp.id
  let last := posted.orElse (fun _ => b.last)
  ⟨{clean with billing := {b with meter := t.meter,last}}, b.last.toList ++ posted.toList⟩

-- Whether recovery can *post*, not whether an interrupted append needs
-- repair. A newly committed debit writes a usage row even for a reused ID.
@[coder_level 2] def restore (c : Combined) : Combined :=
  let d := c.disk
  let post := d.pending && d.transcript.generation == j.base.generation && d.billing.last != some j.stamp
  ⟨reopen j d, if post then c.ids ++ [j.stamp] else c.ids⟩

@[coder_level 2] def failed : Disk := interrupt j .debited

@[coder_level 3] theorem duplicate (distinct : s.id ≠ j.stamp) (paid : Billing.mayRetry o = false) :
    let a := summarize s o (failed j)
    let b := restore j a
    a.disk.pending = true ∧ a.disk.billing.receipt = false ∧
    a.disk.transcript.generation = j.base.generation ∧
    a.disk.billing.last = some s.id ∧ a.ids = [j.stamp,s.id] ∧
    b.ids = [j.stamp,s.id,j.stamp] ∧ b.disk.billing.meter.calls = 3 ∧
    b.disk.billing.meter.turns = 2 ∧ b.disk.billing.merged = 1 := by
  cases o <;> simp [Billing.mayRetry] at paid
  all_goals simp [restore,summarize,failed,interrupt,commit,reopen,repair,merge,Billing.clear,
    Billing.append,Billing.debitCall,SummaryAttempts.repair,SummaryAttempts.append,
    SummaryAttempts.settle,SummaryAttempts.reserve,Compaction.account,distinct]

@[coder_level 3] theorem serialized (x : Refresh.Checks) (t : Disk)
    (ok : admit j (failed j) false false x = some t) :
    let a := summarize s o t
    let b := restore j a
    t = settled j .debited ∧ b.ids = a.ids ∧ b.disk.pending = false ∧
    b.disk.billing.meter = a.disk.billing.meter ∧ b.disk.billing.meter.turns = 1 ∧
    b.disk.billing.merged = 1 ∧ b.disk.transcript = t.transcript ∧
    if Billing.mayRetry o then b.ids = [j.stamp] ∧ b.disk.billing.meter.calls = 1
    else b.ids = [j.stamp,s.id] ∧ b.disk.billing.meter.calls = 2 := by
  have eq : t = settled j .debited := (barrier j (by rfl) ok).2.1.trans (normalize j .debited)
  rw [eq]
  cases o <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,by split <;> first | exact ⟨rfl,rfl⟩ | contradiction⟩

end Coder.System.DirtyRefresh
