import Coder.System.EditorBarrier
import Coder.Sigil.EditorRenewal

/-! One registered editor chat. Start from the checked counter/hold prefix,
then observe after each cancellation has been reaped. Each subsequent worker
receives one tool call before cancellation. No retry or provider failure. -/
namespace Coder.System.EditorCycle
open EditorSlot EditorConnection SigilEditorRenewal

@[coder_level 2] structure Cut where
  editor : SigilEditor.Trace
  slot : Chat

-- Keep the history before cancellation as a witness. The suffix cannot
-- supply an unrelated ledger or choose a new marker for this connection.
@[coder_invariant, coder_level 3] def Related (l : Lease) (xs : List Samples) (s : Cut) : Prop :=
  (∃ t, replay l (some l.original) xs = some t ∧ s.editor = tick l t .cancel) ∧
  ValidFrom (SigilWorkspace.ledger 3) s.slot ∧ s.slot.job = none ∧
  s.slot.bill = s.editor.usage ∧ s.slot.completed.length = xs.length

variable {l : Lease} {xs : List Samples} {s : Cut}

@[coder_level 3] theorem cancelled {t : SigilEditor.Trace}
    (h : replay l (some l.original) xs = some t) :
    let d := tick l t .cancel
    dropped l d ∧ broker l d = none ∧ rotations d = xs.length ∧
    d.usage = t.usage ∧ d.usage = SigilWorkspace.ledger (3 + xs.length) ∧ d.wire = t.wire := by
  obtain ⟨_,_,alive,pending,epoch,len,_⟩ := history h
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp pending
  obtain ⟨drop,out,same,_,_,_,wire,bill,_⟩ := cancel l t p 0 alive hp
  exact ⟨drop,out,same.trans epoch,bill,bill.trans ((accounting h).1.1.trans (congrArg _ len)),wire⟩

@[coder_level 3] def initialCut (l : Lease) : Option Cut := do
  let t ← start l (some l.original)
  let d := tick l t .cancel
  return ⟨d,{bill := d.usage}⟩

@[coder_level 3] theorem openedCut (h : initialCut l = some s) : Related l [] s := by
  cases e : start l (some l.original) with
  | none => simp [initialCut,e] at h
  | some t =>
    simp [initialCut,e] at h
    subst s
    have ok : replay l (some l.original) [] = some t := e
    obtain ⟨_,_,_,_,base,_⟩ := cancelled ok
    exact ⟨⟨t,ok,rfl⟩,⟨rfl,base,rfl,by simp⟩,rfl,rfl,rfl⟩

@[coder_level 3] theorem unpriced (h : Related l xs s) :
    spent s.slot = none ∧ s.slot.bill.calls = 3 + xs.length ∧ broker l s.editor = none := by
  obtain ⟨⟨t,h,cut⟩,_,_,eq,_⟩ := h
  obtain ⟨_,out,_,_,bill,_⟩ := cancelled h
  rw [cut] at eq ⊢
  have missing : (SigilWorkspace.ledger (3 + xs.length)).priced = false := by
    rw [show 3 + xs.length = (2 + xs.length) + 1 by omega]
    simp [SigilWorkspace.ledger,List.range_succ,Accounting.record,SigilProvider.usage]
  rw [spent,eq,bill]
  exact ⟨by simp [Accounting.publish,missing],(SigilWorkspace.usage_totals _).1,out⟩

-- Evaluate the old pin before spending and spending before attempting
-- publication. `none` below is no accepted dispatch, not rollback.
@[coder_level 3] def mayRotate (l : Lease) (s : Cut) (cap : Option Nat) (rpc : Nat) (a : Samples) : Prop :=
  check l.request (atGeneration l (rotations s.editor)) a.prior = .workspace ∧
    guard cap (n := 1) (fun _ => s.slot) 0 ⟨rpc,30⟩ = .start

@[coder_level 3] theorem gate (h : Related l xs s) (cap : Option Nat) (rpc : Nat) (a : Samples) :
    mayRotate l s cap rpc a ↔ a.prior = some (atGeneration l xs.length) ∧ cap = none := by
  obtain ⟨missing,_⟩ := unpriced h
  obtain ⟨⟨t,ok,cut⟩,_,idle,_⟩ := h
  obtain ⟨_,consent,_⟩ := history ok
  obtain ⟨_,_,epoch,_⟩ := cancelled ok
  cases cap <;> simp [mayRotate,cut,checked,epoch,consent,start_iff,occupied,idle,missing]

-- One answered request followed by cancellation of the pending tool and
-- server-side Done. Use the same worker serial for both transitions.
@[coder_level 2] def reap (slot : Chat) (rpc : Nat) (c : Session.Receipt) : Option Chat := do
  let serial := slot.completed.length
  let paid ← post (beginJob slot ⟨rpc,30⟩) serial c
  done paid serial

@[coder_level 3] theorem reaped {slot : Chat} {base : Accounting.Ledger}
    (ok : ValidFrom base slot) (idle : slot.job = none) (rpc : Nat) (c : Session.Receipt) :
    ∃ u, reap slot rpc c = some u ∧ ValidFrom base u ∧ u.job = none ∧
      u.bill = Accounting.record slot.bill c.call ∧ u.completed = slot.completed ++ [⟨rpc,30⟩] ∧
      u.receipts = slot.receipts ++ [c] := by
  have active := (started ok idle ⟨rpc,30⟩).1
  let paid : Chat := {slot with
    accepted := slot.accepted ++ [⟨rpc,30⟩],
    job := some ⟨⟨rpc,30⟩,slot.completed.length,true⟩,
    receipts := slot.receipts ++ [c], bill := Accounting.record slot.bill c.call}
  have hit : post (beginJob slot ⟨rpc,30⟩) slot.completed.length c = some paid := by
    simp [post,beginJob,paid]
  let u : Chat := {paid with job := none, completed := slot.completed ++ [⟨rpc,30⟩]}
  have finish : done paid slot.completed.length = some u := by simp [done,paid,u]
  have valid := (finished (posted active hit).1 finish).1
  exact ⟨u,by simp [reap,hit,finish],valid,rfl,rfl,rfl,rfl⟩

@[coder_level 1] def decoded (n : Nat) : Session.Receipt :=
  ⟨some ⟨40,if n = 0 then 8 else 0,0,0⟩,some 2,none,.progress,none,true⟩

@[coder_level 2] theorem decode (n : Nat) : (decoded n).call = SigilProvider.usage n := by
  cases n <;> rfl

@[coder_level 3] def advance (l : Lease) (s : Cut) (cap : Option Nat) (rpc : Nat) (a : Samples) :
    Option Cut := by
  letI : Decidable (mayRotate l s cap rpc a) := by unfold mayRotate; infer_instance
  exact if mayRotate l s cap rpc a then do
    let t ← counter l s.editor a 30
    let slot ← reap s.slot rpc (decoded s.editor.usage.calls)
    return ⟨tick l t .cancel, slot⟩
  else none

@[coder_level 3] theorem cycle (h : Related l xs s) (cap : Option Nat) (rpc : Nat) (a : Samples) :
    (advance l s cap rpc a).isSome ↔ cap = none ∧ a = sampleAt l xs.length := by
  obtain ⟨u,paid,_⟩ := reaped h.2.1 h.2.2.1 rpc (decoded s.editor.usage.calls)
  obtain ⟨t,ok,cut⟩ := h.1
  have auth : authority l s.editor a = .workspace ↔ a = sampleAt l xs.length := by
    rw [cut]; exact (extend ok a).2.2.1
  by_cases ready : mayRotate l s cap rpc a
  · obtain ⟨_,rfl⟩ := (gate h cap rpc a).mp ready
    simp [advance,ready,counter,auth,paid]
    split <;> simp_all only [Option.bind,Option.isSome_some,Option.isSome_none,Bool.false_eq_true,iff_self]
  · have no : ¬(cap = none ∧ a = sampleAt l xs.length) := by
      rintro ⟨rfl,rfl⟩; exact ready ((gate h none rpc _).mpr ⟨rfl,rfl⟩)
    simp [advance,ready,no]

@[coder_level 3] theorem joint (h : Related l xs s) {cap : Option Nat} {rpc : Nat}
    {a : Samples} {u : Cut} (hit : advance l s cap rpc a = some u) :
    Related l (xs ++ [a]) u ∧ u.slot.completed = s.slot.completed ++ [⟨rpc,30⟩] ∧
      u.slot.calls = s.slot.calls ++ [SigilProvider.usage (3 + xs.length)] ∧
      u.editor.wire.length = s.editor.wire.length + 1 := by
  obtain ⟨_,num,_⟩ := unpriced h
  obtain ⟨⟨t,ok,cut⟩,valid,idle,eq,n⟩ := h
  obtain ⟨slot,paid,valid',idle',bill,requests,calls⟩ :=
    reaped valid idle rpc (decoded s.editor.usage.calls)
  cases e : counter l s.editor a 30 with
  | none => simp [advance,e] at hit
  | some t' =>
    have more : replay l (some l.original) (xs ++ [a]) = some t' := by
      simp only [snoc,ok,Option.bind,← cut]; exact e
    obtain ⟨_,_,_,_,_,_,_,_,wire,usage,_⟩ := rotated e
    obtain ⟨_,_,_,same,_,sameWire⟩ := cancelled more
    simp [advance,e,paid] at hit
    obtain ⟨_,rfl⟩ := hit
    rw [eq] at num bill
    rw [decode] at bill
    refine ⟨⟨⟨t',more,rfl⟩,valid',idle',bill.trans (usage.symm.trans same.symm),?_⟩,
      requests,?_,?_⟩
    · simp [requests,n]
    · simp [Chat.calls,calls,num,decode]
    · simp [sameWire,wire]

end Coder.System.EditorCycle
