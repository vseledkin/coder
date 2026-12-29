import Coder.System.Session
import Coder.Spending

/-! One initialized ACP connection, valid prompts and existing open chats.
The local worker posts at most one paid reply. A posted charge does not
remove the active RPC ID: the server must process Done separately. -/
namespace Coder.System.EditorSlot

@[coder_level 0] structure Request where
  rpc : Nat
  prompt : Nat
  deriving DecidableEq

@[coder_level 1] structure Job where
  request : Request
  serial : Nat
  posted : Bool := false
  deriving DecidableEq

@[coder_level 1] structure Chat where
  job : Option Job := none
  accepted : List Request := []
  completed : List Request := []
  receipts : List Session.Receipt := []
  bill : Accounting.Ledger := {}

@[coder_level 1] def Chat.calls (s : Chat) := s.receipts.map Session.Receipt.call

@[coder_level 1] def spent (s : Chat) :=
  Accounting.publish s.bill.priced (s.bill.cost + s.bill.extra)

@[coder_level 1] def occupied (s : Chat) := s.job.map (·.request.rpc)

@[coder_level 1] def openJobs (s : Chat) := s.job.toList.map Job.request

@[coder_level 1] def held (s : Chat) := match s.job with
  | none => 0
  | some j => if j.posted then 0 else 1

@[coder_invariant, coder_level 2] def ValidFrom (base : Accounting.Ledger) (s : Chat) : Prop :=
  s.accepted = s.completed ++ openJobs s ∧
  s.bill = s.calls.foldl Accounting.record base ∧
  s.accepted.length = s.calls.length + held s ∧
  (∀ j, s.job = some j → j.serial = s.completed.length)

-- The ordinary connection starts from zero. A renewal suffix instead
-- inherits its checked editor prefix, including any missing price.
@[coder_invariant, coder_level 2] abbrev Valid := ValidFrom {}

@[coder_level 2] theorem empty : Valid {} := ⟨rfl,rfl,rfl,by simp⟩

@[coder_level 2] def beginJob (s : Chat) (r : Request) : Chat :=
  {s with accepted := s.accepted ++ [r], job := some ⟨r,s.completed.length,false⟩}

@[coder_level 2] def post (s : Chat) (seq : Nat) (c : Session.Receipt) : Option Chat := do
  let j ← s.job
  if j.serial = seq ∧ j.posted = false then
    some {s with job := some {j with posted := true}, receipts := s.receipts ++ [c], bill := Accounting.record s.bill c.call}
  else none

@[coder_level 2] def done (s : Chat) (seq : Nat) : Option Chat := do
  let j ← s.job
  if j.serial = seq ∧ j.posted = true then
    some {s with job := none, completed := s.completed ++ [j.request]}
  else none

variable {base : Accounting.Ledger} {s t : Chat} {seq : Nat} {c : Session.Receipt}

@[coder_level 2] theorem started (ok : ValidFrom base s) (idle : s.job = none) (r : Request) :
    ValidFrom base (beginJob s r) ∧ occupied (beginJob s r) = some r.rpc ∧
      (beginJob s r).bill = s.bill := by
  obtain ⟨book,bill,num,_⟩ := ok
  simp [openJobs,held,idle] at book num
  exact ⟨⟨by simp [beginJob,openJobs,book],bill,by simp [beginJob,held,num]; rfl,by simp [beginJob]⟩,rfl,rfl⟩

@[coder_level 2] theorem posted (ok : ValidFrom base s) (hit : post s seq c = some t) :
    ValidFrom base t ∧ occupied t = occupied s ∧ t.job.isSome = true ∧
    t.bill = Accounting.record s.bill c.call ∧ t.completed = s.completed ∧
    seq = s.completed.length ∧ (∀ n d, post t n d = none) := by
  obtain ⟨book,bill,num,id⟩ := ok
  cases h : s.job with
  | none => simp [post,h] at hit
  | some j =>
    simp [post,h] at hit
    obtain ⟨⟨rfl,unpaid⟩,rfl⟩ := hit
    simp [openJobs,held,h,unpaid] at book num
    refine ⟨⟨by simp [openJobs,book],by simp [Chat.calls] at bill ⊢; rw [bill],by simp [Chat.calls] at num; simp [held,num,Chat.calls],?_⟩,
      by simp [occupied,h],rfl,rfl,rfl,id _ h,by simp [post]⟩
    simp [id _ h]

@[coder_level 2] theorem finished (ok : ValidFrom base s) (hit : done s seq = some t) :
    ValidFrom base t ∧ t.job = none ∧ t.bill = s.bill ∧ t.completed = s.accepted ∧
      seq = s.completed.length ∧ t.completed.length = seq + 1 := by
  obtain ⟨book,bill,num,id⟩ := ok
  cases h : s.job with
  | none => simp [done,h] at hit
  | some j =>
    simp [done,h] at hit
    obtain ⟨⟨rfl,paid⟩,rfl⟩ := hit
    simp [openJobs,held,h,paid] at book num
    exact ⟨⟨by simp [openJobs,book],bill,by simp [Chat.calls] at num; simp [held,num,Chat.calls],by simp⟩,
      rfl,rfl,book.symm,id _ h,by simp [id _ h]⟩

end Coder.System.EditorSlot
