import Coder.System.ViewRecall

/-! Callbacks are not trusted to return the captured view, grant, or
intent. The writer keeps a single private ticket. Interleaved edits and
policy changes can invalidate publication but cannot replace that ticket.
Recovery consumes it as uncertain and drops the grant. -/
namespace Coder.System.ViewRun
open ViewSettlement (Writer Ticket Edit beginPart revise finish)
open SummaryIntent (Intent Input)
open ViewPairs (Catalog)

@[coder_level 1] structure State where
  live : Writer
  saved : Option Ticket := none

@[coder_level 1] inductive Event where
  | buy (p : Intent) (why : SigilCompaction.Trigger) (limit : Nat)
  | reply (id : Nat) (a : SummaryCut.Result) (rows : List Nat) (limit : Nat)
  | edit (e : Edit)
  | rotate (policy : Option (Nat × Bool))
  | recover

@[coder_invariant, coder_level 3] def Valid (c : Catalog) (initial : List Nat) (i : Nat) (s : State) : Prop :=
  ViewSettlement.Valid c initial s.live ∧ s.live.owner.binding.root.record = i ∧
  s.live.book.pending = s.saved.map Ticket.intent

-- The second projection records the actual inputs delivered to the
-- accounting machine, not proposals refused before reservation.
@[coder_level 3] def transition (c : Catalog) (s : State) : Event → State × List Input
  | .buy p why n => match beginPart c s.live p why n with
    | none => (s,[])
    | some w => (⟨w.writer,some w.saved⟩,[.submit p])
  | .reply id a rows n => match s.saved with
    | none => (s,[])
    | some k => if id = k.intent.stamp.id then
        (⟨(finish c s.live k a rows n).1,none⟩,[.callback id a]) else (s,[])
  | .edit e => ({s with live := revise c s.live e},[])
  | .rotate p => ({s with live := {s.live with owner := Ownership.rotate s.live.owner p}},[])
  | .recover =>
    let t := {s.live with owner := Ownership.rotate s.live.owner none, book := SummaryIntent.step s.live.book .recover}
    (⟨t,none⟩,[.recover])

variable {c : Catalog} {initial : List Nat} {i : Nat} {s : State}

@[coder_invariant, coder_level 3] def Sim (c : Catalog) (initial : List Nat) (i : Nat) (s : State)
    (out : State × List Input) : Prop :=
  Valid c initial i out.1 ∧ SummaryIntent.Legal s.live.book out.2 ∧
  out.1.live.book = SummaryIntent.execute s.live.book out.2

@[coder_level 3] theorem one (ok : Valid c initial i s) (e : Event) :
    Sim c initial i s (transition c s e) := by
  have idle : Sim c initial i s (s,[]) := ⟨ok,trivial,rfl⟩
  obtain ⟨v,root,saved⟩ := ok
  cases e with
  | rotate => exact ⟨⟨v,root,saved⟩,trivial,rfl⟩
  | edit e =>
    obtain ⟨valid,book,_⟩ := ViewSettlement.progress v e
    have same : (revise c s.live e).owner.binding = s.live.owner.binding := by
      simp only [revise]; split <;> rfl
    exact ⟨⟨valid,by simp only [transition,same,root],by simp only [transition,book,saved]⟩,trivial,book⟩
  | buy p why n =>
    cases h : beginPart c s.live p why n with
    | none => simpa [transition,h] using idle
    | some w =>
      obtain ⟨valid,held,_,owner,_⟩ := ViewSettlement.reserved v h
      have book : w.writer.book = SummaryIntent.step s.live.book (.submit p) := by
        unfold beginPart at h
        cases grant : Ownership.authority s.live.owner <;>
          cases choose : SummaryIntent.select s.live.book (.submit p) <;> simp [grant,choose,guard] at h
        split at h <;> first | contradiction | cases h; rfl
      simp only [transition,h]
      exact ⟨⟨valid,by rw [owner,root],held⟩,⟨trivial,trivial⟩,book⟩
  | reply id a rows n =>
    cases h : s.saved with
    | none => simpa [transition,h] using idle
    | some k =>
      by_cases equal : id = k.intent.stamp.id
      · subst id
        have slot : s.live.book.pending = some k.intent := by rw [saved,h]; rfl
        obtain ⟨book,owner,_⟩ := ViewSettlement.joined slot c a rows n
        obtain ⟨valid,_,_⟩ := ViewSettlement.payment v slot a rows n
        have next : ViewSettlement.Valid c initial (finish c s.live k a rows n).1 := by
          refine ⟨by rw [owner]; exact valid,?_⟩
          cases res : (finish c s.live k a rows n).2 with
          | none => rw [ViewSettlement.refused slot res]; exact v.2
          | some => exact (ViewSettlement.installed v slot res).1.2
        simp only [transition,h,↓reduceIte]
        exact ⟨⟨next,by rw [owner,root],by rw [book]; rfl⟩,⟨trivial,trivial⟩,
          book.trans (SummaryIntent.matched slot a).symm⟩
      · simpa [transition,h,equal] using idle
  | recover =>
    have next := (SummaryIntent.one v.1 .recover trivial).2.1
    have free : (SummaryIntent.step s.live.book .recover).pending = none := by
      cases h : s.live.book.pending <;> simp [SummaryIntent.step,SummaryIntent.select,h,
        SummaryIntent.applyDecision,SummaryIntent.Decision.slot]
    exact ⟨⟨⟨next,v.2⟩,root,free⟩,⟨trivial,trivial⟩,rfl⟩

@[coder_level 3] def run (c : Catalog) (s : State) : List Event → State × List Input
  | [] => (s,[])
  | e :: es =>
    let (t,xs) := transition c s e
    let (u,ys) := run c t es
    (u,xs ++ ys)

@[coder_level 3] theorem simulation (ok : Valid c initial i s) (es : List Event) :
    Sim c initial i s (run c s es) := by
  induction es generalizing s with
  | nil => exact ⟨ok,trivial,rfl⟩
  | cons e es ih =>
    obtain ⟨v,legal,book⟩ := one ok e
    obtain ⟨last,tail,endBook⟩ := ih v
    simp only [run,Sim]
    refine ⟨last,(SummaryIntent.split ..).mpr ⟨legal,by rw [← book]; exact tail⟩,?_⟩
    rw [endBook,book]; simp only [SummaryIntent.execute,List.foldl_append]

@[coder_level 3] theorem conservation (ok : Valid c initial i s) (es : List Event) :
    let (t,xs) := run c s es
    let ds := SummaryIntent.trace s.live.book xs
    Valid c initial i t ∧ ViewPairs.Preserved c initial (ViewPairs.render c t.live.view) ∧
    SummaryIntent.Audit i s.live.book t.live.book ds ∧
    ((SummaryIntent.charges t.live.book.closed).map Prod.fst).Nodup ∧
    t.live.book.joint.meter.bill.calls = s.live.book.joint.meter.bill.calls +
      ((ds.flatMap SummaryIntent.Decision.blocks).flatMap SummarySequence.Block.billed).length := by
  obtain ⟨v,legal,book⟩ := simulation ok es
  have start : SummaryIntent.Valid i s.live.book := by rw [← ok.2.1]; exact ok.1.1
  refine ⟨v,ViewPairs.preserved c v.1.2,?_⟩
  rw [book]
  exact ⟨SummaryIntent.history start legal,(SummaryIntent.paid_order start legal).2.1,
    (SummaryIntent.accounting start legal).2.2⟩

-- Even a different callback payload cannot install a fresh view under a
-- previously consumed ID. This is a frame on the entire writer, not cost.
@[coder_level 3] theorem stale (ok : Valid c initial i s) {id : Nat}
    (old : id ∈ s.live.book.closed.map SummaryIntent.Closure.id)
    (a : SummaryCut.Result) (rows : List Nat) (n : Nat) :
    transition c s (.reply id a rows n) = (s,[]) := by
  cases h : s.saved with
  | none => simp [transition,h]
  | some k =>
    have held : s.live.book.pending = some k.intent := by rw [ok.2.2,h]; rfl
    have neq : id ≠ k.intent.stamp.id := fun eq => (ok.1.1.2.2 k.intent held).1 (eq ▸ old)
    simp [transition,h,neq]

@[coder_level 3] theorem interrupted (ok : Valid c initial i s) {k : Ticket} (slot : s.saved = some k)
    (es : List Event) :
    let u := (transition c s .recover).1
    let t := (run c u es).1
    u.live.view = s.live.view ∧ Ownership.authority u.live.owner = none ∧ u.saved = none ∧
    u.live.book.joint.meter.bill.calls = s.live.book.joint.meter.bill.calls + 1 ∧
    (transition c u .recover).1.live.book = u.live.book ∧
    (k.intent.stamp.prompt,k.intent.stamp.id) ∈ SummaryIntent.unresolved t.live.book.closed ∧
    (∀ limit, AccountedGoal.allowed t.live.book.joint.meter (some limit) = false) ∧
    ∀ a rows n, transition c t (.reply k.intent.stamp.id a rows n) = (t,[]) := by
  intro u t
  have held : s.live.book.pending = some k.intent := by rw [ok.2.2,slot]; rfl
  obtain ⟨_,_,_,inc,_,_,_,again⟩ := SummaryIntent.recovery_cut ok.1.1 held (ViewSettlement.meter s.live)
  have valid : Valid c initial i u := (one ok .recover).1
  obtain ⟨last,legal,book⟩ := simulation valid es
  obtain ⟨paid,uncertain,_,_,blocked⟩ := SummaryIntent.crash_sticky ok.1.1 held legal
  have mem : k.intent.stamp.id ∈ t.live.book.closed.map SummaryIntent.Closure.id := by
    unfold t; rw [book]; exact (List.filter_sublist.map SummaryIntent.Closure.id).subset paid
  refine ⟨rfl,rfl,rfl,inc,again,?_,?_,fun a rows n => stale last mem a rows n⟩
  · unfold t; rw [book]; exact uncertain
  · intro limit; unfold t; rw [book]; exact (blocked limit true).2

open ViewSettlement.Demo in
@[coder_level 4] theorem paths :
    let s : State := ⟨before,none⟩
    let buy := Event.buy part .overflow 4
    let answer := Event.reply part.stamp.id (.response (SummaryCut.Demo.sample (some 2) (some 5)) true) [1] 4
    let accepted := (run catalog s [buy,answer,answer]).1
    let staleEdit := (run catalog s [buy,.edit ⟨[0],[1],4⟩,.edit ⟨[1],[0],13⟩,answer]).1
    let lost := (run catalog s [buy,.recover,answer,.recover]).1
    Valid catalog [0] before.owner.binding.root.record s ∧
    accepted.live.view.full = [1] ∧ staleEdit.live.view.full = [0] ∧ lost.live.view.full = [0] ∧
    accepted.live.book = staleEdit.live.book ∧ accepted.live.book.joint.meter.bill.calls = 1 ∧
    lost.live.book.joint.meter.bill.calls = 1 ∧ lost.live.book.joint.meter.bill.priced = false :=
  ⟨⟨start.1,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩
end Coder.System.ViewRun
