import Coder.System.ArchiveFork
import Coder.System.BindingTrail
import Coder.System.Provenance
import Coder.System.ForkPendingReplay

/-! Inherited usage and a local failed exchange may share an ordinal, not a
source. The prefix is the live specification path of Ownership.square. The
parent actually remains at the cut until its own reopen. A plain terminal
validation rejection supplies no usage or tool result in this profile. -/
namespace Coder.System.ForkOrdinal
open Ownership OwnerChallenge.Checks
open Recovery (Cut interrupt)
open PendingRekey.Replay (job)

@[coder_level 0] def root : Binding := {other with root := {other.root with record := 23}}

@[coder_level 0] def dispatch (graph : Bool) (b : Binding) (n : Nat) : Exchange :=
  let i := b.root.record
  let visit := if graph then some ⟨⟨i,41⟩,"Coder","ask",1,0⟩ else none
  ⟨⟨⟨b,1,31,false⟩,⟨i,1,1,1⟩,41,visit,n⟩,0,50⟩

@[coder_level 0] def old (graph : Bool) : Answer :=
  ⟨dispatch graph home 0,63,job.stamp,90,job.receipt,[1]⟩

@[coder_level 2] def parent (graph : Bool) : List Action :=
  let r := old graph
  [beginGoal,.reserve none r.source.request,.send r.source,.response r.source (.paid r)]

@[coder_level 2] def attemptChild (graph : Bool) : List Action :=
  let x := dispatch graph root 1
  [.rotate sel.policy,beginGoal,.reserve none x.request,.send x,.response x .declined]

@[coder_level 3] def loaded (graph : Bool) (k : Cut) :=
  inherited (run (parent graph)) root (old graph) (ArchiveFork.inherited job k 1)

@[coder_level 3] def beforeFork (graph : Bool) (k : Cut) :=
  parent graph ++ [.settle,.branch root (loaded graph k).selection.checkpoint]

@[coder_level 3] theorem forked (graph : Bool) (k : Cut) :
    let s := run (parent graph)
    let t := loaded graph k
    Reserved s job (old graph) ∧ Coherent t ∧ t.journal = [old graph] ∧
      run (beforeFork graph k) = t ∧ authority t.selection = none ∧
      (PendingRekey.fork (interrupt job k) (Image.capture job) 1).1 =
        (interrupt job k,Image.capture job) := by
  intro s t
  have ok : Coherent s := (safe sel).reachable (reachable sel (parent graph))
  have res : Reserved s job (old graph) := by
    cases graph <;> exact ⟨⟨⟨_,[],.due (old _)⟩,rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl⟩
  have sep : Separate s.selection.binding root := by cases graph <;> decide +kernel
  obtain ⟨frame,_,_,_,u,h,e,co,_,_,_,pol,j,_⟩ := square ok res sep k 1
  refine ⟨res,co,?_,?_,pol,frame⟩
  · exact j.trans (by cases graph <;> rfl)
  · unfold run beforeFork
    rw [List.foldl_append]
    change Ownership.next (Ownership.next s .settle) (.branch root t.selection.checkpoint) = t
    change install u root t.selection.checkpoint = some t at e
    simp [Ownership.next,attempt,h,e]

@[coder_level 3] def stopped (graph : Bool) (k : Cut) :=
  (attemptChild graph).foldl Ownership.next (loaded graph k)

-- Reuse even the channel and local turn. A parent callback cannot be paired
-- with the new launch. The new request instead receives its own refusal.
@[coder_level 4] theorem collision (graph : Bool) (k : Cut) :
    let t := loaded graph k
    let x := dispatch graph root 1
    let r := old graph
    let holding := ((attemptChild graph).take 4).foldl Ownership.next t
    let u := stopped graph k
    OwnerChallenge.taken t (attemptChild graph) = attemptChild graph ∧
    holding.outstanding = some ⟨x.request,[],.waiting x⟩ ∧
    r.source.ordinal = x.ordinal ∧ r.source.channel = x.channel ∧
    r.source.request.grant.binding ≠ x.request.grant.binding ∧
    observe holding r.source (.paid r) = none ∧ observe holding x (.paid r) = none ∧
    observe holding x .declined = some u ∧ u.journal = [r] ∧
    u.goal.meter.bill = t.goal.meter.bill ∧ post u = none := by
  cases graph <;> cases k <;> exact ⟨rfl,rfl,rfl,rfl,by decide +kernel,rfl,rfl,rfl,rfl,rfl,rfl⟩

@[coder_level 3] def archive (k : Cut) (showParent : Bool) :=
  let src := Image.load job.config (interrupt job k) (Image.capture job)
  let rows := if showParent then ArchiveFork.visible 90 src.billing else []
  let b := ArchiveFork.inherited job k 1
  let rep := ArchiveFork.count 0 {} (rows ++ ArchiveFork.branchRows job k 1 90)
  -- Only a single known stamp, with one contributing record after deduplication.
  [rep.calls,rep.calls * b.bill.input,rep.calls * b.bill.output,rep.cost / 1000,
    rep.calls * (!b.bill.priced).toNat,(!rep.seen.isEmpty).toNat]

@[coder_level 4] def row (graph : Bool) (code : Nat) (k : Cut) :=
  let s := loaded graph k
  let t := stopped graph k
  let a := parent graph
  let b := attemptChild graph
  let asks := OwnerTrail.collect OwnerTrail.sends
  let posts := OwnerTrail.collect OwnerTrail.booked s b
  let before := asks (initial sel) a
  let after := asks s b
  let rejected := OwnerTrail.collect OwnerTrail.returns s b == after && !after.isEmpty && posts.isEmpty
  let marked := ArchiveFork.branchRows job k 1 90
  let meter := t.goal.meter.bill
  let image := PendingRekey.fork (interrupt job k) (Image.capture job) 1
  [graph.toNat,code,before.length,after.length,(!marked.isEmpty).toNat,
   before.length,(old graph).source.request.occurrence + 1,after.length,s.goal.meter.bill.calls + 1,
   (!rejected).toNat,if rejected then 400 else 0,after.length,posts.length,
   (posts.flatMap Answer.tools).length,meter.calls,meter.cost / 1000,
   (t.journal.getLast?.map Answer.stamp == image.2.billing.last).toNat,
   (image.1.1.billing.entries == (interrupt job k).billing.entries).toNat,
   (t.selection.binding.conversation != sel.binding.conversation).toNat,rejected.toNat] ++
   archive k true ++ archive k false

end Coder.System.ForkOrdinal

open Coder.System.ForkOrdinal in
@[coder_level 4] def Coder.forkOrdinal := [false,true].flatMap fun g =>
  [row g 8 .debited,row g 7 .merged]
