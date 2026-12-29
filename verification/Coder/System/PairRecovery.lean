import Coder.System.SecondWriter
import Coder.System.PublishPair
import Coder.System.Reconcile
import Coder.System.Transfer

/-! Alternative histories of one held second reply. Publication represents
confirmed logical release. Reopening uses a captured normalized image, not
the old writer's cache. No transition here establishes filesystem custody. -/
namespace Coder.System.PairRecovery
open SecondWriter
open Recovery (Cut Disk)
open GoalResume (Saved)

variable (p : Bridge.Profile) (q : Plan)

@[coder_level 0] def job (l : Sigil.Ledger) :=
  (binding p q l).job p.cfg (pending p q l)

@[coder_level 1] def loaded (l : Sigil.Ledger) (k : Cut) :=
  let j := job p q l
  Reconcile.read p.cfg (Recovery.interrupt j k) (Image.capture j)

-- The one prior model is supplied by the fixed pair profile, not parsed
-- from the pending image. The second entry is owed to the held call.
@[coder_level 0] def saved (disk : Disk) := Transfer.saved disk [p.model] p.model

-- Limits take precedence. Only a volatile successful completion is lost.
@[coder_level 1] def outcome (paid : Bool) (g : Goal.State) : Goal.State :=
  if paid = false ∧ g.status = .complete then {g with status := .paused} else g

@[coder_level 1] def adjust (paid : Bool) (s : Saved) : Saved :=
  {s with state := {s.state with goal := outcome paid s.state.goal}}

@[coder_level 1] theorem goal_rule (g : Goal.State) (a : Option Nat) (paid : Bool)
    (active : g.status = .active) :
    Goal.reopen (Goal.settle g a (if paid then .complete else .progress)) =
      outcome paid (Goal.settle g a .complete) := by
  simp only [Goal.settle,active,ne_eq,not_true_eq_false,ite_false]
  split
  · cases paid <;> rfl
  · split <;> cases paid <;> rfl

@[coder_level 1] theorem unchanged (paid : Bool) (s : Saved) :
    adjust paid s = s ↔ paid = true ∨ s.state.goal.status ≠ .complete := by
  by_cases lost : paid = false ∧ s.state.goal.status = .complete
  · have mismatch : adjust paid s ≠ s := by
      intro eq
      have bad := congrArg (fun z : Saved => z.state.goal.status) eq
      simp [adjust,outcome,lost.1,lost.2] at bad
    exact ⟨fun h => False.elim (mismatch h),fun h => by grind⟩
  · have eq : adjust paid s = s := by simp [adjust,outcome,lost]
    rw [eq]; grind

-- Only update changes in Recovery.reply, and Session.posted uses it only
-- in the goal. This comparison is of Saved projections, never whole disks.
@[coder_level 3] theorem exact_saved {d l} (reach : Reachable (system p q) (d,.held l)) (k : Cut) :
    saved p (loaded p q l k) = adjust (Recovery.committed k) (snapshot p q l) := by
  have active : (job p q l).source.goal.status = .active := (bound p q reach).launch.2.2.2.2.1
  have tool : (job p q l).receipt.update = .complete := ((safe p q).reachable reach).2.2.2.2
  let j := job p q l
  have update : (Recovery.reply j (Recovery.committed k)).update =
      (if Recovery.committed k then .complete else .progress) := by
    change j.receipt.update = .complete at tool
    simp [Recovery.reply,GoalBatch.run,GoalBatch.perform,GoalBatch.accepts,tool]
  have eq : loaded p q l k = Recovery.settled j k := Image.sufficient j k
  rw [eq]
  have goal : (Recovery.settled j k).session.goal =
      outcome (Recovery.committed k) (final p q l).goal := by
    change Goal.reopen (Goal.settle j.source.goal j.receipt.amount
      (Recovery.reply j (Recovery.committed k)).update) =
      outcome (Recovery.committed k) (Goal.settle j.source.goal j.receipt.amount j.receipt.update)
    change j.receipt.update = .complete at tool
    rw [update,tool,goal_rule _ _ _ active]
  change Saved.mk {(final p q l) with goal := (Recovery.settled j k).session.goal}
    0 [p.model,p.model] = _
  rw [goal]; rfl

-- The ordinary first answer is outside Reservation's standalone alphabet.
-- Work directly from the reachable Lineage node, using a one-entry prior.
@[coder_level 3] theorem restore {d l} (reach : Reachable (system p q) (d,.held l)) (k : Cut) :
    let j := job p q l
    let raw := Recovery.interrupt j k
    let disk := loaded p q l k
    let image := Image.capture j
    let book := (PublishPair.image p q l).journal
    Lineage.Trace p.cfg p.origin (front p q (.held l)) [.run (.crash (binding p q l) k),.run .recover]
      (.stopped j k disk image,book) ∧
    Reconcile.Settled p j [prior p q] raw disk ∧
    GoalResume.Consistent p.cfg (saved p disk) ∧
    disk.session.bill = (final p q l).bill ∧ disk.session.goal.used = (final p q l).goal.used ∧
    (raw.billing.last = some j.stamp ↔ Recovery.committed k = true) := by
  intro j raw disk image book
  obtain ⟨path,durable,linked,bill,units,closed,status⟩ := second_cut p q reach k
  have line := ((safe p q).reachable reach).2.1
  have down : Reachable (Lineage.system p.cfg p.origin) (.down j k raw image,[prior p q]) :=
    .next line (Lineage.Step.run .crash)
  have stamp : raw.billing.last = some j.stamp ↔ Recovery.committed k = true :=
    (Lineage.interrupted p.cfg p.origin down).2.2.2.2.1
  have source : Slice.Active p.cfg j.source := ((Lineage.safe p.cfg p.origin).reachable line).1.1.1.1
  have owed : j.source.pending = true := (bound p q reach).permit.1
  have ready := GoalResume.handoff j k [p.model] p.model source.1 owed rfl
  have eq : disk = Recovery.settled j k := Image.sufficient j k
  have consistent : GoalResume.Consistent p.cfg (saved p disk) := by
    rw [eq,← Recovery.normalize]; exact ready
  have usage := Recovery.usage_once j k (source.2.2.1 owed)
  rw [Recovery.normalize] at usage
  have keep := durable
  obtain ⟨_,last,_,entries,_,calls,_,_,_,clear,_,graph,native⟩ := durable
  refine ⟨path,?_,consistent,bill,units,stamp⟩
  refine ⟨keep,consistent.2.2.1,linked,Lineage.unique p.origin linked,bill,?_,?_,
    entries,last,clear,graph,native,?_,closed⟩
  · rw [eq]; exact usage.1
  · rw [entries] at calls; exact calls
  · intro room; simp only [stamp]; exact status room

-- No third debit can occur in this stopped history. Further work needs
-- a distinct restart, not another settle of the held binding.
@[coder_level 3] theorem stopped {d l} (reach : Reachable (system p q) (d,.held l)) (k : Cut) :
    let j := job p q l
    let n : Lineage.Node := (.stopped j k (loaded p q l k) (Image.capture j),
      (PublishPair.image p q l).journal)
    Reachable (Lineage.system p.cfg p.origin) n ∧
    ∀ es z, Lineage.Trace p.cfg p.origin n es z → z = n ∧ ∀ a ∈ es, a = Lineage.Action.run .recover := by
  intro j n
  obtain ⟨path,settled,_⟩ := restore p q reach k
  refine ⟨path.reachable ((safe p q).reachable reach).2.1,?_⟩
  intro es z tail
  exact Reconcile.stopped p (k := k) (img := Image.capture j) settled tail

-- A proposed save is too early while held, and contenders cannot take
-- ownership. Construct a *successful* logical release via the real edge.
@[coder_level 3] theorem release {d l} (reach : Reachable (system p q) (d,.held l)) :
    (∀ (xs : List Nat) t, Refresh.Trace p.fd p.cfg (Bridge.seed p) d (xs.map WriterStop.busy) t ↔ t = d) ∧
    (∀ key i, PublishPair.Submit p q (d,.held l) key i false d ∧
      ∀ t, ¬ PublishPair.Submit p q (d,.held l) key i true t) ∧
    Step p q (d,.held l) (settle p q l) (d,.done l) ∧
    ∃ t, PublishPair.Submit p q (d,.done l) q.key (PublishPair.image p q l) true t := by
  have post := (finish p q reach).1
  have done := Reachable.next reach post
  have save := PublishPair.decide_save p q done q.key (PublishPair.image p q l)
  refine ⟨WriterStop.contend p (bound p q reach).owner,?_,post,_,save.2.1.mpr ⟨rfl,l,rfl,rfl⟩⟩
  intro key i
  have early : ¬ PublishPair.Allowed p q (d,.held l) key i := by
    rintro ⟨_,_,x,h,_⟩
    change Point.held l = .done x at h
    cases h
  refine ⟨.reject early,?_⟩
  intro t hit; cases hit with | saved ok => exact early ok

-- Equality of the compared accounting projection persists on re-read, not
-- through arbitrary new work: a paused goal may admit a fresh request.
@[coder_invariant, coder_level 3] structure Agreement (k : Cut) (live : Saved) (disk : Disk) : Prop where
  projection : saved p disk = adjust (Recovery.committed k) live
  equal_iff : saved p disk = live ↔ Recovery.committed k = true ∨ live.state.goal.status ≠ .complete
  bill : disk.session.bill = live.state.bill
  units : disk.session.goal.used = live.state.goal.used
  counts : GoalResume.calls (saved p disk) = GoalResume.calls live
  models : (saved p disk).models = live.models
  spending : Session.spent disk.session = Session.spent live.state
  stable : ∀ later, Reconcile.read p.cfg disk later = disk

@[coder_level 2] theorem reread {k live disk} (ok : Agreement p k live disk) (later : List Image.Pending) :
    let out := later.foldl (Reconcile.read p.cfg) disk
    out = disk ∧ Agreement p k live out := by
  suffices fixed : later.foldl (Reconcile.read p.cfg) disk = disk by
    exact ⟨fixed,fixed.symm ▸ ok⟩
  induction later with
  | nil => rfl
  | cons head rest ih => rw [List.foldl_cons,ok.stable]; exact ih

-- Compare with the actual target of Submit, not a separately reachable
-- disk or the held writer's pre-dispatch snapshot. The journal belongs to
-- the submit image and the lineage projection, not to Refresh.State.
@[coder_level 3] theorem compare {d l key i t}
    (reach : Reachable (system p q) (d,.held l))
    (hit : PublishPair.Submit p q (d,.done l) key i true t) (k : Cut) :
    let disk := loaded p q l k
    key = q.key ∧ i = PublishPair.image p q l ∧ WriterStop.Retired p t key ∧
    t.lock.core.disk = i.saved ∧ (t.localView key.process).saved = i.saved ∧
    Lineage.Linked p.origin i.journal t.lock.core.disk.state ∧
    Lineage.Linked p.origin i.journal disk.session ∧ (i.journal.map Lineage.Entry.stamp).Nodup ∧
    Agreement p k t.lock.core.disk disk := by
  intro disk
  have done := Reachable.next reach (finish p q reach).1
  obtain ⟨_,retired,live,cache,_,linked,unique,_⟩ := PublishPair.published p q done hit
  have ids : key = q.key ∧ i = PublishPair.image p q l := by
    cases hit with
    | saved ok =>
      obtain ⟨same,_,n,phase,img⟩ := ok
      change Point.done l = .done n at phase
      cases phase
      exact ⟨same,img⟩
  obtain ⟨rfl,rfl⟩ := ids
  obtain ⟨_,settled,_,bill,units,_⟩ := restore p q reach k
  have eq := exact_saved p q reach k
  refine ⟨rfl,rfl,retired,live,congrArg Refresh.Cache.saved cache,?_,settled.ledger,unique,?_⟩
  · rw [live]; exact linked
  · rw [live]
    change Agreement p k (snapshot p q l) (loaded p q l k)
    refine ⟨eq,?_,bill,units,?_,?_,congrArg (fun b : Accounting.Ledger =>
      Accounting.publish b.priced (b.cost + b.extra)) bill,settled.closed⟩
    · rw [eq]; exact unchanged _ _
    · rw [eq]; rfl
    · rw [eq]; rfl

-- External bytes and disk are inputs. The cut witnesses their custody;
-- neither the cut nor the original completion is fed into the loader.
@[coder_level 3] theorem readback {d l key i t raw bytes}
    (reach : Reachable (system p q) (d,.held l))
    (hit : PublishPair.Submit p q (d,.done l) key i true t)
    (custody : Reconcile.Custody (job p q l) (Image.capture (job p q l)) bytes raw) :
    let j := job p q l
    let disk := Reconcile.read p.cfg raw bytes
    Reconcile.Settled p j [prior p q] raw disk ∧
    GoalResume.Consistent p.cfg (saved p disk) ∧
    (saved p disk = t.lock.core.disk ↔
      raw.billing.last = some j.stamp ∨ t.lock.core.disk.state.goal.status ≠ .complete) ∧
    ∃ k, raw = Recovery.interrupt j k ∧ Agreement p k t.lock.core.disk disk ∧
      Lineage.Trace p.cfg p.origin (front p q (.held l)) [.run (.crash (binding p q l) k),.run .recover]
        (.stopped j k disk bytes,i.journal) := by
  intro j disk
  obtain ⟨rfl,k,rfl⟩ := custody
  obtain ⟨path,settled,consistent,_,_,stamp⟩ := restore p q reach k
  obtain ⟨_,same,_,_,_,_,_,_,agree⟩ := compare p q reach hit k
  refine ⟨settled,consistent,?_,k,rfl,agree,?_⟩
  · exact agree.equal_iff.trans (or_congr stamp.symm Iff.rfl)
  · rw [same]; exact path

-- The old key is retired forever in the original lease history. On the
-- independent, reset namespace the explicit distinctness check is needed:
-- Reconcile.alias_key rules out inferring this solely from reboot.
@[coder_level 4] theorem alternatives {d l} (reach : Reachable (system p q) (d,.held l))
    (k : Cut) (fd : LockIdentity.Identity) (i : Nat) (distinct : Lease.Key.mk i 1 ≠ q.key) :
    let disk := loaded p q l k
    let first := saved p disk
    let now := Reconcile.reloaded fd first i
    ∃ t, PublishPair.Submit p q (d,.done l) q.key (PublishPair.image p q l) true t ∧
      WriterStop.Retired p t q.key ∧ Agreement p k t.lock.core.disk disk ∧
      Reconcile.Opened p first q.key fd i ∧
      now.lock.core.disk = first ∧ now.lock.evidence = some (⟨i,1⟩,fd) ∧
      now.lock.core.disk.state.bill = t.lock.core.disk.state.bill ∧
      now.lock.core.disk.state.goal.used = t.lock.core.disk.state.goal.used ∧
      GoalResume.calls now.lock.core.disk = 2 ∧ GoalResume.calls t.lock.core.disk = 2 ∧
      now.lock.core.disk = adjust (Recovery.committed k) t.lock.core.disk := by
  intro disk first now
  obtain ⟨_,_,_,t,hit⟩ := release p q reach
  obtain ⟨_,_,retired,live,_,_,_,_,agree⟩ := compare p q reach hit k
  have opened := Reconcile.acquire p (restore p q reach k).2.2.1 fd i distinct
  have size : GoalResume.calls t.lock.core.disk = 2 := by rw [live]; rfl
  exact ⟨t,hit,retired,agree,opened,rfl,rfl,agree.bill,agree.units,agree.counts.trans size,size,
    agree.projection⟩

-- After independent restarts, use floors, not equality. This compares
-- both actual lease continuations to the released two-reply snapshot.
@[coder_invariant, coder_level 3] def Floor (base later : Saved) : Prop :=
  base.models <+: later.models ∧ base.state.goal.used ≤ later.state.goal.used ∧
  base.state.bill.cost + base.state.bill.extra ≤ later.state.bill.cost + later.state.bill.extra

@[coder_level 3] theorem suffix {d l t} (reach : Reachable (system p q) (d,.held l))
    (hit : PublishPair.Submit p q (d,.done l) q.key (PublishPair.image p q l) true t)
    {k fd i} (opened : Reconcile.Opened p (saved p (loaded p q l k)) q.key fd i)
    (left right : List Lease.Action) :
    let now := Reconcile.reloaded fd (saved p (loaded p q l k)) i
    let live := left.foldl (Lease.next p.cfg) t.lock.core
    let other := right.foldl (Lease.next p.cfg) now.lock.core
    Floor t.lock.core.disk live.disk ∧ Floor t.lock.core.disk other.disk ∧
    (∀ e, Lease.apply p.cfg live (.commit q.key e) = (.stale,live)) := by
  intro now live other
  have done := Reachable.next reach (finish p q reach).1
  obtain ⟨_,_,_,released,_,_,_,_,agree⟩ := compare p q reach hit k
  obtain ⟨_,models,units,protectedCost,stale⟩ := PublishPair.suffix p q done hit left
  have valid : Lease.Valid p.cfg now.lock.core :=
    ((Refresh.safe fd p.cfg _).reachable opened.ready).1.1
  have serial := (Lease.serial p.cfg valid right).1
  obtain ⟨_,priorModels,used,total⟩ := GoalResume.history p.cfg now.lock.core.disk
    (Lease.commits p.cfg now.lock.core right) valid.1
  rw [← serial] at priorModels used total
  refine ⟨?_,?_,stale⟩
  · rw [released]; exact ⟨models,units,protectedCost⟩
  · unfold Floor
    rw [← agree.models,← agree.units,← agree.bill]
    exact ⟨priorModels,used,total⟩

-- Single-call billing repair and the cumulative lineage book count
-- different things. The recovered disk also records whether a result was
-- saved; neither the cut tag nor the journal is a field of a Saved value.
@[coder_level 3] theorem scope_counts {d l} (reach : Reachable (system p q) (d,.held l)) (k : Cut) :
    let disk := loaded p q l k
    let book := (PublishPair.image p q l).journal
    disk.billing.entries = 1 ∧ disk.billing.merged = 1 ∧
    disk.transcript.replies = book.length ∧ book.length = 2 ∧
    disk.session.bill.calls = 2 ∧ disk.saved = (k != .reserved) ∧
    disk.repairs = (k != .merged).toNat := by
  intro disk book
  have done := (restore p q reach k).2.1
  have priorCalls : (job p q l).base.replies = 1 := rfl
  have merged := done.durable.2.2.2.2.2.2.1
  have replies := done.durable.2.2.2.2.2.2.2.1
  rw [priorCalls,merged] at replies
  have eq : disk = Recovery.settled (job p q l) k := Image.sufficient _ _
  exact ⟨done.entry,merged,replies,rfl,done.calls,by rw [eq]; rfl,by rw [eq]; rfl⟩

-- Compute only on the small candidate snapshot. The example below must
-- prove both publication and read-back agree with these two inputs.
@[coder_level 2] theorem restart_example (graph : Bool) :
    let p := Example.profile graph
    let l : Sigil.Ledger := ⟨1,[Mixed.second,Mixed.first]⟩
    let live := snapshot p Example.plan l
    let paused := adjust false live
    let again := GoalResume.Restart.mk graph 6 43 none (Session.measured .pause)
    let next := GoalResume.restart p.cfg paused again
    GoalResume.restart p.cfg live again = live ∧ GoalResume.calls next = 3 ∧
      next.state.goal.used = 82 ∧ next.models = [5,5,6] := by
  intro p l live paused again next
  let cfg := {p.cfg with run := again.run,cap := again.cap}
  have denied : Session.ticket cfg (GoalResume.reset cfg live) = none := rfl
  have grant : Session.ticket cfg (GoalResume.reset cfg paused) =
      some ⟨2,[Session.fresh cfg (GoalResume.reset cfg paused)]⟩ := rfl
  constructor
  · rw [GoalResume.restart,GoalResume.submit_eq,denied]
  · unfold next
    rw [GoalResume.restart,GoalResume.submit_eq,grant]
    exact ⟨rfl,rfl,rfl⟩

-- No crash and recovery in sequence. Compare two alternative outcomes of
-- the very same held pair, then offer both the same new user restart.
@[coder_level 4] theorem mismatch (graph : Bool) :
    let p := Example.profile graph
    let q := Example.plan
    let l : Sigil.Ledger := ⟨1,[Mixed.second,Mixed.first]⟩
    let fd : LockIdentity.Identity := ⟨3,76⟩
    let early := saved p (loaded p q l .recorded)
    let late := saved p (loaded p q l .debited)
    let now := Reconcile.reloaded fd early 8
    let again := GoalResume.Restart.mk graph 6 43 none (Session.measured .pause)
    ∃ d t, Reachable (system p q) (d,.held l) ∧
      PublishPair.Submit p q (d,.done l) q.key (PublishPair.image p q l) true t ∧
      WriterStop.Retired p t q.key ∧ Reconcile.Opened p early q.key fd 8 ∧
      now.lock.core.disk.state.bill = t.lock.core.disk.state.bill ∧
      GoalResume.calls now.lock.core.disk = 2 ∧ GoalResume.calls t.lock.core.disk = 2 ∧
      now.lock.core.disk.state.goal.used = 55 ∧ t.lock.core.disk.state.goal.used = 55 ∧
      now.lock.core.disk.state.goal.status = .paused ∧ t.lock.core.disk.state.goal.status = .complete ∧
      early ≠ t.lock.core.disk ∧ late = t.lock.core.disk ∧
      GoalResume.restart p.cfg t.lock.core.disk again = t.lock.core.disk ∧
      ∃ u, Refresh.Step fd p.cfg now (.commit ⟨8,1⟩ again) u ∧
        Reachable (Refresh.system fd p.cfg early) u ∧ u.lock.core.held = none ∧
        GoalResume.calls u.lock.core.disk = 3 ∧ u.lock.core.disk.state.goal.used = 82 ∧
        u.lock.core.disk.models = [5,5,6] := by
  intro p q l fd early late now again
  obtain ⟨d,_,_,reach,_⟩ := Example.witness graph
  have distinct : Lease.Key.mk 8 1 ≠ q.key := by change Lease.Key.mk 8 1 ≠ ⟨7,1⟩; decide
  obtain ⟨t,hit,retired,matchEarly,opened,_,_,bill,units,count,size,_⟩ :=
    alternatives p q reach .recorded fd 8 distinct
  obtain ⟨_,_,_,live,_,_,_,_,matchLate⟩ := compare p q reach hit .debited
  have complete : t.lock.core.disk.state.goal.status = .complete := by rw [live]; rfl
  have diff : early ≠ t.lock.core.disk := by
    intro same
    rcases matchEarly.equal_iff.mp same with absent | notDone
    · cases absent
    · exact notDone complete
  have delta : early = adjust false t.lock.core.disk := matchEarly.projection
  have used : t.lock.core.disk.state.goal.used = 55 := by rw [live]; rfl
  have paused : early.state.goal.status = .paused := by rw [delta]; simp [adjust,outcome,complete]
  have denied : GoalResume.restart p.cfg t.lock.core.disk again = t.lock.core.disk := by
    rw [live]; exact (restart_example graph).1
  obtain ⟨u,step,ready,eq,free⟩ := opened.writer again
  refine ⟨d,t,reach,hit,retired,opened,bill,count,size,units.trans used,used,paused,complete,diff,
    matchLate.equal_iff.mpr (.inl rfl),denied,u,step,ready,free,?_⟩
  change u.lock.core.disk = GoalResume.restart p.cfg early again at eq
  rw [eq,delta,live]
  exact (restart_example graph).2

end Coder.System.PairRecovery
