import Coder.System.Fork

namespace Coder.System.Fork.Custody
open Lifecycle AccountedGoal

-- The parent's process override and new home defaults are not saved settings.
@[coder_level 0] structure Limit where
  saved : Option Nat
  cli : Option Nat := none

@[coder_level 1] def Limit.active (l : Limit) : Option Nat := l.cli.or l.saved
@[coder_level 1] def Limit.copy (l : Limit) (cli : Option Nat) : Limit := ⟨l.saved,cli⟩

@[coder_level 3] theorem boundary (p : Pair) (s : Joint) (ok : Valid p.parent.id s)
    (l : Limit) (cli : Option Nat) (xs : List Input) (cmd : Command) (x : Checks)
    (n : Nat) (selected : cli.or l.saved = some n)
    (insufficient : s.meter.bill.priced = false ∨ n ≤ s.meter.bill.cost + s.meter.bill.extra) :
    let child := xs.foldl Fork.next (split p s) .child
    let cap := (l.copy cli).active
    result child ⟨cap,.command cmd x⟩ ≠ .started ∧
    result child ⟨cap,.dispatch true⟩ ≠ .sent := by
  exact ⟨(floor p ok xs .child ⟨_,.command cmd x⟩ n selected insufficient).1,
    (floor p ok xs .child ⟨_,.dispatch true⟩ n selected insufficient).2⟩

@[coder_level 0] def pair : Pair := ⟨⟨17,91⟩,⟨23,91⟩,rfl,by decide,707,808,by decide⟩

@[coder_level 1] def launchAt (label : Nat) (cap : Option Nat) : Proposal :=
  ⟨cap,.command (.replace ⟨label,13⟩ (some 100) .plain) {}⟩

-- One reply offered per goal. Only an issued request gets its matching key.
@[coder_level 3] def proposals (s : Joint) (label : Nat) (cap : Option Nat) (r : Session.Receipt) :=
  let a := launchAt label cap
  let t := advance s a
  let ask : Proposal := ⟨cap,.dispatch true⟩
  if result s a = .started ∧ result t ask = .sent then
    [a,ask,⟨cap,.reply ⟨key (advance t ask).localState,r⟩⟩,⟨cap,.stop false⟩]
  else [a]

@[coder_level 3] def reason (s : Joint) (cap : Option Nat) : Nat :=
  let b := s.meter.bill
  match Spending.policy cap (Accounting.publish b.priced (b.cost + b.extra)) with
  | .allow => 0 | .reached => 1 | .unknown => 2

@[coder_level 1] def status (g : Option Goal.State) : Nat := match g with
  | none => 0
  | some g => match g.status with
    | .paused => 1 | .complete => 2 | _ => 3

@[coder_level 2] def sample (graph : Bool) (s : Joint) (rs : List (Reply Session.Receipt)) :=
  let b := s.meter.bill
  let tools := (rs.filter fun r => decide (r.payload.update = .complete)).length
  [b.calls,rs.length,status s.localState.goal,used s.localState,b.priced.toNat,
   b.cost / 1000,tools,tools,if graph then rs.length else 0]

@[coder_level 1] def settings : Nat → Limit
  | 0 => ⟨some 20000000,some 1000000000⟩
  | 1 => ⟨some 40000000,some 1000000000⟩
  | _ => ⟨none,none⟩

@[coder_level 3] def seed (n : Nat) :=
  let cap := (settings n).active
  let r := if n < 2 then GoalResume.billed .progress 2 else Session.measured .progress
  proposals (start pair.parent.id) 1 cap r

@[coder_level 3] def parent (n : Nat) := (seed n).foldl advance (start pair.parent.id)

@[coder_level 3] theorem ready (n : Nat) : Valid pair.parent.id (parent n) :=
  (history (AccountedGoal.initial _) (seed n)).1

@[coder_level 3] def childLimit (n : Nat) := (settings n).copy (if n = 2 then some 40000000 else none)

@[coder_level 3] def retry (n : Nat) (s : Joint) :=
  let cap := ((childLimit n).copy (some (if n = 1 then 30000000 else 20000000))).active
  let t := advance s ⟨cap,.reopen⟩
  (result t (launchAt 3 cap),advance t (launchAt 3 cap))

-- Only an idle parent can publish a branch. Preserve the ordered receipt
-- prefix, not just its length. The copied id remains a parent receipt.
@[coder_level 1] abbrev Book := List (Reply Session.Receipt)
@[coder_level 1] structure Snapshot where
  joint : Joint
  journal : Book
  last : Option Key

@[coder_level 2, coder_invariant] def Linked (s : Snapshot) : Prop :=
  s.joint.meter.bill.calls = s.journal.length ∧
  s.last = s.journal.getLast?.map Reply.key ∧ (s.journal.map Reply.key).Nodup

@[coder_level 3] def publish (p : Pair) (s : Snapshot) : Option Snapshot :=
  if s.joint.localState.pending then none else
    some {s with joint := branch p.child.id s.joint}

@[coder_level 3] theorem installed_book (p : Pair) (s : Snapshot) (linked : Linked s)
    (ok : Valid p.parent.id s.joint) :
    (publish p s = none ↔ s.joint.localState.pending = true) ∧
    ∀ t, publish p s = some t → Linked t ∧ Valid p.child.id t.joint ∧
      t.journal = s.journal ∧ t.last = s.last ∧ t.joint.localState.goal = none := by
  unfold publish; split
  · simp_all
  · rename_i hn; simp only [reduceCtorEq,hn,Option.some.injEq]
    exact ⟨trivial,fun _ eq => eq ▸ ⟨linked,(inherits ok _).1,rfl,rfl,rfl⟩⟩

@[coder_level 2] def append (s : Snapshot) (t : Joint) (new : Book) : Snapshot :=
  {joint := t,journal := s.journal ++ new,last := (new.getLast?.map Reply.key).or s.last}

@[coder_level 3] theorem suffix (p : Pair) (s t : Snapshot) (h : publish p s = some t)
    (linked : Linked s) (ok : Valid p.parent.id s.joint)
    (owned : ∀ k ∈ s.journal.map Reply.key, k.owner = p.parent.id) (xs : List Input) :
    let f := split p s.joint
    let rs := posted f .child xs
    let u := append t (xs.foldl Fork.next f .child) rs
    Linked u ∧ (u.last = s.last ↔ rs = []) := by
  intro f rs u
  obtain ⟨_,_,book,last,_⟩ := (installed_book p s linked ok).2 t h
  obtain ⟨_,_,nd,child,_⟩ := history (installed p ok .child) (localize .child xs)
  have distinct : ∀ a ∈ s.journal.map Reply.key, ∀ b ∈ rs.map Reply.key, a ≠ b := by
    intro a ha b hb eq
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hb
    exact p.fresh ((owned a ha).symm.trans ((congrArg Key.owner eq).trans (child r hr)))
  have joint : ((s.journal ++ rs).map Reply.key).Nodup := by
    rw [List.map_append,List.nodup_append];exact ⟨linked.2.2,nd,distinct⟩
  have size := (receipts p ok xs).2 .child
  change (xs.foldl Fork.next f .child).meter.bill = (rs.map _).foldl _ _ at size
  unfold u append; simp only [Linked,book,last,size,calls,List.length_map,List.length_append,linked.1]
  refine ⟨⟨trivial,?_,joint⟩,?_⟩
  · rw [linked.2.1,List.getLast?_append];cases rs.getLast? <;> rfl
  · cases eq : rs.getLast? with
    | none => simp [List.getLast?_eq_none_iff.mp eq]
    | some r =>
      have hr : r ∈ rs := (List.singleton_suffix_iff_getLast?_eq_some.mpr eq).subset (by simp)
      have ne : rs ≠ [] := by intro he; simp [he] at hr
      simp only [ne,iff_false,Option.map_some,Option.or]
      intro clash
      have seen : s.journal.getLast?.map Reply.key = some r.key := linked.2.1.symm.trans clash.symm
      obtain ⟨a,ha,keyEq⟩ := Option.map_eq_some_iff.mp seen
      exact distinct _ (List.mem_map.mpr ⟨a,(List.singleton_suffix_iff_getLast?_eq_some.mpr ha).subset (by simp),rfl⟩)
        _ (List.mem_map.mpr ⟨r,hr,rfl⟩) keyEq

@[coder_level 3] def base (n : Nat) : Snapshot :=
  let s := start pair.parent.id
  let old := replies AccountedGoal.decode s.localState (events s (seed n))
  ⟨parent n,old,old.getLast?.map Reply.key⟩

@[coder_level 3] theorem base_linked (n : Nat) : Linked (base n) ∧
    ∀ k ∈ (base n).journal.map Reply.key, k.owner = pair.parent.id := by
  obtain ⟨_,_,nd,owned,bill,_⟩ := history (AccountedGoal.initial pair.parent.id) (seed n)
  refine ⟨⟨?_,rfl,nd⟩,?_⟩
  · unfold base parent; simp only [bill,calls,List.length_map]; exact Nat.zero_add _
  · intro k hk;obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hk;exact owned r hr

@[coder_level 3] def childSteps (n : Nat) (b : Joint) : List Input :=
  (proposals b 2 (childLimit n).active (GoalResume.billed .complete 1)).map fun e => (.child,e)

@[coder_level 4] theorem cases_checked :
    ∀ n : Fin 4, ∃ b, publish pair (base n) = some b ∧
      let xs := childSteps n b.joint
      let t := xs.foldl Fork.next (split pair (parent n)) .child
      t.meter.bill.calls = 1 + n.val % 2 ∧ used t.localState = 27 * (n.val % 2) ∧
      (retry n t).1 = Verdict.preflight ∧ t.meter.retired = 27 := by
  intro n
  refine ⟨{base n with joint := branch pair.child.id (parent n)},?_⟩
  have idle : ∀ i : Fin 4, (base i).joint.localState.pending = false := by decide +kernel
  refine ⟨by unfold publish; rw [idle n]; rfl,?_⟩
  revert n; decide +kernel

-- These four scripts have at most one accepted reply per owner, so owner
-- is a sufficient normalized billing label here (not for statistics above).
-- The copied prefix is discarded even when the source archive is absent.
@[coder_level 3] def aggregate (visible : Bool) (old fresh : Book) : List Nat :=
  let parent := if visible then old else []
  let notes := old.map (stamped Key.owner)
  let branch := (notes.map some ++ none :: (fresh.map (stamped Key.owner)).map some).foldl collect []
  let report := (parent.map (stamped Key.owner) ++ branch).foldl (Billing.add 0) {}
  let missing := ((parent ++ fresh).filter fun r => r.payload.charge.isNone).length
  [report.calls,report.cost / 1000,missing,(!parent.isEmpty).toNat + (!branch.isEmpty).toNat]

@[coder_level 3] theorem child_only (old fresh : Book) :
    let t := (fresh.map (stamped Key.owner)).foldl (Billing.add 0) {}
    aggregate false old fresh = [t.calls,t.cost / 1000,
      (fresh.filter fun r => r.payload.charge.isNone).length,(!fresh.isEmpty).toNat] := by
  unfold aggregate
  simp only [barrier]
  simp

@[coder_level 4] def row (graph : Bool) (n : Nat) :=
  let p := pair
  let a := base n
  match publish p a with
  | none => []
  | some b =>
    let f := split p a.joint
    let l := childLimit n
    let xs := childSteps n b.joint
    let t := xs.foldl Fork.next f
    let z := append b (t .child) (posted f .child xs)
    let granted := BashGrants.write (fun _ => none) ⟨p.parent.id,91,true,.allow⟩
    let shell := BashGrants.enabled granted ⟨p.child.id,91,true,.inheritGrant⟩
    let same := (t .parent).localState == a.joint.localState &&
      (t .parent).meter.bill.calls == a.joint.meter.bill.calls && (posted f .parent xs).isEmpty
    let sent := z.joint.localState.issued > 0
    [graph.toNat,n,l.saved.getD 0 / 1000,(p.parent.id != b.joint.localState.owner).toNat,
     (p.oldProvider != p.newProvider).toNat,(decide (b.journal.map Reply.key = a.journal.map Reply.key)).toNat,
     (decide (a.last = b.last)).toNat,(decide sent).toNat,reason b.joint l.active,
     (decide (b.last ≠ z.last)).toNat,(decide ((retry n z.joint).1 = Verdict.preflight)).toNat,
     (!shell).toNat,same.toNat] ++ sample graph a.joint a.journal ++ sample graph b.joint b.journal ++
     sample graph z.joint z.journal ++ sample graph (retry n z.joint).2 z.journal ++
     aggregate true a.journal (posted f .child xs) ++ aggregate false a.journal (posted f .child xs)

end Coder.System.Fork.Custody

@[coder_level 4] def Coder.forkCustody := [false,true].flatMap fun g =>
  (List.range 4).map (System.Fork.Custody.row g)
