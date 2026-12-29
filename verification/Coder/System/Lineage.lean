import Coder.System.Selective
import Coder.System.Turns

namespace Coder.System.Lineage
open Session Recovery
open Reservation (Binding Phase)

/-- One writer. The submitted prompt fixes the initial generation, not
an equation between generation and visit serial. There is one merge and
one saved reminder per *continued* ordinary turn, and no other edits. -/
@[coder_level 1] structure Origin where
  generation : Nat
  stamp : Nat → Nat
  unique : ∀ i j, stamp i = stamp j → i = j

@[coder_level 1] def Origin.supply (o : Origin) : Selective.Supply :=
  ⟨o.stamp, o.unique, fun s => ⟨o.generation + 2 * s.bill.calls, {}, s.bill.calls⟩⟩

@[coder_level 1] structure Entry where
  stamp : Nat
  call : Accounting.Call

@[coder_level 1] abbrev Book := List Entry

/-- Reconstruct the next dispatch basis from the submitted generation
and the history of ordinary replies. Not a save on a stopped turn. -/
@[coder_level 2] def prepare (l : Journal.Ledger) (_ : Entry) : Journal.Ledger :=
  let merged := Journal.recover l (Journal.checkpoint l [])
  {merged with generation := merged.generation + 1}

@[coder_level 2] def basis (o : Origin) (xs : Book) :=
  xs.foldl prepare ⟨o.generation,{},0⟩

@[coder_level 2] theorem reconstruct (o : Origin) (xs : Book) :
    basis o xs = ⟨o.generation + 2 * xs.length,{},xs.length⟩ := by
  have fold (g n : Nat) : xs.foldl prepare ⟨g,{},n⟩ =
      ⟨g + 2 * xs.length,{},n + xs.length⟩ := by
    induction xs generalizing g n with
    | nil => simp
    | cons e xs ih =>
      have first : prepare ⟨g,{},n⟩ e = ⟨g+2,{},n+1⟩ := by
        simp [prepare,Journal.recovered_prefix]
      rw [List.foldl_cons,first,ih,List.length_cons]
      congr 1 <;> omega
  simpa [basis] using fold o.generation 0

@[coder_level 3, coder_invariant] def Linked (o : Origin) (xs : Book) (s : State) : Prop :=
  s.bill.calls = xs.length ∧ s.bill = (xs.map Entry.call).foldl Accounting.record {} ∧
  xs.map Entry.stamp = (List.range xs.length).map o.stamp

@[coder_level 2] theorem unchanged (o : Origin) {xs s t} (h : Linked o xs s)
    (eq : t.bill = s.bill) : Linked o xs t := by
  unfold Linked at *; rwa [eq]

@[coder_level 3] theorem append (o : Origin) {xs s t} (h : Linked o xs s) (e : Entry)
    (id : e.stamp = o.stamp s.bill.calls) (eq : t.bill = Accounting.record s.bill e.call) :
    Linked o (xs ++ [e]) t := by
  obtain ⟨n, bill, stamps⟩ := h
  have next : t.bill.calls = s.bill.calls + 1 := by rw [eq]; rfl
  refine ⟨by simp [next,n],by simp [eq,bill],?_⟩
  simp [stamps,List.range_succ,id,n]

@[coder_level 2] theorem fresh (o : Origin) {xs s} (h : Linked o xs s) :
    o.stamp s.bill.calls ∉ xs.map Entry.stamp := by
  rw [h.2.2]
  intro bad
  obtain ⟨i,mem,eq⟩ := List.mem_map.mp bad
  exact (Nat.ne_of_lt (List.mem_range.mp mem)) ((o.unique i _ eq).trans h.1)

@[coder_level 3] theorem origin (o : Origin) {xs s b} (h : Linked o xs s)
    (ok : Selective.Allocated o.supply s b) :
    b.base = basis o xs ∧ b.stamp ∉ xs.map Entry.stamp := by
  rw [ok.1,ok.2,reconstruct]
  exact ⟨by simp [Origin.supply,h.1],fresh o h⟩

@[coder_level 1] def debit (j : Job) : Entry := ⟨j.stamp,j.receipt.call⟩

/-- A Book records fully settled replies. During a loss the partial
receipt stays on disk, not in this prefix. Down requires the exact old
basis, even if metadata already records the next debit. -/
@[coder_invariant, coder_level 3] def Match (o : Origin) (xs : Book) : Phase → Prop
  | .live s => Linked o xs s
  | .held s b _ => Linked o xs s ∧ b.base = basis o xs ∧ b.stamp ∉ xs.map Entry.stamp
  | .down j _ _ _ => Linked o xs j.source ∧ j.base = basis o xs ∧ j.stamp ∉ xs.map Entry.stamp
  | .stopped j _ d _ => Linked o xs d.session ∧ d.transcript.replies = xs.length ∧
      d.transcript.generation = j.base.generation + 1 ∧
      ∃ prior, xs = prior ++ [debit j] ∧ j.base = basis o prior ∧ j.stamp ∉ prior.map Entry.stamp

@[coder_level 1] inductive Action where
  | run (a : Selective.Action)
  | repairLoss

@[coder_level 2] def record (o : Origin) (xs : Book) (p : Phase) : Selective.Action → Book
  | .direct _ _ r => xs ++ [⟨o.stamp xs.length,r.call⟩]
  | .settle b => xs ++ [⟨b.stamp,b.receipt.call⟩]
  | .recover => match p with
    | .down j .. => xs ++ [debit j]
    | _ => xs
  | _ => xs

variable (c : Config) (o : Origin)

@[coder_level 1] abbrev Node := Phase × Book

@[coder_level 3] inductive Step : Node → Action → Node → Prop where
  | run {p q a xs} : Selective.Step c o.supply p a q →
      Step (p,xs) (.run a) (q,record o xs p a)
  | repairLoss {j d img xs} : Step (.down j .debited d img,xs) .repairLoss
      (.down j .cleared (repair d) img,xs)

@[coder_level 3, coder_invariant] def Valid (n : Node) :=
  Selective.Valid c o.supply n.1 ∧ Match o n.2 n.1

@[coder_level 3] def Guard (xs : Book) (p : Phase) : Action → Prop
  | .run a => Selective.Allowed c o.supply p a ∧ match a with
    | .reserve _ b => b.base = basis o xs ∧ b.stamp ∉ xs.map Entry.stamp
    | .direct .. => o.stamp xs.length ∉ xs.map Entry.stamp
    | _ => True
  | .repairLoss => match p with
    | .down j .debited d _ => d.billing.receipt = true ∧ d.billing.last = some j.stamp ∧
        d.billing.entries = 0 ∧ d.pending = true
    | _ => False

@[coder_level 3] def system : Machine Node Action where
  init n := (Selective.system c o.supply).init n.1 ∧ n.2 = []
  valid := Valid c o
  permitted n := Guard c o n.2 n.1
  step := Step c o

@[coder_level 3] theorem restored {j k d img xs}
    (h : Match o xs (.down j k d img))
    (old : Selective.Valid c o.supply (.down j k d img))
    (done : Selective.Valid c o.supply (.stopped j k (Image.load c d img) img)) :
    Match o (xs ++ [debit j]) (.stopped j k (Image.load c d img) img) := by
  obtain ⟨linked,base,unused⟩ := h
  have id : j.stamp = o.stamp j.source.bill.calls := old.2.2.1
  have finish : Image.load c d img = settled j k := done.1.1.1.2.1
  rw [finish]
  refine ⟨append o linked (debit j) id rfl,?_,?_,xs,rfl,base,unused⟩
  · simp [settled,tail,Journal.recovered_prefix,base,reconstruct]
  · simp [settled,tail,Journal.recovered_prefix]

@[coder_level 3] theorem live {s e t xs} (h : Linked o xs s) (direct : Reservation.Direct e)
    (hit : step c s e = some t) : Linked o xs t := by
  apply unchanged o h
  cases e with
  | send id =>
    simp [step] at hit
    obtain ⟨_,_,_,rfl⟩ := hit
    rfl
  | post => contradiction
  | enqueue | cancel => simp [step] at hit; subst t; rfl

@[coder_level 4] theorem preserve {p a q xs} (old : Selective.Valid c o.supply p)
    (link : Match o xs p) (hit : Selective.Step c o.supply p a q) :
    Guard c o xs p (.run a) ∧ Valid c o (q, record o xs p a) := by
  obtain ⟨permit,good⟩ := (Selective.safe c o.supply).transition _ _ _ old hit
  refine ⟨⟨permit,?_⟩,good,?_⟩
  · cases hit <;> try trivial
    · change Linked o xs _ at link
      rw [← link.1]; exact fresh o link
    · rename_i offer; exact origin o link offer.2.1
  · change Match o (record o xs p a) q
    cases hit with
    | accept direct ok => exact live c o link direct ok
    | reject | denyDirect | denyReserve | mismatch => exact link
    | @direct s t shape id r text ok =>
      simp [step] at ok
      obtain ⟨_,rfl⟩ := ok
      exact append o link ⟨o.stamp xs.length,r.call⟩ (congrArg o.stamp link.1.symm) rfl
    | reserve offer => exact ⟨link,origin o link offer.2.1⟩
    | @settle s b img => exact append o link.1 ⟨b.stamp,b.receipt.call⟩ old.2.2.1 rfl
    | crash => exact link
    | recover => exact restored c o link old good
    | @again j k d img =>
      have finish : d = settled j k := old.1.1.1.2.1
      have cfg : j.config = c := old.1.1.1.1.1
      rw [← cfg,finish,Image.closed]; rw [finish] at link; exact link

@[coder_level 4] theorem safe : Safe (system c o) := by
  constructor
  · rintro ⟨p,xs⟩ ⟨start,empty⟩
    refine ⟨(Selective.safe c o.supply).initial _ start,?_⟩
    change xs = [] at empty
    obtain ⟨s,⟨rfl,_⟩,eq⟩ := start
    change p = .live (initial c) at eq
    subst p xs; exact ⟨rfl,rfl,rfl⟩
  · rintro _ _ _ ⟨old,link⟩ hit
    cases hit with
    | run h => exact preserve c o old link h
    | @repairLoss j d img xs =>
      change Selective.Valid c o.supply (.down j .debited d img) at old
      have eq : d = interrupt j .debited := old.1.1.1.2
      subst d
      exact ⟨⟨rfl,rfl,rfl,rfl⟩,⟨⟨⟨⟨old.1.1.1.1,rfl⟩,old.1.1.2⟩,old.1.2⟩,old.2⟩,link⟩

@[coder_level 1] abbrev Trace := Execution (system c o) (fun a => [a])

@[coder_level 2] theorem grows {p a q} (hit : Step c o p a q) : p.2 <+: q.2 := by
  cases hit with
  | @run p q a xs _ =>
    change xs <+: record o xs p a
    cases a <;> cases p <;> simp [record]
  | repairLoss => exact List.prefix_refl _

@[coder_level 3] theorem ordered {p xs q} (run : Trace c o p xs q) : p.2 <+: q.2 := by
  induction run with
  | nil => exact List.prefix_refl _
  | cons hit _ ih => exact (grows c o hit).trans ih

@[coder_level 4] theorem prefixes {p xs ys q} (start : Reachable (system c o) p)
    (run : Trace c o p (xs ++ ys) q) :
    ∃ t, Trace c o p xs t ∧ Trace c o t ys q ∧ Valid c o t ∧ p.2 <+: t.2 ∧ t.2 <+: q.2 ∧
      ∀ a rest, ys = a :: rest → Guard c o t.2 t.1 a := by
  suffices ∃ t, Trace c o p xs t ∧ Trace c o t ys q by
    obtain ⟨t,before,after⟩ := this
    have h := before.reachable start
    refine ⟨t,before,after,(safe c o).reachable h,ordered c o before,ordered c o after,?_⟩
    rintro a rest rfl
    cases after with
    | cons hit _ => exact (safe c o).dispatch h hit
  induction xs generalizing p with
  | nil => exact ⟨p,.nil,run⟩
  | cons a xs ih =>
    cases run with
    | cons hit tail =>
      obtain ⟨t,first,last⟩ := ih (.next start hit) tail
      exact ⟨t,.cons hit first,last⟩

@[coder_level 3] theorem repaired {j d img xs}
    (h : Reachable (system c o) (.down j .debited d img,xs)) :
    let fixed := repair d
    Step c o (.down j .debited d img,xs) .repairLoss (.down j .cleared fixed img,xs) ∧
    fixed.session = d.session ∧ fixed.transcript = d.transcript ∧
    fixed.billing.entries = d.billing.entries + 1 ∧ fixed.billing.receipt = false ∧
    fixed.billing.last = some j.stamp ∧ fixed.pending = true ∧
    Image.load c fixed img = Image.load c d img := by
  have v := (safe c o).reachable h
  have eq : d = interrupt j .debited := v.1.1.1.1.2
  have cfg : j.config = c := v.1.1.1.1.1.1
  have p : img = Image.capture j := v.1.1.2
  subst c d img
  refine ⟨.repairLoss,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  change Image.load j.config (interrupt j .cleared) _ = _
  rw [Image.sufficient,Image.sufficient]; rfl

@[coder_level 3] theorem unique {xs s} (h : Linked o xs s) : (xs.map Entry.stamp).Nodup := by
  rw [h.2.2]
  exact List.nodup_range.map o.stamp (fun {i j} ne eq => ne (o.unique i j eq))

/-- Link the exact live prefix to the producer of the next request. A
completed host exchange supplies permission and a matching send, not an
assumption that any active reply automatically causes another request. -/
@[coder_level 4] theorem continuation {s xs r}
    (reach : Reachable (system c o) (.live s,xs))
    (idle : s.pending = false) (paid : 0 < s.bill.calls) (host : Turns.Delivered c s r) :
    r.events = Delivery.success c ⟨s,r.view⟩ ∧
    Permit c s (.send (Session.fresh c s)) ∧
    ∃ l, ticket c s = some l ∧ (dispatched s l).bill = s.bill ∧
      Step c o (.live s,xs) (.run (.accept (.send (Session.fresh c s)))) (.live (dispatched s l),xs) ∧
      Linked o xs (dispatched s l) := by
  have v := (safe c o).reachable reach
  have active : Slice.Active c s := v.1.1.1.1
  obtain ⟨order,permit,l,grant,bill,hit,_⟩ := Turns.admitted c s r ⟨active.1,idle,paid⟩ host
  exact ⟨order,permit,l,grant,bill,.run (.accept trivial hit),unchanged o v.2 bill⟩

/-- Metadata and the usage journal can each lead the fully merged prefix
by the reserved debit. Only an unlogged receipt bridges that gap. -/
@[coder_level 2] def extend (xs : Book) (j : Job) (present : Bool) :=
  if present then xs ++ [debit j] else xs

@[coder_level 3] theorem interrupted {j k d img xs}
    (h : Reachable (system c o) (.down j k d img,xs)) :
    let charged := extend xs j d.billing.last.isSome
    let logged := extend xs j (d.billing.entries != 0)
    Linked o charged d.session ∧ logged <+: charged ∧
    charged.length = logged.length + (d.billing.receipt && d.billing.entries == 0).toNat ∧
    d.billing.entries ≤ 1 ∧ (d.billing.last = some j.stamp ↔ committed k = true) ∧
    d.transcript.replies = xs.length + d.billing.merged ∧
    d.transcript.generation = (basis o xs).generation + d.billing.merged ∧
    (charged.map Entry.stamp).Nodup := by
  have v := (safe c o).reachable h
  have m : Match o xs (.down j k d img) := v.2
  have id : j.stamp = o.stamp j.source.bill.calls := v.1.2.2.1
  have eq : d = interrupt j k := v.1.1.1.1.2
  have paid := append o m.1 (debit j) id
    (t := posted j.config j.source (reply j true)) rfl
  have aligned : Linked o (extend xs j d.billing.last.isSome) d.session := by
    subst d; cases k <;> first | exact m.1 | exact paid
  refine ⟨aligned,?_,?_,?_,?_,?_,?_,unique o aligned⟩
  all_goals
    have base : j.base = basis o xs := m.2.1
    subst d; cases k <;>
      simp [interrupt,commit,merge,repair,Billing.debitCall,Billing.clear,Billing.append,
        tail,Journal.recovered_prefix,extend,committed,base,reconstruct]

/-- A stale base or stamp is refused even with the correct pending visit,
regardless of whether its normalized usage matches the previous reply. -/
@[coder_level 3] theorem stale {s xs shape} {b : Binding}
    (h : Reachable (system c o) (.live s,xs))
    (bad : b.base ≠ basis o xs ∨ b.stamp ∈ xs.map Entry.stamp) :
    Step c o (.live s,xs) (.run (.denyReserve shape b)) (.live s,xs) ∧
    ¬ Guard c o xs (.live s) (.run (.reserve shape b)) ∧
    ∀ q, ¬ Step c o (.live s,xs) (.run (.reserve shape b)) q := by
  have invalid : ¬ (b.base = basis o xs ∧ b.stamp ∉ xs.map Entry.stamp) := by
    rintro ⟨same,unused⟩; exact bad.elim (· same) unused
  have no : ¬ Guard c o xs (.live s) (.run (.reserve shape b)) := fun ok => invalid ok.2
  exact ⟨.run (.denyReserve (fun offer => invalid (origin o ((safe c o).reachable h).2 offer.2.1))),
    no,fun _ hit => no ((safe c o).dispatch h hit)⟩

end Coder.System.Lineage
