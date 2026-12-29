import Coder.System.Route

/-! The host grant is fixed on this route. Resolve the two dynamic inputs
of SendAttempt from successful BeginTurn and PrepareView marks. Sites 1
and 2 name these producers in the logical activation projection, not VM
node IDs. Serials are turn numbers, not report visit numbers. -/
namespace Coder.System.RouteClaim
open Route Session Handles HandlePath

@[coder_level 0] def port (c : Config) (site n : Nat) : Sigil.Port :=
  ⟨⟨c.run,c.owner,site,n⟩,0⟩

@[coder_level 1] def request (c : Config) (n : Nat) : Sigil.Activation :=
  ⟨key c n,[⟨port c 1 n,1⟩,⟨port c 2 n,2⟩]⟩

-- Do not project ill-typed values or a view of a different generation.
@[coder_level 1] def binding (c : Config) : Mark → Option (Sigil.Port × Nat)
  | .beginTurn (.turn n) => some (port c 1 n,1)
  | .prepared (.view n g) => if n = g then some (port c 2 n,2) else none
  | _ => none

@[coder_level 1] def store (c : Config) (es : List Mark) : Sigil.Store :=
  fun p => (es.filterMap (binding c)).lookup p

variable {c : Config} {i : Nat} {s p : State} {r : Reply} {f : Frame}

@[coder_level 2] theorem inputs (c : Config) (es : List Mark) (n : Nat) (g : Goal.State)
    (k : SigilGoal.Gate) (l u : Sigil.Ledger)
    (paid : SigilGoal.ask g k l (store c es) (request c n) = some u) :
    Mark.beginTurn (.turn n) ∈ es ∧ Mark.prepared (.view n n) ∈ es := by
  have matchInputs := (SigilGoal.fresh_visit _ _ _ _ _ _ paid).2.2.2
  have turn : (es.filterMap (binding c)).lookup (port c 1 n) = some 1 :=
    matchInputs ⟨port c 1 n,1⟩ (by simp [request])
  have view : (es.filterMap (binding c)).lookup (port c 2 n) = some 2 :=
    matchInputs ⟨port c 2 n,2⟩ (by simp [request])
  have present {a b} (h : (es.filterMap (binding c)).lookup a = some b) :
      ∃ m ∈ es, binding c m = some (a,b) := by
    apply List.mem_filterMap.mp
    generalize es.filterMap (binding c) = xs at h ⊢
    induction xs with
    | nil => contradiction
    | cons x xs ih =>
      rcases x with ⟨y,z⟩
      by_cases same : a = y
      · subst y; simp at h; simp [h]
      · simp [List.lookup,show (a == y) = false by simp [same]] at h
        exact .tail _ (ih h)
  obtain ⟨a,ma,ha⟩ := present turn
  obtain ⟨b,mb,hb⟩ := present view
  constructor
  · cases a <;> simp [binding] at ha
    all_goals rename_i v; cases v <;> simp [port] at ha
    subst_vars; exact ma
  · cases b <;> simp [binding] at hb
    all_goals rename_i v; cases v <;> simp [port] at hb
    grind

@[coder_level 3] theorem equivalent (w : Window c i s p r f) (l : Sigil.Ledger) :
    let t := observe c p r
    let k := readGate c s r (sealed f)
    let a := request c (f.host.turns+1)
    let es := script c t i
    let claim := SigilGoal.ask t.goal k t.tickets (store c es) a
    a.visit = fresh c t ∧ claim = ticket c t ∧
      (claim = some l ↔ Run c t (.final f.host) es
        (.sent (pending c.limit (i+1)) (expected c.limit (i+1)).ask.value (some (dispatched t l)))) := by
  intro t k a es claim
  have aligned := (align w).2.2.2
  have num : t.bill.calls = i+1 := aligned.calls
  have idle : t.pending = false := aligned.settled.2.1
  have id : a.visit = fresh c t := by unfold a fresh; rw [num,aligned.frame]; rfl
  have eq : claim = ticket c t := by
    have gateEq : k = gate c t := (source w).2.2.1
    unfold claim
    rw [gateEq,ticket,ite_eq_right (by simp [idle]),ite_eq_right (by omega)]
    unfold SigilGoal.ask Sigil.claim
    simp only [Sigil.ready,id]
    have matched : a.inputs.all (fun b => store c es b.port == some b.schema) = true := by
      unfold a; rw [aligned.frame]
      let n := i+1+1
      have data : es.filterMap (binding c) = [(port c 1 n,1),(port c 2 n,2)] := by
        simp [List.filterMap_cons,es,expected,script,binding,n]
      have ne : (port c 2 n == port c 1 n) = false := by simp [port]
      change (request c n).inputs.all _ = true
      simp [request,store,data,List.lookup,ne]
    simp only [matched,List.all_nil]
    rfl
  rw [eq]
  exact ⟨id,rfl,(possible aligned l).symm⟩

-- Adversarial proposed data; even if the signal and ticket would allow
-- another turn, stale inputs alone do not authorize the new visit.
@[coder_level 2] theorem missing (c : Config) (n : Nat) (es : List Mark)
    (g : Goal.State) (k : SigilGoal.Gate) (l : Sigil.Ledger)
    (bad : Mark.beginTurn (.turn n) ∉ es ∨ Mark.prepared (.view n n) ∉ es) :
    SigilGoal.ask g k l (store c es) (request c n) = none := by
  cases paid : SigilGoal.ask g k l (store c es) (request c n) with
  | none => rfl
  | some u => obtain ⟨turn,view⟩ := inputs c es n g k l u paid; grind

-- A sent event in *any* graph prefix has both actual producer values,
-- consumes one visit, and cannot be spliced into another continuation.
@[coder_level 3] theorem authorized (w : Window c i s p r f) {es : List Mark} {x : Node}
    (run : Run c (observe c p r) (.final f.host) es x) :
    let t := observe c p r
    let k := readGate c s r (sealed f)
    let a := request c (f.host.turns+1)
    let xs := es.filterMap (emit c i)
    es <+: script c t i ∧ (xs.map Prod.snd).count .reminder ≤ 1 ∧ xs.count (.ask,.sent) ≤ 1 ∧
    (es ≠ [] → ∀ y, ¬ Run c t x (script c t i) y) ∧
    ((.ask,.sent) ∈ xs → es = script c t i ∧
      xs = Delivery.success c ⟨t,i⟩ ∧ Permit c t (.send a.visit) ∧
      Sigil.route SigilGoal.edges (SigilGoal.signal t.goal k) = some .turn ∧
      a.visit ∉ t.tickets.used ∧ ∃ l, SigilGoal.ask t.goal k t.tickets (store c es) a = some l ∧
        l.left + 1 = t.tickets.left ∧ l.used = a.visit :: t.tickets.used ∧
        (∀ b ∈ a.inputs, store c es b.port = some b.schema) ∧
        x = .sent (pending c.limit (i+1)) (expected c.limit (i+1)).ask.value (some (dispatched t l)) ∧
        (∀ fs y, Run c t x fs y → fs = [] ∧ y = x) ∧
        (∀ id, step c (dispatched t l) (.send id) = none) ∧
        ∀ g k' data, SigilGoal.ask g k' l data a = none) := by
  intro t k a xs
  have aligned := (align w).2.2.2
  obtain ⟨pre,reminders,asks,hit⟩ := single aligned run
  refine ⟨pre,reminders,asks,no_reset aligned run,?_⟩
  intro send
  obtain ⟨exactLog,order,permit,_,l,grant,_,used,_,last,_,off,_⟩ := hit send
  obtain ⟨id,eq,_⟩ := equivalent w l
  have paid : SigilGoal.ask t.goal k t.tickets (store c es) a = some l := by
    rw [exactLog]; exact eq.trans grant
  obtain ⟨go,new,fuel,ports⟩ := SigilGoal.fresh_visit _ _ _ _ _ _ paid
  refine ⟨exactLog,order,?_,go,new,l,paid,fuel,?_,ports,last,?_,off,?_⟩
  · change Permit c t (.send (request c (f.host.turns+1)).visit); rw [id]; exact permit
  · unfold a; rw [id]; exact used
  · intro fs y path; exact terminal (by rw [last]; rfl) path
  · intro g k' data
    unfold SigilGoal.ask at paid ⊢
    exact Sigil.no_replay _ _ _ _ _ _ paid rfl

@[coder_level 3] theorem denied (w : Window c i s p r f)
    (veto : (queue c (observe c p r) (sealed f) f.obj.value).2 ≠ .delivered)
    (stress : List Reentry.Try) :
    let t := observe c p r
    let h := (queue c t (sealed f) f.obj.value).1
    ticket c t = none ∧ nativeTicket c t = none ∧ resume c t f = none ∧
    stress.foldl (Reentry.attempt c) h = h ∧
    (∀ op, Reentry.apply c (stress.foldl (Reentry.attempt c) h) op = none) ∧
    (∀ es x, Run c t (.final f.host) es x → (.ask,.sent) ∉ es.filterMap (emit c i)) := by
  intro t h
  have aligned := (align w).2.2.2
  obtain ⟨_,_,same,dead,off,_⟩ := slot aligned stress
  have no := off.mp veto
  obtain ⟨_,closed,_,_,_,native,_⟩ := Handles.decision aligned
  refine ⟨no,native.trans no,?_,same,dead,?_⟩
  · unfold resume t
    rw [closed]
    generalize eq : queue c (observe c p r) _ _ = q
    have notOk : q.2 ≠ .delivered := by rw [← eq]; exact veto
    rcases q with ⟨_,z⟩; cases z <;> first | rfl | contradiction
  · intro es x run send
    obtain ⟨_,_,_,_,l,grant,_⟩ := (single aligned run).2.2.2 send
    rw [no] at grant; contradiction

end Coder.System.RouteClaim
