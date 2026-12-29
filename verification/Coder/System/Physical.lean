import Coder.System.Refinement
import Coder.System.Exchanges

/-! A single, serialized logical turn. An admitted request creates an
obligation; only its matching callback can append a physical receipt.
A tool reply permits a new *attempt*, not a prepaid continuation. -/
namespace Coder.System.Physical
open Exchanges

@[coder_level 1] structure Stamp where
  turn : Lifecycle.Key
  serial : Nat
  deriving DecidableEq

@[coder_level 0] inductive Phase | ready | owed | closed deriving DecidableEq

@[coder_level 1] structure State where
  turn : Lifecycle.Key
  data : Window
  phase : Phase := .ready
  estimated : Bool := false

@[coder_level 1] def stamp (s : State) : Stamp := ⟨s.turn,s.data.meter.bill.calls + 1⟩

@[coder_level 1] inductive Event where
  | ask (enabled : Bool)
  | callback (tag : Stamp) (p : Packet)
  | stop

@[coder_level 1] inductive Effect where
  | send (tag : Stamp)
  | post (tag : Stamp) (p : Packet)
  | park
  | refuse

@[coder_level 2] def admit (cap : Option Nat) (s : State) (enabled : Bool) :=
  enabled && s.phase == .ready && s.data.goal.status == .active &&
    AccountedGoal.allowed s.data.meter cap

@[coder_level 2] def record (s : State) (p : Packet) : State :=
  let t := pay s.data p
  {s with
    data := t, estimated := s.estimated || !p.receipt.cacheMeasured || p.receipt.amount.isNone,
    phase := if !p.tools.isEmpty && t.goal.status == .active then .ready else .closed}

@[coder_level 3] def perform (cap : Option Nat) (s : State) : Event → Effect × State
  | .ask enabled => if admit cap s enabled then (.send (stamp s),{s with phase := .owed})
                    else (.refuse,s)
  | .callback tag p => if s.phase = .owed ∧ tag = stamp s then (.post tag p,record s p)
                        else (.refuse,s)
  | .stop => if s.phase = .ready then (.park,{s with phase := .closed}) else (.refuse,s)

-- Only a live, authorized request can be outstanding. An owed reply may
-- still post after stop was requested: refusing stop does not erase debt.
@[coder_invariant, coder_level 3] def Valid (cap : Option Nat) (s : State) :=
  Lifetime.Balanced s.data.meter s.data.goal.used ∧
  (s.phase = .owed → Open cap s.data)

@[coder_level 3] def Permit (cap : Option Nat) (s : State) : Event × Effect → Prop
  | (.ask b,.send k) => b ∧ s.phase = .ready ∧ Open cap s.data ∧ k = stamp s
  | (.callback k p,.post k' p') => s.phase = .owed ∧ k = stamp s ∧ k' = k ∧ p' = p
  | (.stop,.park) => s.phase = .ready
  | (_,.refuse) => True
  | _ => False

@[coder_level 3] def machine (cap : Option Nat) : Machine State (Event × Effect) where
  init s := Lifetime.Balanced s.data.meter s.data.goal.used ∧ s.phase = .ready
  valid := Valid cap
  step s e t := perform cap s e.1 = (e.2,t)
  permitted := Permit cap

@[coder_level 3] theorem decision (cap : Option Nat) (s : State) (b : Bool) :
    admit cap s b ↔ b ∧ s.phase = .ready ∧ Open cap s.data := by
  simp [admit,Open,and_assoc]

@[coder_level 3] theorem safe (cap : Option Nat) : Safe (machine cap) := by
  constructor
  · rintro s ⟨ok,h⟩; exact ⟨ok,by simp [h]⟩
  · rintro s ⟨e,f⟩ t ok step
    change Valid cap s at ok
    change perform cap s e = (f,t) at step
    change Permit cap s (e,f) ∧ Valid cap t
    cases e with
    | ask b =>
      simp only [perform] at step
      split at step
      · rename_i h
        obtain ⟨pass,idle,allow⟩ := (decision _ _ _).mp h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj step
        exact ⟨⟨pass,idle,allow,rfl⟩,ok.1,fun _ => allow⟩
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj step; exact ⟨trivial,ok⟩
    | callback k p =>
      simp only [perform] at step
      split at step
      · rename_i h
        have legal : Legal cap s.data [p] := ⟨ok.2 h.1,by simp,trivial⟩
        have bal := (Exchanges.history cap s.data [p] ok.1 legal).1
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj step
        exact ⟨⟨h.1,h.2,rfl,rfl⟩,bal,by simp [record]; split <;> simp⟩
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj step; exact ⟨trivial,ok⟩
    | stop =>
      simp only [perform] at step
      split at step
      · rename_i h; obtain ⟨rfl,rfl⟩ := Prod.mk.inj step
        exact ⟨h,ok.1,by simp⟩
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj step; exact ⟨trivial,ok⟩

@[coder_level 1] def packet : Effect → Option Packet
  | .post _ p => some p
  | _ => none

@[coder_level 1] def launched : Effect → Option Stamp
  | .send k => some k
  | _ => none

@[coder_level 1] def paid : Effect → Option Stamp
  | .post k _ => some k
  | _ => none

@[coder_level 1] def debt (s : State) := if s.phase = .owed then [stamp s] else []

@[coder_level 1] def estimate (p : Packet) := !p.receipt.cacheMeasured || p.receipt.amount.isNone

@[coder_level 2] abbrev Run (cap : Option Nat) := Execution (machine cap) (fun e => [e.2])

variable {cap : Option Nat} {s t : State} {xs : List Effect}

-- The empty list of pending stamps is not interchangeable with a refused
-- callback: both attempts and their outcomes remain visible in the trace.
@[coder_level 3] theorem history (ok : Valid cap s) (run : Run cap s xs t) :
    Valid cap t ∧ Legal cap s.data (xs.filterMap packet) ∧
    t.data = (xs.filterMap packet).foldl pay s.data ∧ t.turn = s.turn ∧
    t.estimated = (s.estimated || (xs.filterMap packet).any estimate) ∧
    debt s ++ xs.filterMap launched = xs.filterMap paid ++ debt t ∧
    (s.phase = .closed → xs.filterMap packet = []) := by
  induction run with
  | nil => simp [ok,Legal]
  | @cons s e u xs t step _ ih =>
    have good := ((safe cap).transition _ _ _ ok step).2
    obtain ⟨valid,legal,eq,id,est,order,closed⟩ := ih good
    obtain ⟨a,f⟩ := e
    change perform cap s a = (f,u) at step
    simp only [List.singleton_append,List.filterMap_cons]
    refine ⟨valid,?_⟩
    cases a with
    | ask b =>
      simp only [perform] at step
      split at step
      · rename_i h
        have idle := ((decision _ _ _).mp h).2.1
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj step
        refine ⟨legal,eq,id,est,?_,by simp [idle]⟩
        simpa [debt,idle,stamp,launched,paid] using order
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj step; exact ⟨legal,eq,id,est,order,closed⟩
    | stop =>
      simp only [perform] at step
      split at step
      · rename_i h; obtain ⟨rfl,rfl⟩ := Prod.mk.inj step
        refine ⟨legal,eq,id,est,?_,by simp [h]⟩
        simpa [debt,h,launched,paid] using order
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj step; exact ⟨legal,eq,id,est,order,closed⟩
    | callback tag p =>
      simp only [perform] at step
      split at step
      · rename_i h; obtain ⟨rfl,rfl⟩ := Prod.mk.inj step
        refine ⟨⟨ok.2 h.1,?_,legal⟩,eq,id,?_,?_,by simp [h.1]⟩
        · exact fun more empty => more (closed (by simp [record,empty]))
        · simpa [record,packet,estimate,Bool.or_assoc] using est
        · have none : debt (record s p) = [] := by simp [debt,record]; split <;> simp
          rw [none,List.nil_append] at order
          simp [debt,launched,paid,h.1,h.2,order]
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj step; exact ⟨legal,eq,id,est,order,closed⟩

@[coder_level 3] theorem serials (run : Run cap s xs t) :
    (xs.filterMap paid).map Stamp.serial =
      List.range' (s.data.meter.bill.calls + 1) (xs.filterMap packet).length := by
  induction run with
  | nil => rfl
  | @cons s e u xs t step _ ih =>
    obtain ⟨a,f⟩ := e
    change perform cap s a = (f,u) at step
    simp only [List.singleton_append,List.filterMap_cons]
    cases a with
    | ask b | stop =>
      simp only [perform] at step
      split at step <;> obtain ⟨rfl,rfl⟩ := Prod.mk.inj step <;> exact ih
    | callback k p =>
      simp only [perform] at step
      split at step
      · rename_i h; obtain ⟨rfl,rfl⟩ := Prod.mk.inj step
        rw [h.2]; exact congrArg (List.cons (stamp s).serial) ih
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj step; exact ih

@[coder_level 0] theorem distinct (n len : Nat) : (List.range' n len).Nodup := by
  induction len generalizing n with
  | zero => exact .nil
  | succ len ih =>
    rw [List.range'_succ,List.nodup_cons]
    refine ⟨?_,ih _⟩
    intro h
    obtain ⟨i,_,hi⟩ := List.mem_range'.mp h
    omega

@[coder_level 3] theorem conserved (ok : Valid cap s) (idle : s.phase = .ready)
    (run : Run cap s xs t) :
    let ps := xs.filterMap packet
    (xs.filterMap paid).Nodup ∧ xs.filterMap launched = xs.filterMap paid ++ debt t ∧
    t.data.meter.bill = (ps.map charge).foldl Accounting.record s.data.meter.bill ∧
    t.data.goal.used = s.data.goal.used + (ps.map units).sum ∧
    (t.data.meter.bill.complete = true ↔ s.data.meter.bill.complete = true ∧ complete ps) := by
  intro ps
  obtain ⟨_,legal,eq,_,_,order,_⟩ := history ok run
  obtain ⟨_,_,_,_,amount,bill,_⟩ := Exchanges.history cap _ _ ok.1 legal
  rw [show debt s = [] by simp [debt,idle],List.nil_append] at order
  have uniq : ((xs.filterMap paid).map Stamp.serial).Nodup := by rw [serials run]; exact distinct _ _
  rw [eq,bill]
  have nodup : (xs.filterMap paid).Nodup :=
    List.Pairwise.of_map Stamp.serial (fun _ _ ne eq => ne (congrArg _ eq)) uniq
  refine ⟨nodup,order,rfl,amount,?_⟩
  rw [Accounting.complete_iff]
  refine and_congr_right fun _ => ⟨fun h p hp => h (charge p) (List.mem_map_of_mem hp),?_⟩
  intro h c hc
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hc
  exact h p hp

@[coder_level 3] theorem no_repost (ok : Valid cap s)
    (run : Run cap s xs t) (k : Stamp) (posted : k ∈ xs.filterMap paid) (p : Packet) :
    perform cap t (.callback k p) = (.refuse,t) := by
  obtain ⟨_,legal,eq,_⟩ := history ok run
  have mem := List.mem_map_of_mem (f := Stamp.serial) posted
  rw [serials run,List.mem_range'] at mem
  have count := (Exchanges.history cap _ _ ok.1 legal).2.2.2.2.2.2
  have different : k ≠ stamp t := by
    intro same
    obtain ⟨i,lt,high⟩ := mem
    rw [same,stamp,eq] at high
    simp only at high
    omega
  simp [perform,different]

@[coder_level 3] theorem stopped (run : Run cap s xs t)
    (start : s.data.goal.status = .active ∨ s.phase = .closed)
    (off : t.data.goal.status ≠ .active) : t.phase = .closed := by
  induction run with
  | nil => exact start.resolve_left off
  | @cons s e u xs t step _ ih =>
    apply ih _ off
    obtain ⟨a,f⟩ := e
    change perform cap s a = (f,u) at step
    cases a with
    | ask b =>
      simp only [perform] at step
      split at step
      · rename_i h; obtain ⟨rfl,rfl⟩ := Prod.mk.inj step
        exact .inl (((decision _ _ _).mp h).2.2.1)
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj step; exact start
    | callback tag p =>
      simp only [perform] at step
      split at step
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj step
        simp [record]; grind
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj step; exact start
    | stop =>
      simp only [perform] at step
      split at step
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj step; exact .inr rfl
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj step; exact start

end Coder.System.Physical
