import Coder.System.Lifetime
import Coder.System.Lifecycle

/-! The serialized goal machine receives the live spending decision at
both launch and dispatch. Retirement transfers the current goal's units
to a ghost partition; the complete session bill never changes owner. -/
namespace Coder.System.AccountedGoal
open Lifecycle

@[coder_level 0] def decode : Decode Session.Receipt := ⟨Session.Receipt.amount,Session.Receipt.update⟩
@[coder_level 1] structure Joint where
  localState : State
  meter : Lifetime.Meter := {}

@[coder_invariant, coder_level 3] def Valid (owner : Nat) (s : Joint) :=
  Lifecycle.Valid owner s.localState ∧ Lifetime.Balanced s.meter (used s.localState)

@[coder_level 1] def allowed (m : Lifetime.Meter) (cap : Option Nat) :=
  decide (Spending.policy cap (Accounting.publish m.bill.priced (m.bill.cost + m.bill.extra)) = .allow)

@[coder_level 1] structure Proposal where
  cap : Option Nat
  event : Event Session.Receipt

@[coder_level 3] def authorize (m : Lifetime.Meter) (a : Proposal) : Event Session.Receipt :=
  match a.event with
  | .command cmd x => .command cmd {x with admission := x.admission && allowed m a.cap}
  | .dispatch ok => .dispatch (ok && allowed m a.cap)
  | e => e

@[coder_level 3] def impact (s : State) (a : Event Session.Receipt) : Lifetime.Change :=
  match a with
  | .command .clear _ => if (apply decode s a).1 = .saved then .retire else .keep
  | .command (.replace ..) _ => if (apply decode s a).1 = .started then .retire else .keep
  | .reply r => if s.pending ∧ r.key = key s then .goal r.payload else .keep
  | _ => .keep

@[coder_level 3] theorem local_use (owner : Nat) (s : State) (a : Event Session.Receipt)
    (ok : Lifecycle.Valid owner s) :
    used (next decode s a) = Lifetime.current (used s) (impact s a) := by
  cases a with
  | command cmd x =>
    cases cmd with
    | inspect => simp [next,apply,command,inFlight,impact,Lifetime.current]
    | clear => simp only [next,apply,impact,command,inFlight,store]; split <;> simp [used,Lifetime.current] <;> split <;> rfl
    | replace t b ans =>
      simp only [next,apply,impact,command,inFlight,launch]
      split <;> simp [used,Lifetime.current] <;> grind
    | pause | resume | edit _ =>
      cases h : s.goal <;> simp only [next,apply,impact,command,inFlight,h,launch,store]
      all_goals repeat first | split | rfl | simp [used,Lifetime.current,h]
  | dispatch b =>
    cases h : s.goal <;> simp only [next,apply,impact,send,h]
    all_goals repeat first | split | rfl | simp [used,Lifetime.current,h]
  | reply r =>
    simp only [next,apply,receive,impact]
    split
    · rename_i h
      have live := (ok.2.1 h.1).1
      cases eq : s.goal with
      | none => simp [active,eq] at live
      | some g =>
        simp [active,eq] at live
        simpa [used,eq,decode] using Lifetime.active g r.payload live
    · rfl
  | stop b | reopen =>
    cases h : s.goal <;> simp only [next,apply,impact,park,h,Option.map_some,Option.map_none]
    all_goals repeat first | split | rfl | simp [used,Lifetime.current,h,Goal.reopen]

@[coder_level 3] def result (s : Joint) (a : Proposal) :=
  (apply decode s.localState (authorize s.meter a)).1

@[coder_level 3] def advance (s : Joint) (a : Proposal) : Joint :=
  let e := authorize s.meter a
  ⟨next decode s.localState e,Lifetime.step s.meter (used s.localState) (impact s.localState e)⟩

@[coder_level 1] def start (i : Nat) : Joint := {localState := {owner := i}}

variable {i : Nat} {s : Joint}

@[coder_level 3] theorem initial (i : Nat) : Valid i (start i) :=
  ⟨Lifecycle.initial i,Lifetime.initial⟩

@[coder_level 3] theorem preserve (ok : Valid i s) (a : Proposal) : Valid i (advance s a) := by
  refine ⟨(Lifecycle.preserve decode ok.1 _).1,?_⟩
  simp only [advance,local_use i _ _ ok.1]
  exact Lifetime.preserve _ _ _ ok.2

@[coder_level 3] theorem admission (s : Joint) (a : Proposal)
    (hit : result s a = .started ∨ result s a = .sent) : allowed s.meter a.cap = true := by
  obtain ⟨cap,e⟩ := a
  cases e with
  | command cmd x =>
    simp only [result,authorize,apply] at hit
    rcases hit with hit | sent
    · have pass := (start_authority _ _ _ hit).2.1
      simp [Checks.pass] at pass
      exact pass.2.2
    · cases cmd <;> simp [command,inFlight,launch,store] at sent <;> grind
  | dispatch pass =>
    simp only [result,authorize,apply] at hit
    rcases hit with bad | hit
    · simp [send] at bad; grind
    · exact (Bool.and_eq_true _ _ |>.mp (issued_key _ _ hit).1).2
  | reply r => simp [result,authorize,apply,receive] at hit; grind
  | stop _ | reopen => simp [result,authorize,apply,park] at hit; grind

@[coder_level 3] def system (i : Nat) : Machine Joint (Proposal × Verdict) where
  init s := s = start i
  valid := Valid i
  step s a t := result s a.1 = a.2 ∧ t = advance s a.1
  permitted s a := Allowed s.localState (authorize s.meter a.1) a.2 ∧
    (a.2 = .started ∨ a.2 = .sent → allowed s.meter a.1.cap)

@[coder_level 3] theorem safe (i : Nat) : Safe (system i) := by
  constructor
  · rintro _ rfl; exact initial i
  · rintro s ⟨a,v⟩ t ok h
    change result s a = v ∧ t = advance s a at h
    obtain ⟨rfl,rfl⟩ := h
    change Valid i s at ok
    exact ⟨⟨Lifecycle.authorization decode ok.1 _,admission s a⟩,preserve ok a⟩

-- Feed each subsystem its actual ordered input, not a history reconstructed
-- from the final goal, which can have been cleared or replaced.
@[coder_level 3] def events (s : Joint) : List Proposal → List (Event Session.Receipt)
  | [] => []
  | a :: xs => authorize s.meter a :: events (advance s a) xs

@[coder_level 3] def changes (s : Joint) : List Proposal → List Lifetime.Change
  | [] => []
  | a :: xs => impact s.localState (authorize s.meter a) :: changes (advance s a) xs

@[coder_level 3] theorem project (ok : Valid i s) (xs : List Proposal) :
    let t := xs.foldl advance s
    t.localState = run decode s.localState (events s xs) ∧
    (t.meter,used t.localState) = (changes s xs).foldl Lifetime.advance (s.meter,used s.localState) := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons a xs ih =>
    obtain ⟨left,right⟩ := ih (preserve ok a)
    refine ⟨left,right.trans ?_⟩
    simp only [advance,changes,List.foldl_cons,Lifetime.advance,local_use i _ _ ok.1]

@[coder_level 3] theorem debit (s : State) (a : Event Session.Receipt) :
    (Lifetime.observation (impact s a)).toList =
      (accepted s a).map (fun r => r.payload.call) := by
  cases a with
  | reply r => simp only [accepted,impact]; split <;> rfl
  | command c x => cases c <;> simp only [accepted,impact] <;> first | rfl | split <;> rfl
  | _ => rfl

@[coder_level 3] theorem match_debits (s : Joint) (xs : List Proposal) :
    (changes s xs).filterMap Lifetime.observation =
      (replies decode s.localState (events s xs)).map (fun r => r.payload.call) := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    simp only [changes,events,replies,List.map_append,← debit]
    rw [List.filterMap_cons,ih]
    cases Lifetime.observation (impact s.localState (authorize s.meter a)) <;> rfl

@[coder_level 3] theorem history (ok : Valid i s) (xs : List Proposal) :
    let t := xs.foldl advance s
    let rs := replies decode s.localState (events s xs)
    Valid i t ∧ Advances s.localState t.localState ∧ (rs.map Reply.key).Nodup ∧
    (∀ r ∈ rs, r.key.owner = i) ∧
    t.meter.bill = (rs.map fun r => r.payload.call).foldl Accounting.record s.meter.bill ∧
    s.meter.retired ≤ t.meter.retired ∧
    s.meter.bill.cost + s.meter.bill.extra ≤ t.meter.bill.cost + t.meter.bill.extra := by
  obtain ⟨left,right⟩ := project ok xs
  have loc := Lifecycle.history decode ok.1 (events s xs)
  rw [← left] at loc
  have met := Lifetime.history (s.meter,used s.localState) (changes s xs) ok.2
  rw [← right, match_debits] at met
  exact ⟨⟨loc.1,met.1⟩,loc.2,unique decode ok.1 _,owned decode ok.1 _,met.2.1,
    met.2.2.1,met.2.2.2.2⟩

@[coder_level 3] theorem capped (ok : Valid i s) (xs : List Proposal) (a : Proposal)
    (limit : Nat) (cap : a.cap = some limit)
    (closed : s.meter.bill.priced = false ∨ limit ≤ s.meter.bill.cost + s.meter.bill.extra) :
    let t := xs.foldl advance s
    result t a ≠ .started ∧ result t a ≠ .sent := by
  intro t
  obtain ⟨_,_,_,_,ledger,_,floor⟩ := history ok xs
  rw [← not_or]
  intro hit
  have auth := admission t a hit
  simp only [allowed,decide_eq_true_eq,cap,Spending.allowed_iff,Option.mem_def] at auth
  obtain ⟨n,price,lt⟩ := auth limit rfl
  simp [Accounting.publish] at price
  have priced := price.1
  unfold t at priced
  rw [ledger,Accounting.priced_iff] at priced
  rcases closed with lost | full
  · simp [lost] at priced
  · have eq : (xs.foldl advance s).meter.bill.cost + (xs.foldl advance s).meter.bill.extra = n := price.2
    omega

-- Authority for the old turn cannot be recovered by changing the payload,
-- even across a fresh run, a new objective and a later pending call.
@[coder_level 3] theorem stale (ok : Valid i s) (r : Reply Session.Receipt)
    (dead : Retired s.localState r.key) (xs : List Proposal) (cap : Option Nat) :
    let t := xs.foldl advance s
    let a : Proposal := ⟨cap,.reply r⟩
    result t a = .stale ∧ advance t a = t := by
  intro t a
  have gone : Retired t.localState r.key := dead.later (history ok xs).2.1
  have bad : ¬(t.localState.pending ∧ r.key = key t.localState) := by
    rintro ⟨pending,eq⟩
    simp [Retired,eq,key,pending] at gone
  simp [result,a,advance,authorize,next,apply,receive,impact,bad,Lifetime.step]

@[coder_level 3] theorem rejected (s : Joint) (cap : Option Nat) (cmd : Command) (x : Checks)
    (no : result s ⟨cap,.command cmd x⟩ ≠ .started ∧ result s ⟨cap,.command cmd x⟩ ≠ .saved) :
    advance s ⟨cap,.command cmd x⟩ = s := by
  simp only [result,authorize,apply] at no
  have same := failures _ _ _ no
  cases cmd <;> simp [advance,authorize,next,apply,impact,no.1,no.2,same,Lifetime.step]

@[coder_level 3] theorem reachable (i : Nat) (xs : List Proposal) :
    Reachable (system i) (xs.foldl advance (start i)) := by
  suffices ∀ s : Joint, Reachable (system i) s → Reachable (system i) (xs.foldl advance s) from
    this _ (.start rfl)
  induction xs with
  | nil => exact fun _ h => h
  | cons a xs ih =>
    intro s h
    exact ih _ (.next (e := (a,result s a)) h ⟨rfl,rfl⟩)

end Coder.System.AccountedGoal
