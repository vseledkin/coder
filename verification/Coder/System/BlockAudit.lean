import Coder.System.Lifecycle
import Coder.System.GoalBatch

/-! Accepted logical goal turns in the current run. A block is a status
change, not a proof that the preceding replies had the same obstacle. -/
namespace Coder.System.BlockAudit
open Lifecycle

variable {P : Type} (d : Decode P) {owner : Nat} {s : State}

-- Subtract the one outstanding dispatch, if any. This number is related
-- below to the independent accepted-reply projection, not assumed equal.
@[coder_level 0] def count (s : State) := s.issued - s.pending.toNat
@[coder_level 0] def turn (r : Reply P) := r.key.turn

@[coder_level 1] theorem command_count (s : State) (cmd : Command) (x : Checks)
    (same : (command s cmd x).2.run = s.run) : count (command s cmd x).2 = count s := by
  have off : (command s cmd x).1 ≠ .started := by
    intro h
    have inc : (command s cmd x).2.run = s.run + (decide ((command s cmd x).1 = .started)).toNat := (versions s cmd x).1
    rw [same,h] at inc; simp at inc
  cases cmd <;> simp [command,store,launch,inFlight] at off ⊢ <;> unfold count <;> grind

@[coder_level 2] theorem increment (ok : Valid owner s) (a : Event P)
    (same : (next d s a).run = s.run) :
    count (next d s a) = count s + (accepted s a).length ∧
    ∀ r ∈ accepted s a, r.key.run = s.run ∧ turn r = count s + 1 := by
  cases a with
  | command cmd x => exact ⟨command_count s cmd x same,by simp [accepted]⟩
  | stop | reopen => simp [next,apply,park,count,accepted]; split <;> rfl
  | dispatch allow =>
    cases pending : s.pending <;> cases h : s.goal <;>
      simp [next,apply,send,pending,h,count,accepted] <;> split <;> simp [pending]
  | reply r =>
    by_cases hit : s.pending ∧ r.key = key s
    · have issued := (ok.2.1 hit.1).2
      simp [next,apply,receive,accepted,hit.1,hit.2,count,key,turn]; omega
    · simp [next,apply,receive,accepted,hit]

@[coder_level 2] theorem current (ok : Valid owner s) (xs : List (Event P))
    (same : (run d s xs).run = s.run) :
    let rs := replies d s xs
    count (run d s xs) = count s + rs.length ∧
    rs.map turn = List.range' (count s + 1) rs.length ∧
    ∀ r ∈ rs, r.key.run = s.run := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,rfl,by simp [replies]⟩
  | cons a xs ih =>
    let t := next d s a
    have good : Valid owner t := (preserve d ok a).1
    have up : s.run ≤ t.run := (preserve d ok a).2.1.2.2.1
    have more := (history d good xs).2.2.2.1
    change (run d t xs).run = s.run at same
    have eq : t.run = s.run := by omega
    obtain ⟨num,serial,keys⟩ := ih good (by omega)
    obtain ⟨diff,first⟩ := increment d ok a eq
    change count t = _ at diff
    change count (run d t xs) = count s + (accepted s a ++ replies d t xs).length ∧
      (accepted s a ++ replies d t xs).map turn = List.range' (count s + 1)
        (accepted s a ++ replies d t xs).length ∧
      ∀ r ∈ accepted s a ++ replies d t xs, r.key.run = s.run
    refine ⟨by rw [List.length_append]; omega,?_,?_⟩
    · have small : (accepted s a).length ≤ 1 := by
        cases a <;> simp [accepted] <;> split <;> simp
      cases head : accepted s a with
      | nil => simp [head] at diff; simpa [diff] using serial
      | cons r rest =>
        rw [head,List.length_cons] at small
        have empty : rest = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst rest
        have n := (first r (by simp [head])).2
        simp [head] at diff
        simp [serial,n,diff,List.range'_succ]
    · intro r mem
      rcases List.mem_append.mp mem with here | later
      · exact (first r here).1
      · exact (keys r later).trans eq

-- A strict increase in nonce implies an actual successful command in
-- the history. Choose the last one, not merely the last proposal.
@[coder_level 2] theorem last_start (ok : Valid owner s) (xs : List (Event P))
    (bumped : s.run < (run d s xs).run) :
    ∃ before cmd checks after,
      xs = before ++ .command cmd checks :: after ∧
      let inState := run d s before
      let fresh := (command inState cmd checks).2
      Explicit (Event.command (P := P) cmd checks) ∧
      (command inState cmd checks).1 = .started ∧ fresh.run = (run d s xs).run ∧
      run d fresh after = run d s xs := by
  induction xs generalizing s with
  | nil => exact False.elim (Nat.lt_irrefl _ bumped)
  | cons a xs ih =>
    let t := next d s a
    have good : Valid owner t := (preserve d ok a).1
    have more := (history d good xs).2.2.2.1
    change s.run < (run d t xs).run at bumped
    rcases Nat.eq_or_lt_of_le more with eq | lt
    · have changeRun : t.run ≠ s.run := by omega
      obtain ⟨explicit,started⟩ := (preserve d ok a).2.2.1 changeRun
      cases a with
      | command cmd checks => exact ⟨[],cmd,checks,xs,rfl,explicit,started,eq,rfl⟩
      | _ => cases explicit
    · obtain ⟨pre,cmd,x,tail,eq,rest⟩ := ih good lt
      exact ⟨a :: pre,cmd,x,tail,by simp [eq],rest⟩

@[coder_level 1] theorem fresh_command (s : State) (cmd : Command) (x : Checks)
    (hit : (command s cmd x).1 = .started) :
    (command s cmd x).2.run = s.run + 1 ∧ count (command s cmd x).2 = 0 := by
  have inc : (command s cmd x).2.run = s.run + (decide ((command s cmd x).1 = .started)).toNat :=
    (versions s cmd x).1
  have first : active (command s cmd x).2 ∧ (command s cmd x).2.pending = false ∧
      (command s cmd x).2.issued = 0 := (versions s cmd x).2.2 hit
  simp [count,inc,hit,first.2.2]

-- In particular, pending turn n+1 has exactly n *accepted* predecessors
-- since the launch. No assumption on histories before the launch.
@[coder_level 2] theorem since_start (ok : Valid owner s) {cmd x}
    (launched : (command s cmd x).1 = .started) (xs : List (Event P))
    (same : (run d (command s cmd x).2 xs).run = (command s cmd x).2.run)
    (r : Reply P) (hit : (receive d (run d (command s cmd x).2 xs) r).1 = .settled) :
    let rs := replies d (command s cmd x).2 xs
    r.key.turn = rs.length + 1 ∧ rs.map turn = List.range' 1 rs.length ∧
    (∀ prev ∈ rs, prev.key.run = r.key.run ∧ prev.key.owner = r.key.owner) ∧
    ((rs ++ [r]).map Reply.key).Nodup := by
  intro rs
  have fresh : Valid owner (command s cmd x).2 := (commands (P := P) ok cmd x).1
  obtain ⟨num,order,all⟩ := current d fresh xs same
  have zero := (fresh_command s cmd x launched).2
  rw [zero,Nat.zero_add] at num
  rw [zero] at order
  have good := (history d fresh xs).1
  obtain ⟨pending,keyEq⟩ := (decision d _ _).1.mp hit
  have pos := (good.2.1 pending).2
  have turnEq := congrArg Key.turn keyEq
  change r.key.turn = (run d (command s cmd x).2 xs).issued at turnEq
  refine ⟨?_,order,?_,?_⟩
  · unfold count at num
    rw [pending] at num
    change (run d (command s cmd x).2 xs).issued - 1 = rs.length at num
    omega
  · intro prev mem
    rw [keyEq]
    exact ⟨(all prev mem).trans same.symm,(owned d fresh xs prev mem).trans good.1.symm⟩
  · have nd := unique d fresh (xs ++ [.reply r])
    rw [at_position d _ xs [] r hit] at nd
    exact nd

@[coder_level 1] def Blocks (s : State) (r : Reply P) : Prop :=
  (receive d s r).1 = .settled ∧ ∃ g, (receive d s r).2.goal = some g ∧ g.status = .blocked

@[coder_level 2] theorem threshold (ok : Valid owner s) {r : Reply P} (hit : Blocks d s r) :
    active s ∧ d.update r.payload = .blocked ∧ 3 ≤ r.key.turn := by
  obtain ⟨yes,g,goal,blocked⟩ := hit
  obtain ⟨old,prior,on,_,bound,eq,_⟩ := match_key d ok r yes
  rw [eq] at goal
  have equal := Option.some.inj goal
  rw [← equal] at blocked
  obtain ⟨request,minTurn,_⟩ := (block_iff old _ _ on).mp blocked
  exact ⟨by simp [active,prior,on],request,by rw [bound]; exact minTurn⟩

@[coder_level 2] theorem no_early (ok : Valid owner s) {cmd x}
    (launched : (command s cmd x).1 = .started) (xs : List (Event P))
    (same : (run d (command s cmd x).2 xs).run = (command s cmd x).2.run)
    (few : (replies d (command s cmd x).2 xs).length < 2) (r : Reply P) :
    ¬ Blocks d (run d (command s cmd x).2 xs) r := by
  intro hit
  have fresh : Valid owner (command s cmd x).2 := (commands (P := P) ok cmd x).1
  have minTurn := (threshold d (history d fresh xs).1 hit).2.2
  rw [(since_start d ok launched xs same r hit.1).1] at minTurn
  omega

-- The suffix starts immediately after the last successful command. Exactly
-- these payloads, in order, preceded the blocking reply in its own run.
@[coder_invariant, coder_level 2] def Evidence (owner : Nat) (r : Reply P) (rs : List (Reply P)) : Prop :=
  3 ≤ r.key.turn ∧ r.key.turn = rs.length + 1 ∧
  rs.map turn = List.range' 1 rs.length ∧ ((rs ++ [r]).map Reply.key).Nodup ∧
  ∃ a b rest, rs = a :: b :: rest ∧ a.key.turn = 1 ∧ b.key.turn = 2 ∧
    a.key ≠ b.key ∧ a.key ≠ r.key ∧ b.key ≠ r.key ∧
    ∀ p ∈ rs, p.key.run = r.key.run ∧ p.key.owner = owner

@[coder_level 2] theorem evidence (ok : Valid owner s) {cmd x}
    (launched : (command s cmd x).1 = .started) (xs : List (Event P))
    (same : (run d (command s cmd x).2 xs).run = (command s cmd x).2.run)
    {r : Reply P} (hit : Blocks d (run d (command s cmd x).2 xs) r) :
    Evidence owner r (replies d (command s cmd x).2 xs) := by
  have fresh : Valid owner (command s cmd x).2 := (commands (P := P) ok cmd x).1
  have minTurn := (threshold d (history d fresh xs).1 hit).2.2
  obtain ⟨n,order,all,unique⟩ := since_start d ok launched xs same r hit.1
  refine ⟨minTurn,n,order,unique,?_⟩
  have everyone : ∀ p ∈ replies d (command s cmd x).2 xs, p.key.run = r.key.run ∧ p.key.owner = owner :=
    fun p mem => ⟨(all p mem).1,owned d fresh xs p mem⟩
  generalize replies d (command s cmd x).2 xs = rs at *
  match rs with
  | [] | [_] => simp at n; omega
  | a :: b :: rest =>
    simp [List.range'_succ,turn] at order
    exact ⟨a,b,rest,rfl,order.1,order.2.1,by grind,by grind,by grind,everyone⟩

@[coder_level 2] theorem run_bound (ok : Valid owner s) (xs : List (Event P)) :
    ∀ p ∈ replies d s xs, p.key.run ≤ (run d s xs).run := by
  induction xs generalizing s with
  | nil => simp [replies]
  | cons a xs ih =>
    have good := (preserve d ok a).1
    intro p mem
    rw [replies] at mem
    rcases List.mem_append.mp mem with head | tail
    · have up := (history d ok (a :: xs)).2.2.2.1
      obtain ⟨rfl,hit⟩ := (accepted_iff d s a p).mp head
      rw [((decision d s p).1.mp hit).2]; exact up
    · exact ih good p tail

-- Use any prefix ending immediately before the reply; later events are
-- irrelevant. The accepted list is partitioned at the actual successful
-- launch, not by filtering out inconvenient turns after the fact.
@[coder_level 2] theorem causal (owner : Nat) (xs : List (Event P)) (r : Reply P)
    (hit : Blocks d (run d {owner := owner} xs) r) :
    r.key.owner = owner ∧ d.update r.payload = .blocked ∧
    ∃ before cmd checks after,
      xs = before ++ .command cmd checks :: after ∧
      let seed : State := {owner := owner}
      let prior := run d seed before
      let start := (command prior cmd checks).2
      Explicit (Event.command (P := P) cmd checks) ∧ (command prior cmd checks).1 = .started ∧
      start.run = r.key.run ∧ run d start after = run d seed xs ∧
      (∀ a ∈ replies d seed before, a.key.run < r.key.run) ∧
      replies d seed xs = replies d seed before ++ replies d start after ∧
      Evidence owner r (replies d start after) := by
  let seed : State := {owner := owner}
  let t := run d seed xs
  have ok : Valid owner seed := initial owner
  have valid : Valid owner t := (history d ok xs).1
  obtain ⟨g,goal,on,_,bound,_,_⟩ := match_key d valid r hit.1
  have positive : seed.run < t.run := ((valid.2.2 g goal).2 on).1
  obtain ⟨pre,cmd,x,tail,eq,explicit,launched,same,endEq⟩ := last_start d ok xs positive
  have k : r.key.run = t.run := by rw [bound]
  refine ⟨by rw [bound],(threshold d valid hit).2.1,pre,cmd,x,tail,eq,explicit,launched,
    same.trans k.symm,endEq,?_,?_,?_⟩
  · intro a mem
    have le := run_bound d ok pre a mem
    rw [k,← same,(fresh_command _ _ _ launched).1]; exact Nat.lt_succ_of_le le
  · rw [eq,(append d seed pre _).2]; rfl
  · exact evidence d (history d ok pre).1 launched tail (endEq ▸ same.symm) (by rw [endEq]; exact hit)

@[coder_level 1] theorem stale_count (s : State) (r : Reply P)
    (stale : (receive d s r).1 = .stale) :
    next d s (.reply r) = s ∧ count (next d s (.reply r)) = count s ∧
    replies d s [.reply r] = [] := by
  have invalid : ¬ (s.pending ∧ r.key = key s) := by
    intro h; have same := (decision d s r).1.mpr h; rw [stale] at same; cases same
  obtain ⟨eq,none⟩ := Lifecycle.stale d s r invalid
  simp [replies,none,next,apply,eq]

@[coder_level 2] theorem duplicate (ok : Valid owner s) (r : Reply P)
    (hit : (receive d s r).1 = .settled) (xs : List (Event P)) (other : P) :
    let t := run d (receive d s r).2 xs
    let a := Event.reply (P := P) ⟨r.key,other⟩
    next d t a = t ∧ count (next d t a) = count t ∧ accepted t a = [] := by
  intro t a
  obtain ⟨eq,denied⟩ := no_duplicate d ok r hit xs other
  have stutter : next d t a = t := congrArg Prod.snd eq
  exact ⟨stutter,congrArg count stutter,denied⟩

@[coder_level 2] theorem budget_wins (ok : Valid owner s) (r : Reply P)
    (yes : (receive d s r).1 = .settled) (g : Goal.State) (goal : s.goal = some g)
    (n cap : Nat) (amount : d.amount r.payload = some n) (limit : g.budget = some cap)
    (exactly : g.used + n = cap) :
    (receive d s r).2.goal.map Goal.State.status = some .budgetLimited ∧
    ¬ Blocks d s r ∧ count (next d s (.reply r)) = count s + 1 := by
  obtain ⟨old,prior,live,pending,_,eq,_⟩ := match_key d ok r yes
  rw [goal] at prior
  cases prior
  have stop := exact_budget g cap n (d.update r.payload) live limit exactly
  have pos := (ok.2.1 pending).2
  refine ⟨by simp [eq,amount,stop],?_,?_⟩
  · rintro ⟨_,u,h,blocked⟩
    rw [eq,amount] at h
    rw [← Option.some.inj h,stop] at blocked; cases blocked
  · simp [next,apply,eq,count,pending]; omega

-- An arbitrary number of rejected tool calls in one batch cannot bootstrap
-- a third turn. The goal was supplied to the whole batch, not to each tool
-- with a newly incremented number.
@[coder_level 2] theorem early_batch (g : Goal.State) (amount : Option Nat) (grant : Bool)
    (early : g.turn < 3) (n : Nat) :
    let calls := List.replicate n (GoalBatch.Call.update .blocked)
    let batch := GoalBatch.run g amount grant {} calls
    batch.request = .progress ∧ batch.rejected = n ∧
    (GoalBatch.preview g amount batch).turn = g.turn := by
  have loop (b : GoalBatch.Batch) (ready : b.request = .progress) :
      GoalBatch.run g amount grant b (List.replicate n (.update .blocked)) =
      {b with rejected := b.rejected + n} := by
    induction n generalizing b with
    | zero => simp [GoalBatch.run]
    | succ n ih =>
      have step : GoalBatch.perform g amount grant b (.update .blocked) =
          {b with rejected := b.rejected + 1} := by
        simp [GoalBatch.perform,ready,GoalBatch.accepts,Nat.not_le_of_lt early]
      rw [List.replicate_succ,GoalBatch.run,List.foldl_cons,step]
      rw [← GoalBatch.run,ih {b with rejected := b.rejected + 1} ready]
      simp [Nat.add_assoc,Nat.add_comm 1]
  intro calls batch
  unfold batch calls
  rw [loop {} rfl]
  simp [GoalBatch.preview,Goal.settle]; split <;> rfl

-- If a normalized Lifecycle payload carries precisely the batch request,
-- the accepted settlement is the imported preview, independent of how
-- many reads, shell calls or rejected updates occurred in that batch.
@[coder_level 3] theorem batch_bridge (s : State) (g : Goal.State) (goal : s.goal = some g)
    (r : Reply P) (yes : (receive d s r).1 = .settled) (grant : Bool) (calls : List GoalBatch.Call)
    (decoded : d.update r.payload = (GoalBatch.run g (d.amount r.payload) grant {} calls).request) :
    (receive d s r).2.goal = some (GoalBatch.preview g (d.amount r.payload)
      (GoalBatch.run g (d.amount r.payload) grant {} calls)) ∧ accepted s (.reply r) = [r] := by
  have matchKey := (decision d s r).1.mp yes
  exact ⟨by simp [receive,matchKey.1,matchKey.2,goal,decoded,GoalBatch.preview],
    (decision d s r).2.mpr yes⟩

-- Recover the actual event positions. The two logical predecessors are
-- not merely two numbers in a summary: each is a successful receive at
-- the state computed by its own prefix.
@[coder_level 2] theorem first_event (s : State) (xs : List (Event P)) {a : Reply P} {rs}
    (head : replies d s xs = a :: rs) :
    ∃ pre tail, xs = pre ++ .reply a :: tail ∧ replies d s pre = [] ∧
      (receive d (run d s pre) a).1 = .settled ∧
      replies d (receive d (run d s pre) a).2 tail = rs := by
  induction xs generalizing s with
  | nil => cases head
  | cons e xs ih =>
    rw [replies] at head
    cases h : accepted s e with
    | nil =>
      rw [h,List.nil_append] at head
      obtain ⟨pre,tail,eq,empty,yes,rest⟩ := ih _ head
      exact ⟨e :: pre,tail,by rw [eq]; rfl,by rw [replies,h,empty]; rfl,yes,rest⟩
    | cons p ps =>
      obtain ⟨rfl,hit⟩ := (accepted_iff d s e p).mp (by rw [h]; exact List.mem_cons_self)
      have one := (decision d s p).2.mpr hit
      rw [one,List.singleton_append] at head
      obtain ⟨rfl,eq⟩ := List.cons.inj head
      exact ⟨[],xs,rfl,rfl,hit,eq⟩

@[coder_level 2] theorem positions {r : Reply P} {xs : List (Event P)}
    (audit : Evidence owner r (replies d s xs)) :
    ∃ pre a mid b tail, xs = pre ++ .reply a :: (mid ++ .reply b :: tail) ∧
      a.key.run = r.key.run ∧ b.key.run = r.key.run ∧ a.key.turn = 1 ∧ b.key.turn = 2 ∧
      a.key ≠ b.key ∧ (receive d (run d s pre) a).1 = .settled ∧
      (receive d (run d (receive d (run d s pre) a).2 mid) b).1 = .settled := by
  obtain ⟨a,b,rest,eq,one,two,ne,_,_,every⟩ := audit.2.2.2.2
  obtain ⟨pre,more,first,_,yes,next⟩ := first_event d _ _ eq
  obtain ⟨mid,tail,second,_,ok,_⟩ := first_event d _ _ next
  exact ⟨pre,a,mid,b,tail,by rw [first,second],(every a (by simp [eq])).1,
    (every b (by simp [eq])).1,one,two,ne,yes,ok⟩

-- Even if the suffix itself contains a later launch, two prior replies
-- in a previous run cannot compensate for a short new one.
@[coder_level 2] theorem fresh_window (ok : Valid owner s) {cmd x}
    (launched : (command s cmd x).1 = .started) (xs : List (Event P))
    (few : (replies d (command s cmd x).2 xs).length < 2) (r : Reply P) :
    ¬ Blocks d (run d (command s cmd x).2 xs) r := by
  let start := (command s cmd x).2
  have valid : Valid owner start := (commands (P := P) ok cmd x).1
  rcases Nat.eq_or_lt_of_le (history d valid xs).2.2.2.1 with eq | lt
  · exact no_early d ok launched xs eq.symm few r
  obtain ⟨pre,c,y,tail,eq,_,newest,same,final⟩ := last_start d valid xs lt
  have short : (replies d (command (run d start pre) c y).2 tail).length < 2 := by
    change (replies d start xs).length < 2 at few
    rw [eq,(append d start pre _).2,replies] at few
    simp only [accepted,List.nil_append,List.length_append] at few
    exact Nat.lt_of_le_of_lt (Nat.le_add_left ..) few
  rw [← final]
  exact no_early d (history d valid pre).1 newest tail (by rw [final,same]) short r

@[coder_level 2] theorem arbitrary_batch (g : Goal.State) (amount : Option Nat) (grant : Bool)
    (calls : List GoalBatch.Call) (early : g.turn < 3) :
    (GoalBatch.run g amount grant {} calls).request ≠ .blocked := by
  suffices h : ∀ b : GoalBatch.Batch, b.request ≠ .blocked →
      (GoalBatch.run g amount grant b calls).request ≠ .blocked from h {} (by decide)
  induction calls with
  | nil => exact fun _ h => h
  | cons a xs ih =>
    intro b good
    apply ih (GoalBatch.perform g amount grant b a)
    cases a with
    | update u => cases u <;> simp [GoalBatch.perform,GoalBatch.accepts,Nat.not_le_of_lt early] <;> grind
    | _ => simp [GoalBatch.perform] <;> grind

namespace Demo

-- Labels model different reported subjects of progress; there is no
-- check of semantic obstacle identity in the status-only API.
@[coder_level 0] structure Data where
  subject : Nat
  amount : Nat
  update : Goal.Update
  deriving DecidableEq

@[coder_level 1] def decode : Decode Data := ⟨fun p => some p.amount,Data.update⟩
@[coder_level 1] def seed : State := {owner := 17}
@[coder_level 0] def one : Reply Data := ⟨⟨17,1,1,1⟩,⟨11,1,.progress⟩⟩
@[coder_level 0] def two : Reply Data := ⟨⟨17,1,1,2⟩,⟨22,2,.progress⟩⟩
@[coder_level 0] def three : Reply Data := ⟨⟨17,1,1,3⟩,⟨33,3,.blocked⟩⟩
@[coder_level 1] def trace (cap : Nat) : List (Event Data) :=
  [.command (.replace ⟨1,4⟩ (some cap) .plain) {},.dispatch true,.reply one,
   .dispatch true,.reply one,.reply two,.dispatch true]
@[coder_level 2] def atThird (cap : Nat) := run decode seed (trace cap)
@[coder_level 1] def resumeEvents := trace 10 ++ [.reply three,.command .resume {},.dispatch true,.reply three]
@[coder_level 2] def resumed := run decode seed resumeEvents
@[coder_level 0] def newTurn : Reply Data := ⟨⟨17,1,2,1⟩,three.payload⟩

@[coder_level 2] theorem distinct_progress :
    Reachable (machine decode 17) (atThird 10) ∧ replies decode seed (trace 10) = [one,two] ∧
    one.payload.subject ≠ two.payload.subject ∧ one.payload.update = .progress ∧
    two.payload.update = .progress ∧ Blocks decode (atThird 10) three ∧
    (receive decode (atThird 10) three).2.goal = some ⟨1,.blocked,some 10,6,3⟩ ∧
    (receive decode (atThird 6) three).2.goal = some ⟨1,.budgetLimited,some 6,6,3⟩ := by
  exact ⟨reachable decode 17 (trace 10),rfl,by decide,rfl,rfl,⟨rfl,_,rfl,rfl⟩,rfl,rfl⟩

@[coder_level 2] theorem reset :
    Reachable (machine decode 17) resumed ∧ replies decode seed resumeEvents = [one,two,three] ∧
    (receive decode resumed three).1 = .stale ∧ count resumed = 0 ∧
    (receive decode resumed newTurn).1 = .settled ∧
    (receive decode resumed newTurn).2.goal = some ⟨1,.active,some 10,9,1⟩ := by
  exact ⟨reachable decode 17 resumeEvents,rfl,rfl,rfl,rfl,rfl⟩

-- The pure command model permits a serialized non-complete edit while
-- active between requests. It bumps revision, not the run. The history
-- result must not be silently strengthened to same revision throughout.
@[coder_level 2] theorem changed_revision :
    let xs : List (Event Data) := [.command (.replace ⟨1,4⟩ (some 10) .plain) {},
      .dispatch true,.reply one,.dispatch true,.reply two,
      .command (.edit (some ⟨2,4⟩)) {},.dispatch true]
    let t := run decode seed xs
    let changed := {three with key := {three.key with revision := 2}}
    Reachable (machine decode 17) t ∧ replies decode seed xs = [one,two] ∧
    one.key.run = changed.key.run ∧ one.key.revision ≠ changed.key.revision ∧
    (receive decode t three).1 = .stale ∧ Blocks decode t changed := by
  intro xs t changed
  exact ⟨reachable decode 17 xs,rfl,rfl,(by decide : (1 : Nat) ≠ 2),rfl,⟨rfl,_,rfl,rfl⟩⟩

end Demo
end Coder.System.BlockAudit
