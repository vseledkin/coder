import Coder.System.BlockReplay
import Coder.System.ExchangeAudit
import Coder.System.ObjectiveAudit

/-! Lift the per-turn refinement to serialized histories. Local commands may
be refused by the foreground owner. Receipts are grouped by an issued key;
only a matching window can post. The label carries the observed result,
including refusals, and the complete ordered list of physical charges. -/
namespace Coder.System.GoalProtocol
open Lifecycle Exchanges
open AccountedGoal (Joint)

@[coder_level 0] inductive Input where
  | command (c : Command) (x : Checks)
  | dispatch (pass : Bool)
  | stop (limited : Bool)
  | reopen

@[coder_level 0] def Input.event {P : Type} : Input → Event P
  | .command c x => .command c x
  | .dispatch b => .dispatch b
  | .stop b => .stop b
  | .reopen => .reopen

@[coder_level 3] def gate (s : Joint) (cap : Option Nat) : Input → Input
  | .command c x => .command c {x with admission := x.admission && AccountedGoal.allowed s.meter cap}
  | .dispatch b => .dispatch (b && AccountedGoal.allowed s.meter cap)
  | a => a

@[coder_level 0] abbrev Local := Event (Nat × Goal.Update)
@[coder_level 0] structure Label where
  event : Local
  verdict : Verdict
  debits : List Accounting.Call := []

@[coder_level 3] def control (s : Joint) (cap : Option Nat) (a : Input) :=
  let p : AccountedGoal.Proposal := ⟨cap,a.event⟩
  let e : Local := (gate s cap a).event
  if ObjectiveAudit.permits s.localState e then
    (Label.mk e (AccountedGoal.result s p) [],AccountedGoal.advance s p)
  else (Label.mk e .busy [],s)

@[coder_level 3] def close (s : Joint) (g : Goal.State) (xs : List Packet) (last : Packet) :=
  let r := logical s.localState g xs last
  let w := (xs ++ [last]).foldl pay ⟨g,s.meter⟩
  (Label.mk (.reply r) .settled ((xs ++ [last]).map charge),
   Joint.mk (receive decode s.localState r).2 w.meter)

-- The batch constructor records completed, normalized exchanges. A stale
-- notice is a delivery attempt, not another unbilled provider execution.
@[coder_level 3] inductive Step (cap : Option Nat) : Joint → Label → Joint → Prop where
  | localInput (s a) : Step cap s (control s cap a).1 (control s cap a).2
  | stale (s : Joint) (r : Reply (Nat × Goal.Update))
      (miss : ¬(s.localState.pending ∧ r.key = key s.localState)) :
      Step cap s ⟨.reply r,.stale,[]⟩ s
  | settle (s : Joint) (g : Goal.State) (xs : List Packet) (last : Packet)
      (pending : s.localState.pending) (goal : s.localState.goal = some g)
      (known : complete (xs ++ [last])) (legal : Legal cap ⟨g,s.meter⟩ (xs ++ [last])) :
      Step cap s (close s g xs last).1 (close s g xs last).2

@[coder_level 3] theorem local_control (s : Joint) (cap : Option Nat) (a : Input) :
    let p : AccountedGoal.Proposal := ⟨cap,a.event⟩
    apply decode s.localState (gate s cap a).event =
      (AccountedGoal.result s p,(AccountedGoal.advance s p).localState) ∧
    (AccountedGoal.advance s p).meter.bill = s.meter.bill := by
  cases a with
  | command c x =>
    cases c <;> refine ⟨rfl,?_⟩ <;>
      simp only [AccountedGoal.advance,AccountedGoal.authorize,Input.event]
    all_goals simp only [AccountedGoal.impact]
    all_goals first | rfl | split <;> rfl
  | _ => exact ⟨rfl,rfl⟩

variable {cap : Option Nat} {i : Nat} {s t : Joint} {e : Label}

@[coder_level 3] theorem preserve (ok : AccountedGoal.Valid i s) (step : Step cap s e t) :
    AccountedGoal.Valid i t ∧
    ObjectiveAudit.attempt decode s.localState e.event = (e.verdict,t.localState) ∧
    t.meter.bill = e.debits.foldl Accounting.record s.meter.bill := by
  cases step with
  | localInput a =>
    obtain ⟨eq,bill⟩ := local_control s cap a
    cases h : ObjectiveAudit.permits s.localState ((gate s cap a).event : Local) with
    | true =>
      simp only [control,h,↓reduceIte,ObjectiveAudit.attempt,List.foldl_nil]
      exact ⟨AccountedGoal.preserve ok _,eq,bill⟩
    | false => simp [control,h,ObjectiveAudit.attempt,ok]
  | stale r miss =>
    simp [ObjectiveAudit.attempt,ObjectiveAudit.permits,apply,receive,miss,ok]
  | settle g xs last pending goal known legal =>
    obtain ⟨hit,_,_,valid,bill,_⟩ := refine_turn cap s i ok pending g goal xs last known legal
    exact ⟨valid,Prod.ext hit rfl,bill⟩

@[coder_level 3] inductive Steps (cap : Option Nat) : Joint → List Label → Joint → Prop where
  | nil (x : Joint) : Steps cap x [] x
  | cons {a b c l ls} : Step cap a l b → Steps cap b ls c → Steps cap a (l :: ls) c

variable {xs : List Label}

@[coder_level 3] theorem history (ok : AccountedGoal.Valid i s) (path : Steps cap s xs t) :
    AccountedGoal.Valid i t ∧
    ObjectiveAudit.execute decode s.localState (xs.map Label.event) = t.localState ∧
    t.meter.bill = (xs.flatMap Label.debits).foldl Accounting.record s.meter.bill ∧
    ((ObjectiveAudit.credited decode s.localState (xs.map Label.event)).map Reply.key).Nodup := by
  have uniq := unique decode ok.1 (ObjectiveAudit.screen decode s.localState (xs.map Label.event))
  refine ⟨?_,?_,?_,uniq⟩
  all_goals clear uniq
  · induction path with
    | nil => exact ok
    | cons step _ ih => exact ih (preserve ok step).1
  · induction path with
    | nil => rfl
    | cons step _ ih =>
      obtain ⟨valid,h,_⟩ := preserve ok step
      simp only [List.map_cons,ObjectiveAudit.execute,List.foldl_cons,h]
      exact ih valid
  · induction path with
    | nil => rfl
    | cons step _ ih =>
      obtain ⟨valid,_,bill⟩ := preserve ok step
      rw [List.flatMap_cons,List.foldl_append,← bill,ih valid]

@[coder_level 3] theorem admission (step : Step cap s e t)
    (hit : e.verdict = .started ∨ e.verdict = .sent) : AccountedGoal.allowed s.meter cap := by
  cases step with
  | stale => simp at hit
  | settle => simp [close] at hit
  | localInput a =>
    cases h : ObjectiveAudit.permits s.localState ((gate s cap a).event : Local) <;>
      simp [control,h] at hit
    exact AccountedGoal.admission _ _ hit

-- No endpoint-only escape: both projections and ownership apply also at
-- the cut immediately before any recorded refusal or accepted reply.
@[coder_level 1] theorem cut {ys : List Label} (path : Steps cap s (xs ++ ys) t) :
    ∃ m, Steps cap s xs m ∧ Steps cap m ys t := by
  induction xs generalizing s with
  | nil => exact ⟨_,.nil _,path⟩
  | cons a xs ih =>
    cases path with
    | cons h tail =>
      obtain ⟨_,left,right⟩ := ih tail
      exact ⟨_,.cons h left,right⟩

@[coder_level 3] theorem stutter (step : Step cap s e t)
    (no : e.verdict = .busy ∨ e.verdict = .stale) :
    t = s ∧ e.debits = [] := by
  cases step with
  | stale => exact ⟨rfl,rfl⟩
  | settle => simp [close] at no
  | localInput a =>
    by_cases gateOpen : ObjectiveAudit.permits s.localState ((gate s cap a).event : Local)
    case neg => simp [control,gateOpen]
    simp only [control,gateOpen,↓reduceIte] at no ⊢
    cases a with
    | command c x =>
      refine ⟨AccountedGoal.rejected s cap c x ?_,trivial⟩
      simp only [Input.event] at no; grind
    | dispatch b =>
      simp only [AccountedGoal.result,AccountedGoal.authorize,Input.event,apply,send] at no
      have yes : s.localState.pending := by grind
      simp [AccountedGoal.advance,AccountedGoal.authorize,Input.event,next,apply,send,yes,
        AccountedGoal.impact,Lifetime.step]
    | stop _ | reopen =>
      simp only [AccountedGoal.result,AccountedGoal.authorize,Input.event,apply,park] at no
      have yes : s.localState.pending := by grind
      simp [AccountedGoal.advance,AccountedGoal.authorize,Input.event,next,apply,park,yes,
        AccountedGoal.impact,Lifetime.step]

-- Audit a status change, not a repeated observation of a stopped goal.
@[coder_level 4] theorem blocked (path : Steps cap (AccountedGoal.start i) xs s)
    (step : Step cap s e t) (r : Reply (Nat × Goal.Update))
    (input : e.event = .reply r) (posted : e.verdict = .settled)
    (stop : ∃ g, t.localState.goal = some g ∧ g.status = .blocked) :
    ObjectiveAudit.Audit decode i (xs.map Label.event) r ∧
    AccountedGoal.Valid i t ∧
    t.meter.bill = ((xs ++ [e]).flatMap Label.debits).foldl Accounting.record {} ∧
    e.debits ≠ [] := by
  obtain ⟨ok,state,bill,_⟩ := history (AccountedGoal.initial i) path
  obtain ⟨valid,localEq,recorded⟩ := preserve ok step
  rw [input,posted] at localEq
  change receive decode s.localState r = (.settled,t.localState) at localEq
  refine ⟨ObjectiveAudit.audited _ _ _ _ ?_,valid,?_,?_⟩
  · change BlockAudit.Blocks decode (ObjectiveAudit.execute decode (AccountedGoal.start i).localState _) r
    rw [state]; simp only [BlockAudit.Blocks,localEq]; exact ⟨trivial,stop⟩
  · rw [List.flatMap_append,List.foldl_append,recorded,bill,List.flatMap_singleton]
    rfl
  · cases step with
    | stale => contradiction
    | settle => simp [close]
    | localInput a =>
      cases h : ObjectiveAudit.permits s.localState ((gate s cap a).event : Local) <;>
        simp only [control,h,Bool.false_eq_true,↓reduceIte] at input <;> cases a <;> contradiction

namespace Demo
open BlockReplay (attempt text)

@[coder_level 0] def ask : Input := .dispatch true
@[coder_level 0] def launch : Input := .command (.replace ⟨1,19⟩ (some 271) .plain) {}
@[coder_level 0] def edit : Input := .command (.edit (some ⟨2,1⟩)) {}
@[coder_level 0] def g (n used : Nat) : Goal.State := ⟨1,.active,some 271,used,n⟩

@[coder_level 1] def live (turn used : Nat) (pending : Bool) (m : Lifetime.Meter) : Joint :=
  ⟨⟨17,some (g turn used),1,1,turn,pending⟩,m⟩

@[coder_level 1] def held := live 1 0 true {}
@[coder_level 3] def first := close held (g 1 0) [attempt] text
@[coder_level 3] def sent := live 2 54 true first.2.meter
@[coder_level 3] def second := close sent (g 2 54) [attempt] text
@[coder_level 3] def gap := live 2 108 false second.2.meter
@[coder_level 3] def busy := control gap none edit
@[coder_level 3] def third := live 3 108 true gap.meter
@[coder_level 3] def final := close third (g 3 108) [] attempt
@[coder_level 3] def a := control (AccountedGoal.start 17) none launch
@[coder_level 3] def events := [a.1,(control a.2 none ask).1,first.1,(control first.2 none ask).1,
  second.1,busy.1,(control gap none ask).1]

@[coder_level 3] theorem path : Steps none (AccountedGoal.start 17) events third := by
  have both : complete [attempt,text] := by
    intro p hp; simp at hp; rcases hp with rfl | rfl <;> rfl
  have p : Step none held first.1 first.2 :=
    .settle held (g 1 0) [attempt] text rfl rfl both
      ⟨⟨rfl,rfl⟩,fun _ => by simp [BlockReplay.attempt],⟨rfl,rfl⟩,by simp,trivial⟩
  have q : Step none sent second.1 gap :=
    .settle sent (g 2 54) [attempt] text rfl rfl both
      ⟨⟨rfl,rfl⟩,fun _ => by simp [BlockReplay.attempt],⟨rfl,rfl⟩,by simp,trivial⟩
  have x : Step none a.2 (control a.2 none ask).1 held := .localInput a.2 ask
  have y : Step none first.2 (control first.2 none ask).1 sent := .localInput first.2 ask
  have z : Step none gap (control gap none ask).1 third := .localInput gap ask
  have denied : Step none gap busy.1 gap := .localInput gap edit
  exact .cons (.localInput (AccountedGoal.start 17) launch) (.cons x (.cons p (.cons y
    (.cons q (.cons denied (.cons z (.nil third)))))))

@[coder_level 4] theorem witness :
    let r := logical third.localState (g 3 108) [] attempt
    Step none third final.1 final.2 ∧ busy.1.verdict = .busy ∧ busy.2 = gap ∧
    ObjectiveAudit.Audit decode 17 (events.map Label.event) r ∧
    final.2.localState.goal = some ⟨1,.blocked,some 271,135,3⟩ ∧
    final.2.meter.bill.calls = 5 := by
  intro r
  have done : Step none third final.1 final.2 :=
    .settle third (g 3 108) [] attempt rfl rfl (by intro p hp; simp at hp; subst p; rfl)
      ⟨⟨rfl,rfl⟩,by simp,trivial⟩
  have stop : final.2.localState.goal = some ⟨1,.blocked,some 271,135,3⟩ := rfl
  exact ⟨done,rfl,rfl,(blocked path done r rfl rfl ⟨_,stop,rfl⟩).1,stop,rfl⟩

end Demo
end Coder.System.GoalProtocol
