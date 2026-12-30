import Coder.System.Lifecycle
import Coder.System.BlockAudit

/-! Serialized foreground owner. The guard looks only at the command and
active pre-state, never at an identity, a reply or a future outcome.
Terminal cancellation and queue ordering are upstream of this boundary. -/
namespace Coder.System.ObjectiveAudit
open Lifecycle BlockAudit

variable {P : Type} (d : Decode P) {owner : Nat} {s : State}

-- Do not equate "between two requests" with "back at the prompt".
-- Allow an overapproximation of launch attempts: a success begins a new run.
@[coder_level 1] def permits (s : State) : Event P → Bool
  | .command (.edit _) _ | .command .pause _ | .command .clear _ => !active s
  | _ => true

@[coder_level 1] def attempt (s : State) (a : Event P) : Verdict × State :=
  if permits s a then Lifecycle.apply d s a else (.busy,s)

@[coder_level 2] def execute (s : State) (xs : List (Event P)) :=
  xs.foldl (fun t a => (attempt d t a).2) s

-- Project only guard refusals away. Lifecycle refusals remain in the list.
@[coder_level 2] def screen (s : State) : List (Event P) → List (Event P)
  | [] => []
  | a :: xs => if permits s a then a :: screen (next d s a) xs else screen s xs

@[coder_invariant, coder_level 2] def Guarded (s : State) : List (Event P) → Prop
  | [] => True
  | a :: xs => permits s a ∧ Guarded (next d s a) xs

@[coder_level 1] theorem refuses (on : active s) (x : Checks) (t : Option Text) :
    attempt d s (.command (.edit t) x) = (.busy,s) ∧
    attempt d s (.command .pause x) = (.busy,s) ∧
    attempt d s (.command .clear x) = (.busy,s) ∧
    attempt d s (.command .inspect x) = (.shown s.goal,s) := by
  simp [attempt,permits,on,Lifecycle.apply,command,inFlight]

@[coder_level 2] theorem parked_commands (free : s.pending = false) (limited : Bool) (cmd : Command)
    (x : Checks) :
    let t := (attempt d s (.stop limited)).2
    active t = false ∧ attempt d t (.command cmd x) = command t cmd x := by
  intro t
  have off : active t = false := parked free limited
  exact ⟨off,by cases cmd <;> simp [attempt,permits,off,Lifecycle.apply]⟩

@[coder_level 2] theorem projection (s : State) (xs : List (Event P)) :
    Guarded d s (screen d s xs) ∧ run d s (screen d s xs) = execute d s xs := by
  induction xs generalizing s with
  | nil => exact ⟨trivial,rfl⟩
  | cons a xs ih =>
    change Guarded d s (screen d s (a :: xs)) ∧
      run d s (screen d s (a :: xs)) = execute d (attempt d s a).2 xs
    cases gate : permits s a with
    | false => simpa only [screen,attempt,gate,Bool.false_eq_true,↓reduceIte] using ih s
    | true =>
      simp only [screen,attempt,gate,↓reduceIte,Guarded]
      exact ⟨⟨trivial,(ih (next d s a)).1⟩,(ih (next d s a)).2⟩

@[coder_level 2] theorem guarded_append (s : State) (xs ys : List (Event P)) :
    Guarded d s (xs ++ ys) ↔ Guarded d s xs ∧ Guarded d (run d s xs) ys := by
  induction xs generalizing s with
  | nil => simp [Guarded,run]
  | cons a xs ih => simp only [List.cons_append,Guarded,ih,run,List.foldl_cons,and_assoc]

@[coder_level 2] theorem prestate (s : State) (xs : List (Event P)) :
    Guarded d s xs ↔ ∀ pre a post, xs = pre ++ a :: post → permits (run d s pre) a := by
  constructor
  · intro h pre a post eq
    rw [eq,guarded_append] at h
    exact h.2.1
  · induction xs generalizing s with
    | nil => exact fun _ => trivial
    | cons a xs ih =>
      intro h
      exact ⟨h [] a xs rfl,ih _ fun pre b post eq => h (a :: pre) b post (by rw [eq]; rfl)⟩

@[coder_level 0] def objective (s : State) := s.goal.map Goal.State.objective

-- Backwards: if the successor is active in the same run, its predecessor
-- had to be active. Only then can we invoke the pre-state restriction.
@[coder_level 1] theorem local_step (ok : Valid owner s) (a : Event P) (gate : permits s a)
    (same : (next d s a).run = s.run) (on : active (next d s a)) :
    active s ∧ s.revision = (next d s a).revision ∧ objective s = objective (next d s a) := by
  have live : active s := by
    rcases (preserve d ok a).2.2.2 on with yes | bump
    · exact yes
    · change (next d s a).run = s.run + 1 at bump; omega
  refine ⟨live,?_⟩
  cases a with
  | command cmd x =>
    have noStart : (command s cmd x).1 ≠ .started := by
      intro success
      change (command s cmd x).2.run = s.run at same
      have inc := (fresh_command s cmd x success).1; omega
    have noSave : (command s cmd x).1 ≠ .saved := by
      cases cmd <;> simp [permits,live] at gate <;> simp [command,inFlight,launch] <;> grind
    have eq : next d s (.command cmd x) = s := failures s cmd x ⟨noStart,noSave⟩
    rw [eq]; exact ⟨rfl,rfl⟩
  | dispatch allow =>
    cases g : s.goal <;> simp [next,Lifecycle.apply,send,objective,g] <;> grind
  | reply r =>
    cases g : s.goal <;> simp [next,Lifecycle.apply,receive,objective,g] <;>
      split <;> simp [g,(Goal.model_cannot_rewrite _ _ _).1]
  | stop | reopen =>
    cases free : s.pending with
    | true => simp [next,Lifecycle.apply,park,free]
    | false => simp [next,Lifecycle.apply,parked free] at on

@[coder_level 2] theorem backwards (ok : Valid owner s) {xs : List (Event P)}
    (guarded : Guarded d s xs) (same : (run d s xs).run = s.run) (on : active (run d s xs)) :
    active s ∧ s.revision = (run d s xs).revision ∧ objective s = objective (run d s xs) := by
  induction xs generalizing s with
  | nil => exact ⟨on,rfl,rfl⟩
  | cons a xs ih =>
    let t := next d s a
    have step := preserve d ok a
    have valid : Valid owner t := step.1
    have le : s.run ≤ t.run := step.2.1.2.2.1
    have more := (history d valid xs).2.2.2.1
    change (run d t xs).run = s.run at same
    have eq : t.run = s.run := by omega
    obtain ⟨live,rev,obj⟩ := ih valid guarded.2 (same.trans eq.symm) on
    obtain ⟨prior,u,v⟩ := local_step d ok a guarded.1 eq live
    exact ⟨prior,u.trans rev,v.trans obj⟩

@[coder_level 2] theorem identity {xs : List (Event P)} (ok : Guarded d s xs) :
    screen d s xs = xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih => rw [screen,ite_eq_left_iff.mpr (fun h => False.elim (h ok.1)),ih ok.2]

@[coder_level 2] theorem concatenate (s : State) (xs ys : List (Event P)) :
    execute d s (xs ++ ys) = execute d (execute d s xs) ys ∧
    screen d s (xs ++ ys) = screen d s xs ++ screen d (execute d s xs) ys := by
  refine ⟨List.foldl_append,?_⟩
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    change screen d s ((a :: xs) ++ ys) = screen d s (a :: xs) ++ screen d (execute d (attempt d s a).2 xs) ys
    cases h : permits s a <;> simp only [List.cons_append,screen,attempt,h,Bool.false_eq_true,↓reduceIte,ih,next]

-- All positions, including intermediate states not adjacent to a reply.
@[coder_level 2] theorem uniform (ok : Valid owner s) {xs : List (Event P)}
    (same : (execute d s xs).run = s.run) (on : active (execute d s xs))
    (pre post : List (Event P)) (eq : xs = pre ++ post) :
    let t := execute d s pre
    active t ∧ t.run = (execute d s xs).run ∧ t.revision = (execute d s xs).revision ∧
    objective t = objective (execute d s xs) := by
  intro t
  have first := history d ok (screen d s pre)
  rw [(projection d s pre).2] at first
  have valid : Valid owner t := first.1
  have more := (history d valid (screen d t post)).2.2.2.1
  have final : run d t (screen d t post) = execute d s xs := by
    rw [(projection d t post).2,eq,(concatenate d s pre post).1]
  rw [final] at more
  have le : s.run ≤ t.run := first.2.2.2.1
  have balanced : (execute d s xs).run = t.run := by omega
  have stable := backwards d valid (projection d t post).1 (final ▸ balanced) (by rw [final]; exact on)
  rw [final] at stable
  exact ⟨stable.1,balanced.symm,stable.2⟩

-- Recover a projected event at its real input position, including any
-- guard refusals before it. No future-state condition controls admission.
@[coder_level 2] theorem lift_position (s : State) (xs : List (Event P)) {before a after}
    (eq : screen d s xs = before ++ a :: after) :
    ∃ pre post, xs = pre ++ a :: post ∧ screen d s pre = before ∧
      permits (execute d s pre) a ∧ screen d (next d (execute d s pre) a) post = after := by
  induction xs generalizing s before with
  | nil => simp [screen] at eq
  | cons b xs ih =>
    cases gate : permits s b with
    | false =>
      simp [screen,gate] at eq
      obtain ⟨pre,post,h,first,allowed,last⟩ := ih s eq
      have skip : (attempt d s b).2 = s := by simp [attempt,gate]
      refine ⟨b :: pre,post,by rw [h]; rfl,by simp [screen,gate,first],?_⟩
      have e : execute d s (b :: pre) = execute d s pre := by
        change execute d (attempt d s b).2 pre = _; rw [skip]
      rw [e]; exact ⟨allowed,last⟩
    | true =>
      rw [screen,ite_eq_left_iff.mpr (fun h => False.elim (h gate))] at eq
      cases before with
      | nil =>
        obtain ⟨rfl,last⟩ := List.cons.inj eq
        exact ⟨[],xs,rfl,rfl,gate,last⟩
      | cons c tail =>
        obtain ⟨rfl,tailEq⟩ := List.cons.inj eq
        obtain ⟨pre,post,h,first,allowed,last⟩ := ih (next d s b) (before := tail) tailEq
        refine ⟨b :: pre,post,by rw [h]; rfl,by simp [screen,gate,first],?_⟩
        have e : execute d s (b :: pre) = execute d (next d s b) pre := by
          change execute d (attempt d s b).2 pre = _; simp [attempt,gate,next]
        rw [e]; exact ⟨allowed,last⟩

@[coder_level 2] def credited (s : State) (xs : List (Event P)) := replies d s (screen d s xs)

@[coder_level 2] theorem member_position (s : State) (xs : List (Event P)) (p : Reply P)
    (mem : p ∈ credited d s xs) :
    ∃ pre post, xs = pre ++ .reply p :: post ∧ (receive d (execute d s pre) p).1 = .settled := by
  induction xs generalizing s with
  | nil => simp [credited,screen,replies] at mem
  | cons a xs ih =>
    have lift (rest : p ∈ credited d (attempt d s a).2 xs) :
        ∃ pre post, a :: xs = pre ++ .reply p :: post ∧ (receive d (execute d s pre) p).1 = .settled := by
      obtain ⟨pre,post,eq,hit⟩ := ih _ rest
      exact ⟨a :: pre,post,by rw [eq]; rfl,hit⟩
    cases gate : permits s a with
    | false => apply lift; simpa [credited,screen,attempt,gate] using mem
    | true =>
      simp only [credited,screen,gate,↓reduceIte,replies,List.mem_append] at mem
      rcases mem with here | later
      · obtain ⟨rfl,hit⟩ := (accepted_iff d s a p).mp here
        exact ⟨[],xs,rfl,hit⟩
      · apply lift; simpa [credited,attempt,gate,next] using later

-- Independent raw projection: inspect the pre-state at *every attempt*,
-- even those the owner refuses. Refusing a mutation cannot hide a reply.
@[coder_level 2] def recorded (s : State) : List (Event P) → List (Reply P)
  | [] => []
  | a :: xs => accepted s a ++ recorded (attempt d s a).2 xs

@[coder_level 2] theorem exact_projection (s : State) (xs : List (Event P)) :
    credited d s xs = recorded d s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    rw [recorded,← ih]
    cases h : permits s a with
    | true => simp [credited,screen,replies,attempt,h,next]
    | false =>
      have none : accepted s a = [] := by cases a <;> simp [permits,accepted] at h ⊢
      simp [credited,screen,attempt,h,none]

-- Payloads have no objective field. Bind an accepted key to the objective
-- at its actual receive site, before and after settlement.
@[coder_level 1] def BoundAt (t : State) (p : Reply P) (label : Nat) : Prop :=
  (receive d t p).1 = .settled ∧ p.key = key t ∧ objective t = some label ∧
  objective (receive d t p).2 = some label

@[coder_level 1] theorem bind {t : State} {p : Reply P} {label : Nat}
    (hit : (receive d t p).1 = .settled) (obj : objective t = some label) : BoundAt d t p label := by
  obtain ⟨pending,k⟩ := (decision d t p).1.mp hit
  refine ⟨hit,k,obj,?_⟩
  cases g : t.goal <;> simp [objective,receive,pending,k,g,(Goal.model_cannot_rewrite _ _ _).1] at obj ⊢
  exact obj

@[coder_invariant, coder_level 2] def Continuity (start : State) (xs : List (Event P))
    (r : Reply P) (label : Nat) : Prop :=
  BoundAt d (execute d start xs) r label ∧
  (∀ pre post, xs = pre ++ post →
    let t := execute d start pre
    active t ∧ t.run = r.key.run ∧ t.revision = r.key.revision ∧ objective t = some label) ∧
  ∀ p ∈ credited d start xs ++ [r],
    p.key.owner = r.key.owner ∧ p.key.run = r.key.run ∧ p.key.revision = r.key.revision ∧
    ∃ pre post, xs ++ [.reply r] = pre ++ .reply p :: post ∧ BoundAt d (execute d start pre) p label

@[coder_level 2] theorem continuity (ok : Valid owner s) (xs : List (Event P)) {r : Reply P}
    (runEq : s.run = r.key.run) (hit : Blocks d (execute d s xs) r) :
    ∃ label, Continuity d s xs r label := by
  let t := execute d s xs
  have valid : Valid owner t := by rw [show t = _ from (projection d s xs).2.symm]; exact (history d ok _).1
  obtain ⟨g,hg,_,_,k,_,_⟩ := match_key d valid r hit.1
  have obj : objective t = some g.objective := by simp [objective,hg]
  have kr : t.run = r.key.run := by rw [k]
  have kv : t.revision = r.key.revision := by rw [k]
  have last := bind d hit.1 obj
  have allPrefix : ∀ pre post, xs = pre ++ post →
      let u := execute d s pre
      active u ∧ u.run = r.key.run ∧ u.revision = r.key.revision ∧ objective u = some g.objective := by
    intro pre post eq
    obtain ⟨live,n,v,o⟩ := uniform d ok (kr.trans runEq.symm) (threshold d valid hit).1 pre post eq
    exact ⟨live,n.trans kr,v.trans kv,o.trans obj⟩
  refine ⟨g.objective,last,allPrefix,?_⟩
  intro p mem
  rcases List.mem_append.mp mem with prior | final
  · obtain ⟨pre,post,eq,yes⟩ := member_position d _ _ _ prior
    obtain ⟨_,n,v,o⟩ := allPrefix pre _ eq
    have pk := ((decision d _ _).1.mp yes).2
    have own : p.key.owner = owner := owned d ok _ p prior
    exact ⟨by rw [own,k],by rw [pk]; exact n,by rw [pk]; exact v,
      pre,post ++ [.reply r],by rw [eq,List.append_assoc]; rfl,bind d yes o⟩
  · obtain rfl := List.mem_singleton.mp final
    exact ⟨rfl,rfl,rfl,xs,[],rfl,last⟩

-- Use the BlockAudit split, then lift it back to *attempts*. Both the
-- launch and every objective observation are at actual raw prefix states.
@[coder_invariant, coder_level 2] def Audit (i : Nat) (xs : List (Event P)) (r : Reply P) : Prop :=
  r.key.owner = i ∧ d.update r.payload = .blocked ∧
  ∃ pre cmd x post label,
    xs = pre ++ .command cmd x :: post ∧
    let seed : State := {owner := i}
    let u := execute d seed pre
    let a := Event.command (P := P) cmd x
    let start := (attempt d u a).2
    permits u a ∧ Explicit a ∧ (attempt d u a).1 = .started ∧
    start.run = r.key.run ∧ execute d start post = execute d seed xs ∧
    (∀ p ∈ credited d seed pre, p.key.run < r.key.run) ∧
    credited d seed xs = credited d seed pre ++ credited d start post ∧
    Evidence i r (credited d start post) ∧ Continuity d start post r label

@[coder_level 2] theorem audited (i : Nat) (xs : List (Event P)) (r : Reply P)
    (hit : Blocks d (execute d {owner := i} xs) r) : Audit d i xs r := by
  let seed : State := {owner := i}
  have eq := (projection d seed xs).2
  have projected : Blocks d (run d seed (screen d seed xs)) r := by rw [eq]; exact hit
  obtain ⟨own,request,before,cmd,x,after,split,explicit,launch,n,final,old,partition,ev⟩ :=
    causal d i _ r projected
  obtain ⟨pre,post,raw,first,gate,tail⟩ := lift_position d seed xs split
  have u : run d seed before = execute d seed pre := by rw [← first,(projection d seed pre).2]
  let start := (command (execute d seed pre) cmd x).2
  change screen d start post = after at tail
  rw [u] at launch n final partition ev
  have done : execute d start post = execute d seed xs := by
    rw [← (projection d start post).2,tail]; exact final.trans eq
  have good := (history d (initial i) before).1
  rw [u] at good
  have valid : Valid i start := (commands (P := P) good cmd x).1
  obtain ⟨label,stable⟩ := continuity d valid post n (r := r) (by rw [done]; exact hit)
  have action : attempt d (execute d seed pre) (.command cmd x) = command (execute d seed pre) cmd x := by
    simp [attempt,gate,Lifecycle.apply]
  refine ⟨own,request,pre,cmd,x,post,label,raw,gate,explicit,?_⟩
  change (attempt d (execute d seed pre) (.command cmd x)).1 = .started ∧ _
  rw [action]
  have ep : credited d seed pre = replies d seed before := by rw [credited,first]
  have et : credited d start post = replies d start after := by rw [credited,tail]
  exact ⟨launch,n,done,by rw [ep]; exact old,by rw [ep,et]; exact partition,
    by rw [et]; exact ev,stable⟩

-- Last means last *success*, not last attempted command (even a proposed
-- resume may fail preflight). A later start would increase the nonce.
@[coder_level 2] theorem no_later_start {xs : List (Event P)} {r : Reply P} {label : Nat}
    (stable : Continuity d s xs r label) (pre post : List (Event P)) (cmd : Command) (x : Checks)
    (pos : xs = pre ++ .command cmd x :: post) :
    (attempt d (execute d s pre) (.command cmd x)).1 ≠ .started := by
  intro yes
  have n := (stable.2.1 pre _ pos).2.1
  have m := (stable.2.1 (pre ++ [.command cmd x]) post (by rw [pos,List.append_assoc]; rfl)).2.1
  rw [(concatenate d s pre _).1] at m
  change (attempt d (execute d s pre) (.command cmd x)).2.run = _ at m
  cases gate : permits (execute d s pre) (Event.command (P := P) cmd x) with
  | false => simp [attempt,gate] at yes
  | true =>
    simp only [attempt,gate,↓reduceIte,Lifecycle.apply] at yes m
    rw [(fresh_command _ _ _ yes).1,n] at m; omega

-- Two distinct full predecessors, and a receive site for every member.
-- The label is read from State, not from the progress payload.
@[coder_level 2] theorem predecessors {xs : List (Event P)} {r : Reply P} {label : Nat}
    (ev : Evidence owner r (credited d s xs)) (stable : Continuity d s xs r label) :
    ∃ a b rest, credited d s xs = a :: b :: rest ∧ a.key ≠ b.key ∧
      a.key = ⟨r.key.owner,r.key.revision,r.key.run,1⟩ ∧
      b.key = ⟨r.key.owner,r.key.revision,r.key.run,2⟩ ∧ 3 ≤ r.key.turn ∧
      ∀ p ∈ a :: b :: rest, ∃ pre post, xs = pre ++ .reply p :: post ∧
        BoundAt d (execute d s pre) p label := by
  obtain ⟨a,b,rest,eq,one,two,ne,_,_,_⟩ := ev.2.2.2.2
  obtain ⟨oa,na,va,_⟩ := stable.2.2 a (by simp [eq])
  obtain ⟨ob,nb,vb,_⟩ := stable.2.2 b (by simp [eq])
  refine ⟨a,b,rest,eq,ne,?_,?_,ev.1,?_⟩
  · rw [← oa,← va,← na,← one]
  · rw [← ob,← vb,← nb,← two]
  · intro p mem
    obtain ⟨pre,post,pos,hit⟩ := member_position d s xs p (eq.symm ▸ mem)
    exact ⟨pre,post,pos,bind d hit (stable.2.1 pre _ pos).2.2.2⟩

@[coder_level 2] theorem unchanged_run {xs : List (Event P)} (ok : Guarded d s xs) :
    execute d s xs = run d s xs ∧ credited d s xs = replies d s xs := by
  rw [← (projection d s xs).2,credited,identity d ok]; exact ⟨rfl,rfl⟩

-- Caller using unmodified Lifecycle semantics: only a local command gate
-- at each actual pre-state is required. No prior objective equalities.
@[coder_level 2] theorem foreground (i : Nat) (xs : List (Event P)) (r : Reply P)
    (gate : ∀ pre a post, xs = pre ++ a :: post → permits (run d {owner := i} pre) a)
    (hit : Blocks d (run d {owner := i} xs) r) :
    ∃ before cmd x after label,
      xs = before ++ .command cmd x :: after ∧
      let seed : State := {owner := i}
      let u := run d seed before
      let start := (command u cmd x).2
      Explicit (Event.command (P := P) cmd x) ∧ (command u cmd x).1 = .started ∧
      start.run = r.key.run ∧ run d start after = run d seed xs ∧
      (∀ p ∈ replies d seed before, p.key.run < r.key.run) ∧
      replies d seed xs = replies d seed before ++ replies d start after ∧
      Evidence i r (replies d start after) ∧
      BoundAt d (run d start after) r label ∧
      (∀ pre post, after = pre ++ post → active (run d start pre) ∧
        (run d start pre).run = r.key.run ∧ (run d start pre).revision = r.key.revision ∧
        objective (run d start pre) = some label) ∧
      ∀ p ∈ replies d start after, p.key.revision = r.key.revision ∧
        ∃ pre post, after = pre ++ .reply p :: post ∧ BoundAt d (run d start pre) p label := by
  let seed : State := {owner := i}
  obtain ⟨_,_,before,cmd,x,after,eq,explicit,yes,n,final,old,partition,ev⟩ := causal d i xs r hit
  let start := (command (run d seed before) cmd x).2
  have valid : Valid i start := (commands (P := P) (history d (initial i) before).1 cmd x).1
  have safe := (prestate d seed xs).mpr gate
  rw [eq,guarded_append] at safe
  have tail : Guarded d start after := safe.2.2
  obtain ⟨endEq,rs⟩ := unchanged_run d tail
  obtain ⟨label,last,allPrefix,allKeys⟩ := continuity d valid after n (r := r)
    (by rw [endEq,final]; exact hit)
  rw [endEq] at last
  refine ⟨before,cmd,x,after,label,eq,explicit,yes,n,final,old,partition,ev,last,?_,?_⟩
  · intro pre post pos
    have g := (guarded_append d start pre post).mp (pos ▸ tail)
    have same := allPrefix pre post pos
    rw [(unchanged_run d g.1).1] at same; exact same
  · intro p mem
    have member : p ∈ credited d start after := by rw [rs]; exact mem
    obtain ⟨pre,post,pos,accepted⟩ := member_position d start after p member
    have g := (guarded_append d start pre (.reply p :: post)).mp (pos ▸ tail)
    have site := bind d accepted (allPrefix pre _ pos).2.2.2
    rw [(unchanged_run d g.1).1] at site
    exact ⟨(allKeys p (List.mem_append_left _ member)).2.2.1,pre,post,pos,site⟩

namespace Witness
open BlockAudit.Demo

@[coder_level 1] def lead : List (Event Data) :=
  [.command (.replace ⟨1,4⟩ (some 10) .plain) {},.dispatch true,.reply one,.dispatch true,.reply two]
@[coder_level 2] def gap := execute decode seed lead
@[coder_level 0] def edit : Event Data := .command (.edit (some ⟨2,4⟩)) {}
@[coder_level 0] def changed : Reply Data := {three with key := {three.key with revision := 2}}

-- Replay the unguarded changed_revision example at exactly the same gap.
@[coder_level 2] theorem refusal :
    gap.pending = false ∧ active gap ∧ run decode seed lead = gap ∧
    (Lifecycle.apply decode gap edit).1 = .saved ∧
    objective (Lifecycle.apply decode gap edit).2 = some 2 ∧
    permits gap edit = false ∧ attempt decode gap edit = (.busy,gap) ∧
    attempt decode gap (.command .pause {}) = (.busy,gap) ∧
    attempt decode gap (.command .clear {}) = (.busy,gap) ∧
    ¬ Guarded decode seed (lead ++ [edit,.dispatch true]) := by
  refine ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,?_⟩
  intro h
  have impossible := (prestate decode seed _).mp h lead edit [.dispatch true] rfl
  cases impossible

@[coder_level 1] def noisy : List (Event Data) := lead ++
  [edit,.command .inspect {},.command .pause {},.command .clear {},
   .command .resume {transport := false},.command (.replace ⟨3,2⟩ none .plain) {},
   .dispatch false,.dispatch true,.reply two,.reply changed]

@[coder_level 2] theorem progress :
    let t := execute decode seed noisy
    credited decode seed noisy = [one,two] ∧ t = atThird 10 ∧
    one.payload.subject ≠ two.payload.subject ∧ one.payload.update = .progress ∧
    two.payload.update = .progress ∧ (receive decode t changed).1 = .stale ∧
    (receive decode t three).2.goal = some ⟨1,.blocked,some 10,6,3⟩ ∧
    Blocks decode t three ∧ Audit decode 17 noisy three := by
  intro t
  have hit : Blocks decode t three := ⟨rfl,_,rfl,rfl⟩
  exact ⟨rfl,rfl,by decide,rfl,rfl,rfl,rfl,hit,audited decode 17 noisy three hit⟩

@[coder_level 2] theorem parked_edit :
    let parkedState := (attempt decode gap (.stop false)).2
    let revised := (attempt decode parkedState edit).2
    let live := (attempt decode revised (.command .resume {})).2
    (attempt decode gap (.stop false)).1 = .parked ∧ active parkedState = false ∧
    (attempt decode parkedState edit).1 = .saved ∧ revised.revision = 2 ∧
    (attempt decode revised (.command .resume {})).1 = .started ∧ live.run = 2 ∧
    live.goal = some ⟨2,.active,some 10,3,1⟩ ∧ count live = 0 ∧
    (receive decode (send live true).2 changed).1 = .stale := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Witness
end Coder.System.ObjectiveAudit
