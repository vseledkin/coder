import Coder.System.ObjectiveAudit

/-! Logical dispatch provenance. Positions are cuts in the original attempted
history, including rejected commands, refused sends and stale replies. The
pending interval works both for bare Lifecycle and the foreground guard.
Only the latter gives continuity all the way back to the run's launch.
We do not authenticate payloads or construct keys for incoming replies. -/
namespace Coder.System.SentHistory
open Lifecycle ObjectiveAudit

variable {P : Type} (d : Decode P) (guarded : Bool) {i : Nat} {s : State}

-- Two existing semantics, not a filter on the history being searched.
@[coder_level 2] def walk (s : State) (xs : List (Event P)) : State :=
  if guarded then execute d s xs else run d s xs

@[coder_level 2] theorem append_walk (s : State) (xs ys : List (Event P)) :
    walk d guarded s (xs ++ ys) = walk d guarded (walk d guarded s xs) ys := by
  cases guarded
  · exact (Lifecycle.append d s xs ys).1
  · exact (concatenate d s xs ys).1

@[coder_level 2] theorem cons_walk (s : State) (e : Event P) (xs : List (Event P)) :
    walk d guarded s (e :: xs) = walk d guarded (walk d guarded s [e]) xs := by
  cases guarded <;> rfl

@[coder_level 1] theorem dispatch_walk (s : State) (b : Bool) :
    walk d guarded s [.dispatch b] = (send s b).2 := by
  cases guarded <;> rfl

@[coder_level 2] theorem progress (ok : Valid i s) (xs : List (Event P)) :
    Valid i (walk d guarded s xs) ∧ Advances s (walk d guarded s xs) := by
  cases guarded
  · exact Lifecycle.history d ok xs
  · change Valid i (execute d s xs) ∧ Advances s (execute d s xs)
    rw [← (projection d s xs).2]
    exact Lifecycle.history d ok _

-- A pending successor either inherited the entire state unchanged, or a
-- dispatch actually succeeded. In particular, another dispatch attempt
-- when already pending is NOT a new issue, even with the same key.
@[coder_level 1] theorem pending_step (s : State) (e : Event P)
    (debt : (next d s e).pending) :
    (s.pending ∧ next d s e = s) ∨ ∃ b, e = .dispatch b ∧ (send s b).1 = .sent := by
  cases e with
  | command c x =>
    left
    have p : s.pending := by
      cases h : s.pending with
      | true => rfl
      | false =>
        cases c <;> simp [next,Lifecycle.apply,command,h,launch,store] at debt <;> grind
    exact ⟨p,(frozen p c x).1⟩
  | dispatch b =>
    cases h : s.pending with
    | true => exact .inl ⟨rfl,by simp [next,Lifecycle.apply,send,h]⟩
    | false =>
      refine .inr ⟨b,rfl,?_⟩
      cases g : s.goal <;> simp [next,Lifecycle.apply,send,h,g] at debt ⊢ <;> grind
  | reply r =>
    left
    simp only [next,Lifecycle.apply,receive] at debt ⊢
    split at debt <;> simp_all
  | stop b | reopen =>
    left
    cases h : s.pending <;> simp [next,Lifecycle.apply,park,h] at debt ⊢

@[coder_level 1] theorem pending_walk (s : State) (e : Event P)
    (debt : (walk d guarded s [e]).pending) :
    (s.pending ∧ walk d guarded s [e] = s) ∨ ∃ b, e = .dispatch b ∧ (send s b).1 = .sent := by
  cases guarded
  · exact pending_step d s e debt
  · change (attempt d s e).2.pending = true at debt
    change (s.pending ∧ (attempt d s e).2 = s) ∨ _
    unfold attempt at debt ⊢
    split at debt
    · rename_i h
      rw [ite_eq_left h]
      exact pending_step d s e debt
    · rename_i h
      rw [ite_eq_right h]
      exact .inl ⟨debt,rfl⟩

-- Both endpoints and every intermediate cut; the interval may be empty.
@[coder_invariant, coder_level 2] def Constant (s : State) (xs : List (Event P)) (t : State) : Prop :=
  ∀ left right, xs = left ++ right → walk d guarded s left = t

@[coder_level 2] theorem trace_back (s : State) (xs : List (Event P))
    (debt : (walk d guarded s xs).pending) :
    let t := walk d guarded s xs
    Constant d guarded s xs t ∨
      ∃ pre b gap, xs = pre ++ .dispatch b :: gap ∧
        let u := walk d guarded s pre
        (send u b).1 = .sent ∧ Constant d guarded (send u b).2 gap t := by
  induction xs generalizing s with
  | nil =>
    left
    intro l r eq
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp eq.symm
    rfl
  | cons e xs ih =>
    rw [cons_walk] at debt ⊢
    rcases ih _ debt with still | ⟨pre,b,gap,eq,sent,fixed⟩
    · have eq := still [] xs rfl
      have same : walk d guarded s [e] = walk d guarded (walk d guarded s [e]) xs := by
        cases guarded <;> exact eq
      rcases pending_walk d guarded s e (same.symm ▸ debt) with ⟨_,old⟩ | ⟨b,rfl,yes⟩
      · left
        intro l r pos
        cases l with
        | nil =>
          have h := old.symm.trans same
          cases guarded <;> exact h
        | cons a l =>
          obtain ⟨rfl,rest⟩ := List.cons.inj pos
          rw [cons_walk]
          exact still l r rest
      · right
        refine ⟨[],b,xs,rfl,?_⟩
        rw [dispatch_walk] at still
        cases guarded <;> exact ⟨yes,still⟩
    · right
      refine ⟨e :: pre,b,gap,by rw [eq]; rfl,?_⟩
      rw [cons_walk]
      exact ⟨sent,fixed⟩

-- Deliberately no condition on what happens after the candidate send.
-- Uniqueness must rule out ALL other issues of the key, not just ones
-- that also happen to satisfy the interval conclusion.
@[coder_level 1] def Issued (s : State) (b : Bool) (k : Key) : Prop :=
  (send s b).1 = .sent ∧ key (send s b).2 = k

@[coder_level 2] theorem later {b c : Bool} {k : Key} (ok : Valid i s)
    (first : Issued s b k) (gap : List (Event P)) :
    ¬ Issued (walk d guarded (send s b).2 gap) c k := by
  let t := (send s b).2
  let u := walk d guarded t gap
  intro again
  have valid : Valid i t := (dispatch_safe (P := P) ok b).1
  have up : Advances t u := (progress d guarded valid gap).2
  have eq : key t = ⟨u.owner,u.revision,u.run,u.issued + 1⟩ :=
    first.2.trans (again.2.symm.trans (issued_key u c again.1).2.2.2.2)
  have same : t.run = u.run := congrArg Key.run eq
  have nextTurn : t.issued = u.issued + 1 := congrArg Key.turn eq
  have le := (up.2.2.2 same).1
  omega

@[coder_level 2] theorem unique_dispatch {a b left right : List (Event P)}
    {x y : Bool} {k : Key} (ok : Valid i s)
    (eq : a ++ .dispatch x :: left = b ++ .dispatch y :: right)
    (one : Issued (walk d guarded s a) x k) (two : Issued (walk d guarded s b) y k) :
    a = b ∧ x = y ∧ left = right := by
  rcases List.append_eq_append_iff.mp eq with ⟨gap,rfl,rest⟩ | ⟨gap,rfl,rest⟩
  · cases gap with
    | nil => simp at rest; exact ⟨by simp,rest⟩
    | cons e gap =>
      obtain ⟨rfl,_⟩ := List.cons.inj rest
      rw [append_walk,cons_walk,dispatch_walk] at two
      exact (later d guarded (progress d guarded ok a).1 one gap two).elim
  · cases gap with
    | nil => simp at rest; exact ⟨by simp,rest.1.symm,rest.2.symm⟩
    | cons e gap =>
      obtain ⟨rfl,_⟩ := List.cons.inj rest
      rw [append_walk,cons_walk,dispatch_walk] at one
      exact (later d guarded (progress d guarded ok b).1 two gap one).elim

@[coder_level 1] theorem dispatch_objective (s : State) (b : Bool) :
    objective (send s b).2 = objective s := by
  cases g : s.goal <;> simp [send,objective,g] <;> grind

-- The candidate is a raw position in the prefix, strictly before this
-- reply. The uniqueness comparison ranges over the WHOLE attempted word.
@[coder_invariant, coder_level 2] def Source (i : Nat) (pre : List (Event P))
    (r : Reply P) (post : List (Event P)) : Prop :=
  let seed : State := {owner := i}
  let t := walk d guarded seed pre
  r.key.owner = i ∧ t.pending ∧ active t ∧ Retired (receive d t r).2 r.key ∧
  ∃ before b gap label, pre = before ++ .dispatch b :: gap ∧
    let u := walk d guarded seed before
    Issued u b r.key ∧ b ∧ u.pending = false ∧ active u ∧
    r.key = ⟨i,u.revision,u.run,u.issued + 1⟩ ∧ (send u b).2 = t ∧
    objective u = some label ∧ BoundAt d t r label ∧
    (∀ left right, gap = left ++ right →
      let v := walk d guarded seed (before ++ .dispatch b :: left)
      v = t ∧ v.pending ∧ key v = r.key ∧ objective v = some label) ∧
    ∀ other c tail, pre ++ .reply r :: post = other ++ .dispatch c :: tail →
      Issued (walk d guarded seed other) c r.key →
      before = other ∧ b = c ∧ gap ++ .reply r :: post = tail

@[coder_level 2] theorem source (i : Nat) (pre : List (Event P)) (r : Reply P)
    (post : List (Event P))
    (hit : (receive d (walk d guarded {owner := i} pre) r).1 = .settled) :
    Source d guarded i pre r post := by
  let seed : State := {owner := i}
  let t := walk d guarded seed pre
  have ok : Valid i seed := initial i
  have valid : Valid i t := (progress d guarded ok pre).1
  obtain ⟨g,hg,on,debt,full,_,dead⟩ := match_key d valid r hit
  have obj : objective t = some g.objective := by simp [objective,hg]
  have eq : r.key = key t := ((decision d t r).1.mp hit).2
  refine ⟨by rw [full],debt,(valid.2.1 debt).1,dead,?_⟩
  rcases trace_back d guarded seed pre debt with fixed | ⟨before,b,gap,pos,sent,fixed⟩
  · have h : seed = t := by
      have h := fixed [] pre rfl
      cases guarded <;> exact h
    rw [← h] at debt
    contradiction
  · let u := walk d guarded seed before
    have same : (send u b).2 = t := by
      have h := fixed [] gap rfl
      cases guarded <;> exact h
    have issue : Issued u b r.key := ⟨sent,by rw [same,eq]⟩
    obtain ⟨allow,free,live,_,tag⟩ := issued_key u b sent
    have owner : u.owner = i := (progress d guarded ok before).1.1
    refine ⟨before,b,gap,g.objective,pos,issue,allow,free,live,?_,same,?_,bind d hit obj,?_,?_⟩
    · rw [← issue.2,tag,owner]
    · rw [← dispatch_objective u b,same,obj]
    · intro left right cut
      have here : walk d guarded seed (before ++ .dispatch b :: left) = t := by
        rw [append_walk,cons_walk,dispatch_walk]
        exact fixed left right cut
      exact ⟨here,here.symm ▸ debt,by rw [here,eq],by rw [here,obj]⟩
    · intro other c tail split otherSent
      rw [pos,List.append_assoc,List.cons_append] at split
      exact unique_dispatch d guarded ok split issue otherSent

-- Start with the observed verdict at ANY event position, without assuming
-- that the event is a reply or that its supplied key is correct.
@[coder_level 2] theorem settled_position (i : Nat) (xs : List (Event P))
    (pre : List (Event P)) (e : Event P) (post : List (Event P))
    (pos : xs = pre ++ e :: post)
    (hit : let t := walk d guarded {owner := i} pre
           (if guarded then attempt d t e else Lifecycle.apply d t e).1 = .settled) :
    ∃ r, e = .reply r ∧ xs = pre ++ .reply r :: post ∧ Source d guarded i pre r post := by
  let t := walk d guarded {owner := i} pre
  have yes : (Lifecycle.apply d t e).1 = .settled := by
    change (if guarded then attempt d t e else Lifecycle.apply d t e).1 = .settled at hit
    unfold attempt at hit
    split at hit
    · split at hit
      · exact hit
      · contradiction
    · exact hit
  cases e with
  | reply r => exact ⟨r,rfl,pos,source d guarded i pre r post yes⟩
  | command c x =>
    cases c <;> simp [Lifecycle.apply,command,inFlight,store,launch] at yes <;> grind
  | dispatch _ | stop _ | reopen => simp [Lifecycle.apply,send,park] at yes <;> grind

-- No arbitrary initial pending state, guard hypothesis, or filtering of
-- refused attempts. Recover a real position of every credited reply.
@[coder_level 2] theorem credited_source (i : Nat) (xs : List (Event P)) (r : Reply P)
    (mem : r ∈ credited d {owner := i} xs) :
    ∃ pre post, xs = pre ++ .reply r :: post ∧ Source d true i pre r post := by
  obtain ⟨pre,post,eq,hit⟩ := member_position d _ _ _ mem
  exact ⟨pre,post,eq,source d true i pre r post hit⟩

-- Unlike the block-specific audit, this uses only settlement. Activity is
-- required immediately BEFORE the receive, not in its successor.
@[coder_level 2] theorem continuity (ok : Valid i s) (xs : List (Event P)) (r : Reply P)
    (same : s.run = r.key.run) (hit : (receive d (execute d s xs) r).1 = .settled) :
    ∃ label, Continuity d s xs r label := by
  let t := execute d s xs
  have valid : Valid i t := (progress d true ok xs).1
  obtain ⟨g,hg,_,debt,k,_,_⟩ := match_key d valid r hit
  have obj : objective t = some g.objective := by simp [objective,hg]
  have kr : t.run = r.key.run := by rw [k]
  have live := (valid.2.1 debt).1
  have cuts : ∀ left right, xs = left ++ right →
      let u := execute d s left
      active u ∧ u.run = r.key.run ∧ u.revision = r.key.revision ∧ objective u = some g.objective := by
    intro left right pos
    obtain ⟨on,n,v,o⟩ := uniform d ok (kr.trans same.symm) live left right pos
    exact ⟨on,n.trans kr,v.trans (by rw [k]),o.trans obj⟩
  refine ⟨g.objective,bind d hit obj,cuts,?_⟩
  intro p mem
  rcases List.mem_append.mp mem with old | last
  · obtain ⟨left,right,pos,settled⟩ := member_position d s xs p old
    obtain ⟨_,runEq,revEq,label⟩ := cuts left _ pos
    have keyEq := ((decision d _ _).1.mp settled).2
    have owner : p.key.owner = i := owned d ok _ p old
    exact ⟨by rw [owner,k],by rw [keyEq]; exact runEq,by rw [keyEq]; exact revEq,
      left,right ++ [.reply r],by rw [pos,List.append_assoc]; rfl,bind d settled label⟩
  · obtain rfl := List.mem_singleton.mp last
    exact ⟨rfl,rfl,rfl,xs,[],rfl,bind d hit obj⟩

-- Locate a successful launch at an actual attempted command. The full
-- Continuity conclusion includes every intermediate prefix and each
-- credited predecessor, not just a label read back at settlement.
@[coder_level 2] theorem foreground (i : Nat) (pre : List (Event P)) (r : Reply P)
    (post : List (Event P))
    (hit : (receive d (execute d {owner := i} pre) r).1 = .settled) :
    Source d true i pre r post ∧
    ∃ before cmd x after label, pre = before ++ .command cmd x :: after ∧
      let seed : State := {owner := i}
      let u := execute d seed before
      let e := Event.command (P := P) cmd x
      let start := (attempt d u e).2
      permits u e ∧ Explicit e ∧ (attempt d u e).1 = .started ∧
      start.run = r.key.run ∧ execute d start after = execute d seed pre ∧
      r.key.turn = (credited d start after).length + 1 ∧
      Continuity d start after r label := by
  refine ⟨source d true i pre r post hit,?_⟩
  let seed : State := {owner := i}
  let t := execute d seed pre
  have valid : Valid i t := (progress d true (initial i) pre).1
  obtain ⟨g,hg,on,_,k,_,_⟩ := match_key d valid r hit
  have bump : seed.run < (run d seed (screen d seed pre)).run := by
    rw [(projection d seed pre).2]
    exact ((valid.2.2 g hg).2 on).1
  obtain ⟨left,cmd,x,right,split,explicit,sent,same,final⟩ :=
    BlockAudit.last_start d (initial i) _ bump
  obtain ⟨before,after,raw,first,gate,tail⟩ := lift_position d seed pre split
  let u := execute d seed before
  let start := (command u cmd x).2
  have atLaunch : run d seed left = u := by rw [← first,(projection d seed before).2]
  have prior : Valid i u := (progress d true (initial i) before).1
  rw [atLaunch] at sent same final
  rw [(projection d seed pre).2] at same final
  change screen d start after = right at tail
  have started : Valid i start := (commands (P := P) prior cmd x).1
  have now : execute d start after = t := by rw [← (projection d start after).2,tail]; exact final
  have idRun : start.run = r.key.run := by rw [k]; exact same
  obtain ⟨label,stable⟩ := continuity d started after r idRun (by rw [now]; exact hit)
  have count := (BlockAudit.since_start d prior sent right (by rw [final,same])
    r (by rw [final]; exact hit)).1
  have action : attempt d u (.command cmd x) = command u cmd x := by
    simp [attempt,show permits u (Event.command (P := P) cmd x) = true from gate,Lifecycle.apply]
  refine ⟨before,cmd,x,after,label,raw,gate,explicit,?_⟩
  change (attempt d u (.command cmd x)).1 = .started ∧ _
  rw [action]
  refine ⟨sent,idRun,now,?_,stable⟩
  change r.key.turn = (credited d start after).length + 1
  rw [credited,tail]
  exact count

namespace Witness
open Lifecycle.Example

-- Refusals before issue, and even the eventual reply itself offered too soon.
@[coder_level 1] def lead : List (Event Data) :=
  [.dispatch true,.command create {},.dispatch false,.reply first]

-- Include the same dispatch event and four one-coordinate impostors.
@[coder_level 1] def noise : List (Event Data) :=
  [.dispatch true,.command .inspect {},.command .clear {},.command .resume {},
   .stop true,.reopen,.reply {first with key := {first.key with owner := 18}},
   .reply {first with key := {first.key with revision := 2}},
   .reply {first with key := {first.key with run := 2}},
   .reply {first with key := {first.key with turn := 2}}]

-- An identical event after a clear and recreation sends a DIFFERENT key.
@[coder_level 1] def suffix : List (Event Data) :=
  [.reply first,.command .clear {},.command create {},.dispatch true,.reply first]

@[coder_level 2] theorem completion :
    let pre := lead ++ .dispatch true :: noise
    let u := execute decode seed lead
    let t := execute decode seed pre
    let endState := execute decode seed (pre ++ .reply first :: suffix)
    (send seed true).1 = .denied ∧ (receive decode u first).1 = .stale ∧
    Issued u true first.key ∧ (send u true).2 = t ∧
    (attempt decode t (.command .inspect {})) = (.shown t.goal,t) ∧
    (attempt decode t (.command .clear {})) = (.busy,t) ∧
    (receive decode t first).2.goal = some ⟨10,.complete,some 10,2,1⟩ ∧
    active (receive decode t first).2 = false ∧ endState.pending ∧
    key endState = ⟨17,3,2,1⟩ ∧ (receive decode endState first).1 = .stale ∧
    credited decode seed (pre ++ .reply first :: suffix) = [first] ∧
    Source decode false 17 pre first suffix ∧ Source decode true 17 pre first suffix := by
  intro pre u t endState
  exact ⟨rfl,rfl,⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    source decode false 17 pre first suffix rfl,(foreground decode 17 pre first suffix rfl).1⟩

-- Merely testing the post-key and pending bit gives TWO candidates in
-- this real prefix. Keep the successful verdict in the uniqueness test.
@[coder_level 2] theorem false_candidate :
    let u := execute decode seed lead
    let t := execute decode seed (lead ++ [.dispatch true])
    Issued u true first.key ∧ t.pending ∧ key t = first.key ∧
    send t true = (.busy,t) ∧ (send t true).2.pending ∧
    key (send t true).2 = first.key ∧ ¬ Issued t true first.key ∧
    (receive decode t first).1 = .settled := by
  intro u t
  exact ⟨⟨rfl,rfl⟩,rfl,rfl,rfl,rfl,rfl,(fun h => by cases h.1),rfl⟩

end Witness
end Coder.System.SentHistory
