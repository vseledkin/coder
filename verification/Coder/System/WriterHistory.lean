import Coder.System.WriterPort
import Coder.System.ResponsesBook

/-! Recover BOTH physical prefixes from the actual event word, including
rejections. Resetting the attempt counter at delivery loses no launches. -/
namespace Coder.System.WriterPort
open SecondWriter (Plan one two pending middle final)
open ResponsesPort (Key)

variable (p : Bridge.Profile) (q : Plan) (a : Policy)

@[coder_level 0] def prefixOf (xs : List ResponsesPort.Event) (k : Key) :=
  xs.map Event.wire ++ [.answer k,.deliver]

@[coder_level 2] def Queued (r : ResponsesPort.Request) (u : Session.Receipt)
    (xs : List ResponsesPort.Event) (k : Key) := ∃ s, ResponseCustody.Held r s k u xs

@[coder_level 2] def From (r : ResponsesPort.Request) (s : ResponsesPort.State)
    (xs : List ResponsesPort.Event) := ResponsesPort.Trace r (ResponsesPort.start r) xs s

@[coder_invariant, coder_level 3] def History (s : State) (es : List Event) : Prop :=
  match s.point with
  | .first => ∃ xs, es = xs.map Event.wire ∧ From (first p q a) s.port xs
  | .paid => ∃ xs k, es = xs.map Event.wire ++ [.answer k] ∧
      ∃ u, ResponseCustody.Held (first p q a) u k q.text xs ∧ s.port = ResponseCustody.release (first p q a) u q.text
  | .sent l => ∃ xs k ys, es = prefixOf xs k ++ ys.map Event.wire ∧
      Queued (first p q a) q.text xs k ∧ From (second p q a l) s.port ys
  | .held l => ∃ xs k ys j, es = prefixOf xs k ++ ys.map Event.wire ++ [.reserve j] ∧
      Queued (first p q a) q.text xs k ∧ ResponseCustody.Held (second p q a l) s.port j q.turn.receipt ys
  | .done l => ∃ xs k ys j, es = prefixOf xs k ++ ys.map Event.wire ++ [.reserve j,.settle j] ∧
      Queued (first p q a) q.text xs k ∧
      ∃ u, ResponseCustody.Held (second p q a l) u j q.turn.receipt ys ∧
        s.port = ResponseCustody.release (second p q a l) u q.turn.receipt

@[coder_level 3] theorem record {s e t es} (ok : Valid p q a s) (pre : History p q a s es)
    (hit : Step p q a s e t) : History p q a t (es ++ [e]) := by
  cases hit with
  | @wire d i u x v active quiet edge =>
    cases i <;> try contradiction
    · obtain ⟨xs,rfl,path⟩ := pre
      exact ⟨xs ++ [x],by simp,ResponsesPort.append _ path (.cons edge .nil)⟩
    · obtain ⟨xs,k,ys,rfl,firstHeld,path⟩ := pre
      exact ⟨xs,k,ys ++ [x],by simp,firstHeld,ResponsesPort.append _ path (.cons edge .nil)⟩
  | answer _ _ mail =>
    obtain ⟨xs,rfl,path⟩ := pre
    exact ⟨xs,_,rfl,_,⟨ok.opened,path,mail⟩,rfl⟩
  | deliver =>
    obtain ⟨xs,k,rfl,u,firstHeld,_⟩ := pre
    exact ⟨xs,k,[],by simp [prefixOf],⟨u,firstHeld⟩,.nil⟩
  | reserve _ _ mail =>
    obtain ⟨xs,k,ys,rfl,firstHeld,path⟩ := pre
    exact ⟨xs,k,ys,_,rfl,firstHeld,ok.opened,path,mail⟩
  | settle _ mail =>
    obtain ⟨xs,k,ys,j,rfl,firstHeld,last⟩ := pre
    have eq := (Prod.mk.inj (Option.some.inj (mail.symm.trans last.2.2))).1
    subst j
    exact ⟨xs,k,ys,_,by simp,firstHeld,_,last,rfl⟩

@[coder_level 2] abbrev Trace := Execution (system p q a) (fun e => [e])

@[coder_level 3] theorem history {s es t} (init : (system p q a).init s)
    (path : Trace p q a s es t) : History p q a t es := by
  have extend {u ys v} (run : Trace p q a u ys v) {xs} (ok : Valid p q a u)
      (pre : History p q a u xs) : History p q a v (xs ++ ys) := by
    induction run generalizing xs with
    | nil => simpa
    | cons hit _ ih =>
      rw [← List.append_assoc]
      exact ih ((safe p q a).transition _ _ _ ok hit).2 (record p q a ok pre hit)
  obtain ⟨d,h,rfl⟩ := init
  exact extend path (xs := []) ((safe p q a).initial _ ⟨d,h,rfl⟩) ⟨[],rfl,.nil⟩

@[coder_level 0] def block (v : Sigil.Visit) (xs : List ResponsesPort.Event) (k : Key)
    (r : Session.Receipt) : ResponsesBook.Block :=
  ⟨v,xs ++ [Port.Event.consume k (ResponsesPort.Reply.ok r)]⟩

@[coder_level 3] theorem paid {s es d l u} (init : (system p q a).init s)
    (run : Trace p q a s es ⟨d,.done l,u⟩) :
    SecondWriter.Posted p q d l ∧ u.live = final p q l ∧
    ∃ xs k ys j, es = prefixOf xs k ++ ys.map Event.wire ++ [.reserve j,.settle j] ∧
      ResponsesBook.Run p.cfg (Session.initial p.cfg)
        [block (one p) xs k q.text,block (two p q) ys j q.turn.receipt] u.live ∧
      u.delays = ys.filterMap ResponsesPort.delay ∧ u.io.retired = j.attempt ∧
      k.visit ≠ j.visit ∧ k.attempt = (xs.filterMap ResponsesPort.wire).length ∧
      j.attempt = (ys.filterMap ResponsesPort.wire).length ∧
      (∃ past, xs.filterMap ResponsesPort.wire = past ++ [k]) ∧
      (∃ past, ys.filterMap ResponsesPort.wire = past ++ [j]) := by
  have ok := (safe p q a).reachable (run.reachable (.start init))
  obtain ⟨xs,k,ys,j,word,⟨x,h⟩,⟨y,g,endpoint⟩⟩ := history p q a init run
  obtain ⟨old,_,take,_⟩ := ResponseCustody.consume _ _ _ _ h
  obtain ⟨new,_,pay,_⟩ := ResponseCustody.consume _ _ _ _ g
  have left := ResponsesPort.append _ h.2.1 (.cons take .nil)
  have right := ResponsesPort.append _ g.2.1 (.cons pay .nil)
  obtain ⟨id,n,last⟩ := ResponsesBook.last_launch _ h.1 left
  obtain ⟨id',m,last'⟩ := ResponsesBook.last_launch _ g.1 right
  have before : (ResponseCustody.release (first p q a) x q.text).live = middle p q :=
    congrArg (fun z => Session.posted p.cfg z q.text) old
  have after : (ResponseCustody.release (second p q a l) y q.turn.receipt).live = final p q l :=
    congrArg (fun z => Session.posted p.cfg z q.turn.receipt) new
  have eq : u.live = final p q l := ok.joined
  change u = _ at endpoint
  have ds : u.delays = ys.filterMap ResponsesPort.delay := by
    rw [endpoint]
    exact (ResponsesPort.project _ g.2.1).2.1
  have count : u.io.retired = j.attempt := by
    rw [endpoint,m]
    have n := (ResponsesPort.order _ ((ResponsesPort.safe _).initial _ ⟨g.1,rfl⟩) right).2
    simpa [ResponseCustody.release,ResponsesPort.launched,ResponsesPort.start,List.filterMap_cons,ResponsesPort.wire] using n
  refine ⟨SecondWriter.posted_once p q ok.writer,eq,xs,k,ys,j,word,?_,ds,count,?_,n,m,last,last'⟩
  · rw [eq,← after]
    refine .cons h.1.2 left ?_
    rw [before]
    exact .cons g.1.2 right .nil
  · rw [id,id']
    intro bad
    have := congrArg Sigil.Visit.serial bad
    exact (by decide : (1 : Nat) ≠ 2) this

end Coder.System.WriterPort
