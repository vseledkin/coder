import Coder.System.Monitored

/-! Reconstruct the reservation and all completed refusal pairs before any
permitted launch. Drop only command and policy events from the accepted
protocol word: neither can create a question, reply, settlement or branch.
A launch must still use the authority at its own position. -/
namespace Coder.System.OwnerTrail
open Ownership
open OwnerChallenge (taken)

@[coder_level 1] def protocol : Action → Bool
  | .edit _ | .rotate _ => false
  | _ => true

@[coder_level 1] def pair (x : Exchange) : List Action := [.send x,.response x .declined]

@[coder_level 1] def tail : Channel → List Action
  | .ready => []
  | .waiting x => [.send x]
  | .uncertain x => [.send x,.response x .unknown]
  | .due r => [.send r.source,.response r.source (.paid r)]

@[coder_level 3] def Explains (xs : List Action) (s : State) : Prop :=
  ∀ p, s.outstanding = some p → ∃ earlier cap,
    xs.filter protocol = earlier ++ [.reserve cap p.question] ++ p.refused.flatMap pair ++ tail p.channel

variable {s t : State} {xs : List Action} {a : Action}

@[coder_level 3] theorem explain_step (ok : Coherent s) (prior : Explains xs s)
    (hit : attempt s a = some t) : Explains (xs ++ [a]) t := by
  intro p e
  cases a with
  | edit i =>
    simp only [attempt,Option.some.injEq] at hit; subst t
    simpa [protocol] using prior p e
  | rotate l =>
    simp only [attempt,Option.some.injEq] at hit; subst t
    simpa [protocol] using prior p e
  | reserve cap q =>
    rw [(issued ok hit).2.2.2.2.1] at e; cases e
    exact ⟨xs.filter protocol,cap,by simp [protocol,tail]⟩
  | send x =>
    obtain ⟨o,slot,c,_,_,rfl⟩ := launched hit
    cases e
    obtain ⟨ys,cap,h⟩ := prior o slot
    exact ⟨ys,cap,by simp [h,c,protocol,tail]⟩
  | response x outcome =>
    obtain ⟨o,v,slot,c,u,rfl⟩ := observed hit
    cases e
    obtain ⟨ys,cap,h⟩ := prior o slot
    refine ⟨ys,cap,?_⟩
    cases outcome <;> simp [update] at u
    · subst p; simp [h,c,protocol,tail,pair]
    · subst p; simp [h,c,protocol,tail]
    · obtain ⟨⟨rfl,_⟩,rfl⟩ := u; simp [h,c,protocol,tail]
  | settle => rw [(posted ok hit).2.1] at e; contradiction
  | branch b g => rw [(child ok hit).2.2.2.1] at e; contradiction

@[coder_level 3] theorem explain_suffix (ok : Coherent s) (prior : Explains xs s) (ys : List Action) :
    Explains (xs ++ taken s ys) (ys.foldl Ownership.next s) := by
  induction ys generalizing xs s with
  | nil => simpa [taken] using prior
  | cons a ys ih =>
    cases hit : attempt s a with
    | none => simpa [taken,Ownership.next,hit] using ih ok prior
    | some u => simpa [taken,Ownership.next,hit] using ih (accepted ok hit).2 (explain_step ok prior hit)

@[coder_level 3] theorem chain (sel : Selection) (xs : List Action) {x : Exchange}
    (h : launch (atCut sel xs) x = some t) :
    Permit (atCut sel xs) (.send x) ∧ ∃ earlier cap, ∃ refusals : List Exchange,
      (taken (initial sel) xs).filter protocol = earlier ++ [.reserve cap x.request] ++
        refusals.flatMap pair ∧ refusals.length = x.ordinal ∧
      refusals.map Exchange.ordinal = List.range x.ordinal ∧ ∀ y ∈ refusals, y.request = x.request := by
  have ok := (history (start sel) xs).1
  have init : Explains [] (initial sel) := by simp [Explains,initial]
  obtain ⟨p,slot,c,_,cur,_⟩ := launched h
  obtain ⟨ys,cap,word⟩ := explain_suffix (start sel) init xs p slot
  obtain ⟨_,_,_,seq,qs,_⟩ := linked ok slot
  exact ⟨(accepted ok (a := .send x) h).1,ys,cap,p.refused,by simpa [c,tail,cur.1] using word,
    cur.2.symm,by rw [cur.2,seq],fun y mem => (qs y mem).trans cur.1.symm⟩

-- Start from the monitored run, not an arbitrary locally coherent journal.
-- Read the retained response at the actual cut just before settlement.
@[coder_level 3] theorem receipt (sel : Selection) (xs : List Action) (r : Answer)
    (paidHere : r ∈ (xs.foldl BindingTrail.advance (BindingTrail.startAt sel)).live.journal) :
    let ys := BindingTrail.projected (BindingTrail.startAt sel) xs
    ∃ pre mid gap rest u v t earlier cap, ∃ refusals : List Exchange,
      let reply := pre ++ .send r.source :: mid
      let book := reply ++ .response r.source (.paid r) :: gap
      ys = book ++ .settle :: rest ∧
      launch (atCut sel pre) r.source = some u ∧ Permit (atCut sel pre) (.send r.source) ∧
      observe (atCut sel reply) r.source (.paid r) = some v ∧
      post (atCut sel book) = some t ∧ t.journal = (atCut sel book).journal ++ [r] ∧
      (taken (initial sel) book).filter protocol = earlier ++ [.reserve cap r.source.request] ++
        refusals.flatMap pair ++ [.send r.source,.response r.source (.paid r)] ∧
      refusals.map Exchange.ordinal = List.range r.source.ordinal ∧
      ∀ y ∈ refusals, y.request = r.source.request := by
  intro ys
  rw [(BindingTrail.project (BindingTrail.initial_valid sel) xs).2.1] at paidHere
  obtain ⟨pre,mid,gap,rest,u,v,t,eq,hit,auth,back,save,j⟩ := provenance sel ys r paidHere
  let reply := pre ++ .send r.source :: mid
  let book := reply ++ .response r.source (.paid r) :: gap
  have ok := (history (start sel) book).1
  obtain ⟨_,_,_,p,a,e,c,req,_,j',_⟩ := posted ok save
  have same : [a] = [r] := List.append_cancel_left (j'.symm.trans j)
  cases same
  obtain ⟨_,_,_,seq,qs,cur⟩ := linked ok e
  rw [c] at cur
  obtain ⟨earlier,cap,word⟩ := explain_suffix (start sel) (xs := [])
    (by simp [Explains,initial]) book p e
  refine ⟨pre,mid,gap,rest,u,v,t,earlier,cap,p.refused,eq,hit,auth,back,save,j,?_,?_,?_⟩
  · simpa [req,c,tail,book,reply] using word
  · rw [cur.1.2,seq]
  · exact fun y mem => (qs y mem).trans req.symm

end Coder.System.OwnerTrail
