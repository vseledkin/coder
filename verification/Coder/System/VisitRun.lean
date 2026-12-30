import Coder.System.VisitOwner

/-! Process a proposal stream with separate graph, monitor and writer verdicts.
Refusing a repeated visit must not block a fresh visit or a physical retry. -/
namespace Coder.System.VisitOwner
open Ownership BindingTrail
open VisitTrail (Visit Key Event)

@[coder_level 2] inductive Decision where
  | gated
  | graph
  | writer (processed : Option Bool)
  deriving DecidableEq

@[coder_level 2] def decideAt (k : Key) (j : Joint) (e : Input) : Decision :=
  if (apply k j e).isSome then match e with
    | .graph _ => .graph
    | .writer a => .writer (verdict j.host a)
  else .gated

@[coder_level 2] def move (k : Key) (j : Joint) (e : Input) : Joint := (apply k j e).getD j

@[coder_level 2] def vmEvent : Input → List Event
  | .graph e => [e]
  | _ => []

@[coder_level 2] def hostEvent : Input → List Action
  | .writer a => [a]
  | _ => []

@[coder_level 3] def admitted (k : Key) (j : Joint) : List Input → List Input
  | [] => []
  | e :: es => (if (apply k j e).isSome then [e] else []) ++ admitted k (move k j e) es

variable {j : Joint} {k : Key}

@[coder_level 3] theorem projections (ok : Aligned k j) (xs : List Input) :
    let u := xs.foldl (move k) j
    let ys := admitted k j xs
    Aligned k u ∧ VisitTrail.run k j.vm (ys.flatMap vmEvent) = some u.vm ∧
      (ys.flatMap hostEvent).foldl advance j.host = u.host := by
  induction xs generalizing j with
  | nil => exact ⟨ok,rfl,rfl⟩
  | cons e xs ih =>
    cases h : apply k j e with
    | none => simpa [admitted,move,h] using ih ok
    | some t =>
      obtain ⟨valid,vm,writer⟩ := ih (preserve ok h)
      simp only [admitted,List.foldl_cons,move,h,Option.getD_some,Option.isSome_some,ite_true,
        List.singleton_append,List.flatMap_cons]
      refine ⟨valid,?_⟩
      cases e with
      | graph v =>
        simp [apply] at h
        obtain ⟨_,w,step,rfl⟩ := h
        simpa [hostEvent,vmEvent,VisitTrail.run,List.foldlM_cons,step] using And.intro vm writer
      | writer a =>
        simp [apply] at h
        obtain ⟨_,rfl⟩ := h
        simpa [hostEvent,vmEvent] using And.intro vm writer

@[coder_level 3] theorem payment (sel : Selection) (k : Key) (xs : List Input) :
    let u := xs.foldl (move k) (init sel)
    let ys := admitted k (init sel) xs
    let actions := ys.flatMap hostEvent
    let book := u.host.live.journal
    (ids u.host.live).Nodup ∧
    (∀ r ∈ book, ∃ v ∈ u.vm.started, r.source.request.visit = some v) ∧
    book = OwnerTrail.collect OwnerTrail.booked (initial sel) (projected (startAt sel) actions) ∧
    u.host.live.goal.meter.bill = bills book ∧
    VisitTrail.run k {} (ys.flatMap vmEvent) = some u.vm := by
  intro u ys actions book
  obtain ⟨ok,graph,sim⟩ := projections (start sel k) xs
  have b := (conserved sel actions).2.2.2.1
  change actions.foldl advance (startAt sel) = u.host at sim
  rw [sim] at b
  refine ⟨ok.2.2.1,?_,b,ok.1.1.2.1,graph⟩
  intro r mem
  exact ok.2.2.2.1 _ (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨r,mem,rfl⟩)))

-- The projection drops missing labels, so alignment must supply totality
-- before identifier uniqueness can distinguish complete journal entries.
@[coder_level 2] def producer (r : Answer) : Nat :=
  (r.source.request.visit.map Visit.id).getD 0

@[coder_level 2] theorem labels (book : List Answer)
    (all : ∀ r ∈ book, ∃ v, r.source.request.visit = some v) :
    ((book.map OwnerChallenge.question).filterMap Question.visit).map Visit.id = book.map producer := by
  induction book with
  | nil => rfl
  | cons r book ih =>
    obtain ⟨v,tag⟩ := all r (.head _)
    have rest := ih (fun x h => all x (.tail _ h))
    simp only [List.map_cons,List.filterMap_cons,OwnerChallenge.question,tag,producer,
      Option.map_some,Option.getD_some] at rest ⊢
    exact congrArg (v.id :: ·) rest

@[coder_level 3] theorem one_answer (ok : Aligned k j) {r s : Answer} {v w : Visit}
    (left : r ∈ j.host.live.journal) (right : s ∈ j.host.live.journal)
    (a : r.source.request.visit = some v) (b : s.source.request.visit = some w)
    (same : v.id = w.id) : r = s := by
  have total : ∀ x ∈ j.host.live.journal, ∃ z, x.source.request.visit = some z := by
    intro x mem
    obtain ⟨z,_,tag⟩ := ok.2.2.2.1 (OwnerChallenge.question x)
      (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨x,mem,rfl⟩)))
    exact ⟨z,tag⟩
  have unique := ok.2.2.1
  rw [ids,OwnerChallenge.asks,List.filterMap_append,List.map_append,labels _ total,
    List.nodup_append] at unique
  exact VisitTrail.by_id unique.1 left right (by simp [producer,a,b,same])

namespace Checks
open OwnerChallenge.Checks

@[coder_level 1] def enter (v : Visit) : Input := .graph (.running v)
@[coder_level 1] def exit (v : Visit) : Input := .graph (.finish ⟨v,.returned⟩)
@[coder_level 2] def play (xs : List Input) := xs.foldl (move v.key) (init sel)
@[coder_level 1] def freshVisit : Visit := {v with id := 2}
@[coder_level 1] def newQ := {qNext with visit := some freshVisit}

@[coder_level 4] theorem controls :
    let paid := enter v :: paidOnce.map Input.writer
    let second := play (paid ++ [exit v,enter freshVisit])
    let busy := play (enter v :: refused.map Input.writer)
    let rejected := Input.writer (.reserve none qNext)
    let startNew := Input.writer (.reserve none newQ)
    decideAt v.key (init sel) (.writer (.reserve none (q 0))) = .gated ∧
    (play paid).host.live.journal = [r 0] ∧
    decideAt v.key (play paid) rejected = .gated ∧
    decideAt v.key (play (paid ++ [exit v])) (enter v) = .gated ∧
    decideAt v.key second rejected = .gated ∧
    decideAt v.key second startNew = .writer (some true) ∧
    ids (move v.key second startNew).host.live = [1,2] ∧
    decideAt v.key busy (exit v) = .gated ∧
    decideAt v.key busy (.writer (.send (x 0))) = .writer (some false) ∧
    decideAt v.key busy (.writer (.send retry)) = .writer (some true) ∧
    ids (move v.key busy (.writer (.send retry))).host.live = [1] := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Checks
end Coder.System.VisitOwner
