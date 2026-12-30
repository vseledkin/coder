import Coder.System.DrawOrder

/-! Join the scheduling cut to the existing desktop over arbitrary hosts.
Reader mode is a logical projection of interruption and resynchronization,
not the Rust status field. No displayed cursor or End acknowledgment is
inferred from snapshot mode. -/
namespace Coder.System.DrawOrder
variable {S E : Type} (m : Nat → Machine S E) (cfg : Nat → Observe.Setup E)
    (i : Nat) (g : ScopeAttach.Guard)

@[coder_invariant, coder_level 3] structure Joined (s : Cut) (d : Selection.State S) : Prop where
  sound : Sound s
  safe : Selection.Valid m d
  known : 0 < i ∧ i ≤ d.desk.count
  live : (d.lanes i).2.link = .live
  aligned : (d.lanes i).2.feed.reader.mode = mode s

@[coder_level 1] def action (s : Cut) (e : Event) : List (Selection.Action E) :=
  (command g s e).toList.map fun c => .feed i (.viewer c)

@[coder_level 2] def update (d : Selection.State S) (s : Cut) (e : Event) :=
  match command g s e with
  | none => d
  | some c => Selection.put d i ((d.lanes i).1,
      Observe.control (cfg i).capacity (cfg i).run (d.lanes i).2 c)

@[coder_level 2] theorem frame (d : Selection.State S) (s : Cut) (e : Event) :
    let t := update cfg i g d s e
    t.desk = d.desk ∧ Selection.hosts t = Selection.hosts d ∧
    ∀ j, j ≠ i → t.lanes j = d.lanes j := by
  unfold update; split
  · exact ⟨rfl,rfl,fun _ _ => rfl⟩
  · refine ⟨rfl,?_,fun j ne => by simp [Selection.put,ne]⟩
    funext j; by_cases eq : j = i <;> simp [Selection.hosts,Selection.put,eq]

variable {s t : Cut} {e : Event} {d : Selection.State S}

@[coder_level 3] theorem preserve (base : ∀ j, Safe (m j)) (accepted : ScopeAttach.admit g = true)
    (v : Joined m i s d) (edge : step i d.desk.count s e = some t) :
    let u := update cfg i g d s e
    Permit s e t ∧ Joined m i t u ∧ Selection.Trace m cfg d (action i g s e) u := by
  obtain ⟨ok,allow⟩ := policy v.sound edge
  have h := change g v.sound edge
  refine ⟨allow,?_,?_⟩
  · cases cmd : command g s e with
    | none =>
      rw [cmd] at h
      exact ⟨ok,by simpa [update,cmd] using v.safe,by simpa [update,cmd] using v.known,
        by simpa [update,cmd] using v.live,by simp [update,cmd,v.aligned,show mode t = mode s from h]⟩
    | some c =>
      rw [cmd] at h
      have hit : Selection.Step m cfg d (.feed i (.viewer c)) (update cfg i g d s e) := by
        simp only [update,cmd]; exact Selection.at_lane m cfg (.viewer c)
      have valid := ((Selection.safe m cfg base).transition _ _ _ v.safe hit).2
      refine ⟨ok,valid,by rw [(frame cfg i g d s e).1];exact v.known,?_,?_⟩
      · cases c <;> simp [update,cmd,Selection.put,Observe.control,Observe.attach,v.live]
      · cases c with
        | disconnect => simp [update,cmd,Selection.put,Observe.control,v.live,show mode t = .offline from h,ScopeStream.close]
        | reconnect key =>
          change key = g ∧ mode s = .offline ∧ mode t = .snapshot at h
          obtain ⟨rfl,src,dst⟩ := h
          simp [update,cmd,Selection.put,Observe.control,v.live,v.aligned,src,dst,accepted,ScopeStream.reconnect]
        | _ => contradiction
  · cases cmd : command g s e with
    | none => simp only [action,update,cmd]; exact .nil
    | some c =>
      simp only [action,update,cmd]
      exact .cons (e := (Selection.Action.feed i (.viewer c) : Selection.Action E)) (Selection.at_lane m cfg (.viewer c)) .nil

-- Keep all peer and desktop events. The host-visible script contains
-- only the actual commands to the existing observer layer.
@[coder_level 2] inductive Flow (i : Nat) (g : ScopeAttach.Guard) (n : Nat) : Cut → List Event → Cut → List (Selection.Action E) → Prop
  | nil {s : Cut} : Flow i g n s [] s []
  | cons {s u t : Cut} {a : Event} {es xs : _} (h : step i n s a = some u) (right : Permit s a u)
      (rest : Flow i g n u es t xs) : Flow i g n s (a :: es) t (action i g s a ++ xs)

@[coder_level 3] theorem history (base : ∀ j, Safe (m j)) (accepted : ScopeAttach.admit g = true)
    {es : List Event} (v : Joined m i s d) (path : es.foldlM (step i d.desk.count) s = some t) :
    ∃ u xs, Flow i g d.desk.count s es t xs ∧ Joined m i t u ∧
      Selection.Trace m cfg d xs u ∧ u.desk = d.desk ∧ Selection.hosts u = Selection.hosts d ∧
      ∀ j, j ≠ i → u.lanes j = d.lanes j := by
  have glue {a b c : Selection.State S} {l r} (x : Selection.Trace m cfg a l b)
      (y : Selection.Trace m cfg b r c) : Selection.Trace m cfg a (l ++ r) c := by
    induction x with
    | nil => exact y
    | cons h _ ih => exact .cons h (ih y)
  induction es generalizing s d with
  | nil =>
    simp at path; subst t
    exact ⟨d,[],.nil,v,.nil,rfl,rfl,fun _ _ => rfl⟩
  | cons a es ih =>
    cases edge : step i d.desk.count s a with
    | none => simp [List.foldlM,edge] at path
    | some z =>
      simp [List.foldlM,edge] at path
      obtain ⟨permit,valid,left⟩ := preserve m cfg i g base accepted v edge
      obtain ⟨desk,host,other⟩ := frame cfg i g d s a
      obtain ⟨u,xs,flow,good,right,stable,fixed,rest⟩ := ih valid (by rw [desk];exact path)
      rw [desk] at flow
      exact ⟨u,_,.cons edge permit flow,good,glue left right,stable.trans desk,fixed.trans host,
        fun j ne => (rest j ne).trans (other j ne)⟩

end Coder.System.DrawOrder
