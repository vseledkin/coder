import Coder.System.ForcedAuthority
import Coder.System.ViewPairs
import Coder.System.GoalAuthority

/-! A comparison, not a refinement assumption. The active history in
ForcedGoal changes at install. ViewPairs instead archives Full in place.
Roles below forget text, not call IDs. A distinct envelope key is needed
when asking about literal recall rather than pair recovery. -/
namespace Coder.System.ViewBoundary
open ForcedGoal
open ActiveReplay (summary)

-- Only used to project Connection.events. The text labels have no authority.
@[coder_level 0] def role : Item → Connection.Item
  | .opening | .summaryPrompt | .wrapped _ => .user 0
  | .marked | .note _ => .answer 0
  | .call i => .call i
  | .output i _ _ => .result i

-- A head-only canonical splice preserves even an unfinished suffix. No
-- well-formedness or uniqueness hypothesis on calls in that suffix.
@[coder_level 3] theorem splice (s : State) (text : String) (tail : List Item)
    (started : s.started = true) (fresh : s.replaced = false)
    (head : s.history = .opening :: tail) :
    let t := install s text
    t.history = .wrapped text :: tail ∧
    Lifecycle.key t.joint.localState = Lifecycle.key s.joint.localState ∧
    t.joint.localState.pending = s.joint.localState.pending ∧
    (t.joint.localState.goal.map (·.objective)) = s.joint.localState.goal.map (·.objective) ∧
    t.postings = s.postings ++ [(3,summary)] ∧
    t.joint.meter.bill = Accounting.record s.joint.meter.bill summary.call ∧
    ∀ id, Connection.events id (Connection.convert (t.history.map role)) =
      Connection.events id (s.history.map role) := by
  intro t
  have act : t.joint = SummaryCut.post s.joint summary := by simp [t,install,started,fresh]
  have cut : t.history = .wrapped text :: tail := by simp [t,install,started,fresh,head]
  have same := SummaryCut.identity s.joint summary
  refine ⟨cut,by rw [act]; exact same.1,by rw [act]; exact same.2.1,?_,?_,?_,?_⟩
  · rw [act]; unfold SummaryCut.post; split
    · simp only [Option.map_map]; congr 1; funext g
      simp only [Function.comp_apply,Coder.Goal.settle]; split <;> rfl
    · rfl
  · simp [t,install,started,fresh]
  · rw [act]; exact (SummaryCut.ledger s.joint summary).1
  · intro id; rw [Connection.slots,cut,head]; rfl

@[coder_level 3] theorem before (mode : Nat) :
    let s := overflow (readBefore mode)
    s.started = true ∧ s.replaced = false ∧
    s.history = [.opening,.marked,.call 1,.output 1 9 27] := by
  intro s
  have first : s.started = true := by
    rcases mark mode with h|h <;> simp only [s,overflow,h] <;> rfl
  exact ⟨first,rfl,rfl⟩

-- The concrete replay gains an accounted summary, not a new main turn.
-- Compare a tool batch at the actual post-install cut to the host grant.
@[coder_level 3] theorem bridge (mode : Nat) (text : String)
    (grants : BashGrants.Grants) (pick : BashGrants.Selection) :
    let s := overflow (readBefore mode)
    let t := install s text
    let tools := SigilGoal.offer (Lifecycle.active t.joint.localState) (BashGrants.enabled grants pick)
    Outcome t ∧ view t = t.history ∧
    Lifecycle.key t.joint.localState = Lifecycle.key s.joint.localState ∧
    t.postings = s.postings ++ [(3,summary)] ∧
    (Pairs.scan (Connection.events 1 (Connection.convert ((view t).map role)))).slots = [.saved] ∧
    SigilGoal.Tool.read ∈ tools ∧
    (∀ batch, SigilGoal.Tool.shell ∈ batch → SigilGoal.accepts tools batch →
      BashGrants.enabled grants pick = true) := by
  intro s t tools
  obtain ⟨started,fresh,head⟩ := before mode
  obtain ⟨cut,key,_,_,paid,_,events⟩ := splice s text _ started fresh head
  obtain ⟨image,out⟩ := trusted mode text
  have on : Lifecycle.active t.joint.localState = true := by
    unfold Lifecycle.active; rw [out.1]; rfl
  refine ⟨out,image.trans cut.symm,key,paid,?_,?_,?_⟩
  · rw [image.trans cut.symm,events 1,head]; rfl
  · simp [tools,on,SigilGoal.offer]
  · intro batch mixed accepted
    have present := List.all_eq_true.mp accepted SigilGoal.Tool.shell mixed
    exact (SigilGoal.no_shell_escalation _ _).mp (by simpa using present)

-- Same recovered slot does not imply the same user barrier word. The
-- Marked note is an assistant message, not the original user message.
@[coder_level 3] theorem marked_gap :
    let s := readBefore 2
    let full := Connection.events 1 (s.history.map role)
    let projected := Connection.events 1 ((view s).map role)
    full = [.prompt,.call,.result] ∧ projected = [.call,.result] ∧
    (Pairs.scan full).slots = (Pairs.scan projected).slots ∧ full ≠ projected := by
  decide +kernel

-- Do not silently identify the opening with untrusted summary prose. The
-- literal pin policy rejects this splice, even with an arbitrary split of
-- protected rows between the selectable prefix and the fixed tail.
open ViewPairs (Catalog Offer attempt pins protect render load refs size)

@[coder_level 3] theorem pin_conflict (c : Catalog) (s : ViewPairs.State) (o : Offer)
    (mode limit : Nat) (text : String) (code : Item → Nat)
    (distinct : code (.wrapped text) ≠ code .opening)
    (pinned : protect c (code .opening) = true)
    (source : ViewPairs.selected s ++ c.tail = (readBefore mode).history.map code)
    (target : o.proposed ++ c.tail = (install (overflow (readBefore mode)) text).history.map code) :
    attempt c s limit (.compact o) = (s,none) := by
  apply ViewPairs.bad_summary
  intro same
  have equal : pins c (o.proposed ++ c.tail) = pins c (ViewPairs.selected s ++ c.tail) := by
    unfold pins at *; rw [List.filter_append,List.filter_append,same]
  obtain ⟨started,fresh,head⟩ := before mode
  have cut := (splice _ text _ started fresh head).1
  change (readBefore mode).history = _ at head
  rw [target,source,cut,head] at equal
  simp only [pins,List.map_cons,List.filter_cons,pinned,↓reduceIte] at equal
  split at equal
  · exact distinct (List.cons.inj equal).1
  · have lengths := congrArg List.length equal
    simp at lengths

-- Exact fit at the *archived* source size. No premise of successful
-- recall. A smaller budget cannot publish the shorter current summary
-- under the original-evidence label, nor burn the unused recall latch.
@[coder_level 3] theorem archived (c : Catalog) (s : ViewPairs.State) (o : Offer)
    (limit room : Nat) (image : List CoreContext.Item)
    (fresh : s.recalled = false) (hit : (attempt c s limit (.compact o)).2 = some image) :
    let t := (attempt c s limit (.compact o)).1
    let raw := (s.full ++ c.tail).map (load c)
    attempt c t room (.recall true) = if size raw ≤ room then
        ({t with view := .full, recalled := true},some raw) else (t,none) := by
  intro t raw
  have approved : ViewPairs.compact c s limit o = some t := (ViewPairs.issued c hit).1
  obtain ⟨_,_,_,_,_,_,full,latch,_⟩ := ViewPairs.replaced c approved
  have may : SigilProjection.mayRecall t.recalled true = true := by rw [latch,fresh]; rfl
  have exactView : render c {t with view := .full,recalled := true} = raw := by
    simp [render,ViewPairs.front,ViewPairs.selected,raw,full]
  simp only [attempt,ViewPairs.plan,may,↓reduceIte,exactView]

-- Even if opening is not pinned, an archive-preserving compaction cannot
-- implement recall by returning the rewritten canonical source instead.
@[coder_level 3] theorem changed_source (c : Catalog) (s : ViewPairs.State) (o : Offer)
    (mode limit room : Nat) (text : String) (code : Item → Nat)
    (distinct : code (.wrapped text) ≠ code .opening)
    (source : s.full ++ c.tail = (readBefore mode).history.map code)
    (image replay : List CoreContext.Item) (fresh : s.recalled = false)
    (hit : (attempt c s limit (.compact o)).2 = some image)
    (returned : (attempt c (attempt c s limit (.compact o)).1 room (.recall true)).2 = some replay) :
    refs replay ≠ (install (overflow (readBefore mode)) text).history.map code := by
  rw [archived c s o limit room image fresh hit] at returned
  split at returned
  · cases returned
    obtain ⟨started,unused,head⟩ := before mode
    have cut := (splice _ text _ started unused head).1
    change (readBefore mode).history = _ at head
    rw [ViewPairs.load_refs,source,head,cut,List.map_cons,List.map_cons]
    intro same
    exact distinct (List.cons.inj same).1.symm
  · contradiction

-- No change of envelope numbering can recover this particular missing
-- barrier if the two encodings faithfully report the normalized events.
@[coder_level 3] theorem marked_not_preserved (c : Catalog) (initial : List Nat)
    (out : List CoreContext.Item)
    (raw : ViewPairs.events c 1 (initial ++ c.tail) =
      Connection.events 1 ((readBefore 2).history.map role))
    (shown : ViewPairs.events c 1 (refs out) =
      Connection.events 1 ((view (readBefore 2)).map role)) :
    ¬ ViewPairs.Preserved c initial out := by
  intro safe
  exact marked_gap.2.2.2 (raw.symm.trans ((safe.2.2 1).1.symm.trans shown))

-- Existing observable at the first main after installation. The old
-- authoritative output is a historical reading of 27, not the new 123.
-- The objective label and the non-escalation bit do not encode revision.
@[coder_level 3] theorem observation (mode : Nat) (text : String) :
    let s := overflow (readBefore mode)
    let t := install s text
    let r := row mode 3 t
    view t = [.wrapped text,.marked,.call 1,.output 1 9 27] ∧
    Lifecycle.key t.joint.localState = Lifecycle.key s.joint.localState ∧
    r[15]? = some 1 ∧ r[16]? = some 1 ∧ r[22]? = some 1 ∧ r[23]? = some 123 ∧
    r[24]? = some 1 ∧ r[25]? = some 2 ∧ r[26]? = some 3 ∧ r[27]? = some 2 ∧
    r[29]? = some 0 := by
  intro s t r
  obtain ⟨started,fresh,head⟩ := before mode
  refine ⟨(trusted mode text).1,(splice s text _ started fresh head).2.1,?_⟩
  unfold r t s
  rw [field mode text]
  rcases mark mode with h|h <;> rw [h] <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- Launch identity is not the changing issuance ordinal. No claim that
-- the host retains a usable permission slot after completion.
@[coder_level 3] theorem incarnation (mode : Nat) (text : String) :
    let s := overflow (readBefore mode)
    let t := install s text
    let d := accept t 4 ActiveReplay.last .read
    let e := accept d 5 endBill (.update .complete)
    let token := Goal.identity s.joint.localState
    token = ⟨17,1,1⟩ ∧ Goal.identity t.joint.localState = token ∧
    Goal.identity d.joint.localState = token ∧ Goal.identity e.joint.localState = token ∧
    d.history = t.history ++ [.call 4,.output 4 9 157] ∧
    e.joint.localState.goal = some ⟨9,.complete,some 300,184,3⟩ := by
  intro s t d e token
  have out := (trusted mode text).2
  let base := install (overflow (readBefore 0)) ""
  have rel : Related t base := by
    unfold t s; rw [field mode text]; exact ⟨rfl,rfl⟩
  have read := (same rel 4 ActiveReplay.last .read).1
  have close := (same read 5 endBill (.update .complete)).1
  have known : token = ⟨17,1,1⟩ := rfl
  refine ⟨known,?_,?_,?_,out.2.1,out.2.2.1⟩
  · rw [rel.1,known]; rfl
  · unfold d; rw [read.1,known]; unfold base; decide +kernel
  · unfold e d; rw [close.1,known]; unfold base; decide +kernel

end Coder.System.ViewBoundary
