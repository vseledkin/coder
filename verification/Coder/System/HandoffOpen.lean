import Coder.System.PermissionHistory

/-! One new external selection from a parked native chat (no existing agent).
The listing row is already typed as external by the caller. All labels are
synthetic. Samples are observations at the indicated cuts, not a lease.
The effect projection is limited to launch and peer receipt of session/new;
it does not model all ACP frames, process privileges, or tool effects. -/
namespace Coder.System.HandoffOpen

@[coder_level 1] structure Listing where
  revision : Nat
  models : List Nat

-- A valid session/new response and the client's resulting model selection.
-- None covers failure to establish a current model. Membership is independent.
@[coder_level 1] structure Live where
  session : Nat
  offered : List Nat
  current : Option Nat

-- Evidence of a read is supplied, never deduced from a successful enqueue.
-- A valid reply here assumes a cooperating peer that read the request.
@[coder_level 1] inductive Opening where
  | notLaunched
  | launched
  | readOnly
  | reply (peer : Live)

@[coder_level 2] structure Attempt where
  row : Discovery.Row
  project : Nat -- path label, not the underlying directory object
  eligible : Bool -- command matches; no session program, --no-bash or cap
  selection : Listing
  yes : Bool
  dialog : Listing -- resample after the dialog, before opening
  opening : Opening
  after : Listing -- only consulted on live agreement

@[coder_level 1] def fresh (r : Discovery.Row) (l : Listing) : Bool :=
  decide (r.1.2 = l.revision ∧ r.2 ∈ l.models)

@[coder_level 1] def agrees (model : Nat) (p : Live) : Bool :=
  decide (model ∈ p.offered ∧ p.current = some model)

@[coder_level 0] inductive Block where
  | ineligible | selection | declined | dialog
  deriving DecidableEq

@[coder_level 1] def guard (a : Attempt) : Option Block :=
  if !a.eligible then some .ineligible
  else if !fresh a.row a.selection then some .selection
  else if !a.yes then some .declined
  else if !fresh a.row a.dialog then some .dialog
  else none

@[coder_level 1] theorem allowed (a : Attempt) : guard a = none ↔
    a.eligible = true ∧ fresh a.row a.selection = true ∧ a.yes = true ∧
    fresh a.row a.dialog = true := by
  simp [guard]; grind

@[coder_level 0] inductive Exposure where
  | launch (project : Nat)
  | sessionNew (project : Nat)
  deriving DecidableEq

@[coder_level 1] inductive Outcome where
  | blocked (why : Block)
  | failedLaunch | beforeRead | noSession
  | mismatch (session : Nat)
  | stale (session : Nat)
  | installed (session : Nat)
  deriving DecidableEq

@[coder_level 1] structure Report where
  outcome : Outcome
  effects : List Exposure
  deriving DecidableEq

@[coder_level 1] def both (a : Attempt) : List Exposure :=
  [.launch a.project,.sessionNew a.project]

-- Only the final check installs. Errors after launch do not undo exposure.
@[coder_level 2] def run (a : Attempt) : Report :=
  match guard a with
  | some why => ⟨.blocked why,[]⟩
  | none => match a.opening with
    | .notLaunched => ⟨.failedLaunch,[]⟩
    | .launched => ⟨.beforeRead,[.launch a.project]⟩
    | .readOnly => ⟨.noSession,both a⟩
    | .reply p =>
      if !agrees a.row.2 p then ⟨.mismatch p.session,both a⟩
      else if !fresh a.row a.after then ⟨.stale p.session,both a⟩
      else ⟨.installed p.session,both a⟩

-- Independent ordered disclosure specification: launch precedes read,
-- the two projected events name the same path, not a physical identity.
@[coder_invariant, coder_level 2] def Ordered (a : Attempt) (xs : List Exposure) : Prop :=
  (xs = [] ∨ xs = [.launch a.project] ∨ xs = both a) ∧
  (xs ≠ [] ↔ guard a = none ∧ a.opening ≠ .notLaunched) ∧
  (xs = both a ↔ guard a = none ∧ (a.opening = .readOnly ∨ ∃ p, a.opening = .reply p))

@[coder_level 2] theorem ordered (a : Attempt) : Ordered a (run a).effects := by
  cases g : guard a with
  | some why => simp [Ordered,run,g,both]
  | none =>
    cases h : a.opening with
    | notLaunched | launched | readOnly => simp [Ordered,run,g,h,both]
    | reply p =>
      cases ok : agrees a.row.2 p <;> cases fin : fresh a.row a.after <;>
        simp [Ordered,run,g,h,ok,fin,both]

@[coder_level 2] theorem exposed (a : Attempt) : (run a).effects ≠ [] ↔
    a.eligible = true ∧ a.row.1.2 = a.selection.revision ∧ a.row.2 ∈ a.selection.models ∧
    a.yes = true ∧ a.row.1.2 = a.dialog.revision ∧ a.row.2 ∈ a.dialog.models ∧
    a.opening ≠ .notLaunched := by
  rw [(ordered a).2.1,allowed]; simp [fresh,and_assoc]

-- The final sample may determine installation, never past disclosure.
@[coder_level 2] theorem irreversible (a : Attempt) (last : Listing) :
    (run {a with after := last}).effects = (run a).effects := by
  have same : guard {a with after := last} = guard a := rfl
  simp only [run,same,both]
  split
  · rfl
  · split
    · rfl
    · rfl
    · rfl
    · split
      · rfl
      · split <;> split <;> rfl

-- Independent pre-final requirements, including both earlier listings.
@[coder_level 2] def Ready (a : Attempt) (sid : Nat) : Prop :=
  a.eligible = true ∧ a.row.1.2 = a.selection.revision ∧ a.row.2 ∈ a.selection.models ∧
  a.yes = true ∧ a.row.1.2 = a.dialog.revision ∧ a.row.2 ∈ a.dialog.models ∧
  ∃ p, a.opening = .reply p ∧ p.session = sid ∧ a.row.2 ∈ p.offered ∧ p.current = some a.row.2

@[coder_level 2] theorem ready (a : Attempt) (sid : Nat) : Ready a sid ↔
    guard a = none ∧ ∃ p, a.opening = .reply p ∧ p.session = sid ∧ agrees a.row.2 p = true := by
  simp [Ready,allowed,fresh,agrees,and_assoc]

@[coder_level 2] theorem agreement (a : Attempt) (sid : Nat) :
    Ready a sid ↔ (run a).outcome = .stale sid ∨ (run a).outcome = .installed sid := by
  rw [ready]
  cases g : guard a with
  | some why => simp [run,g]
  | none =>
    cases h : a.opening with
    | notLaunched | launched | readOnly => simp [run,g,h]
    | reply p =>
      cases ok : agrees a.row.2 p <;> cases fin : fresh a.row a.after <;> simp [run,g,h,ok,fin]

@[coder_level 2] theorem finalCut {a : Attempt} {sid : Nat} (live : Ready a sid) :
    run a = ⟨if fresh a.row a.after then .installed sid else .stale sid,both a⟩ := by
  obtain ⟨ok,p,peer,rfl,model⟩ := (ready _ _).mp live
  cases fin : fresh a.row a.after <;> simp [run,ok,peer,model,fin]

@[coder_level 2] theorem installed (a : Attempt) (sid : Nat) :
    (run a).outcome = .installed sid ↔ Ready a sid ∧
      a.row.1.2 = a.after.revision ∧ a.row.2 ∈ a.after.models := by
  by_cases ok : Ready a sid
  · rw [finalCut ok]; simp [fresh,ok]
  · exact iff_of_false (fun h => ok ((agreement a sid).mpr (.inr h))) (fun h => ok h.1)

-- AgentPicker counts one prior probe and one selected session, not failed
-- attempts, failed negotiations, or every peer read of session/new.
@[coder_level 2] def picker (a : Attempt) (native : List Nat) : AgentPicker.State :=
  match (run a).outcome with
  | .installed _ => AgentPicker.start {native} a.row a.after.revision a.after.models a.yes
  | _ => {native}

@[coder_level 2] theorem parked (a : Attempt) (native : List Nat) :
    (picker a native).native = native ∧ (picker a native).prompts = [] := by
  unfold picker; split
  · unfold AgentPicker.start; split <;> exact ⟨rfl,rfl⟩
  · exact ⟨rfl,rfl⟩

@[coder_level 3] def route (a : Attempt) (native : List Nat) (sid : Nat) : PermissionLoop.Route :=
  ⟨native,a.row.2,sid⟩

-- Project the actual picker, rather than granting a synthetic initial state.
@[coder_level 3] def access (a : Attempt) (native : List Nat) :
    Option (PermissionLoop.Route × PermissionLoop.State) :=
  match (run a).outcome with
  | .installed sid => some (route a native sid,{picker := picker a native})
  | _ => none

variable {a : Attempt} {sid : Nat} {native : List Nat}

@[coder_level 3] theorem bridge (hit : (run a).outcome = .installed sid) (native : List Nat) :
    let r := route a native sid
    (run a).effects = both a ∧ picker a native = (PermissionLoop.initial r).picker ∧
      access a native = some (r,PermissionLoop.initial r) := by
  obtain ⟨ok,rev,mem⟩ := (installed a sid).mp hit
  have yes := ((allowed a).mp ((ready a sid).mp ok).1).2.2.1
  intro r
  have eq : picker a native = (PermissionLoop.initial r).picker := by
    simp [picker,hit,PermissionLoop.initial,AgentPicker.start,rev,mem,yes,r,route]
  refine ⟨by rw [finalCut ok],eq,?_⟩
  simp only [access,hit,eq]; rfl

@[coder_level 3] theorem selected {r : PermissionLoop.Route} {s : PermissionLoop.State} :
    access a native = some (r,s) ↔ (run a).outcome = .installed r.session ∧
      r.native = native ∧ r.model = a.row.2 ∧ s = PermissionLoop.initial r := by
  constructor
  · intro h
    unfold access at h
    split at h
    · rename_i i hit
      rw [(bridge hit native).2.1] at h
      cases h
      exact ⟨hit,rfl,rfl,rfl⟩
    · contradiction
  · rintro ⟨hit,park,model,rfl⟩
    have eq : route a native r.session = r := by unfold route; rw [← park,← model]
    have h := (bridge hit native).2.2
    rw [eq] at h; exact h

@[coder_level 3] theorem denied (no : ∀ i, (run a).outcome ≠ .installed i) (native : List Nat) :
    picker a native = {native} ∧ access a native = none := by
  cases h : (run a).outcome with
  | installed i => exact (no i h).elim
  | _ => simp [picker,access,h]

-- Compare a loss of exactly the same listing at two cuts of the same
-- otherwise viable choice. The late failure cannot retract either exposure.
@[coder_level 3] theorem contrast (live : Ready a sid) (lost : Listing)
    (bad : fresh a.row lost = false) (native : List Nat) :
    let early := {a with dialog := lost}
    let late := {a with after := lost}
    run early = ⟨.blocked .dialog,[]⟩ ∧ run late = ⟨.stale sid,both a⟩ ∧
    (run early).effects.length < (run late).effects.length ∧
    picker early native = picker late native ∧ picker late native = {native} ∧
    access early native = none ∧ access late native = none := by
  intro early late
  obtain ⟨eligible,first,yes,_⟩ := (allowed a).mp ((ready a sid).mp live).1
  have before : run early = ⟨.blocked .dialog,[]⟩ := by
    simp [early,run,guard,eligible,first,yes,bad]
  have after : run late = ⟨.stale sid,both a⟩ := by
    have ok : Ready late sid := live
    rw [finalCut ok]; simp [late,bad,both]
  simp [picker,access,before,after,both]

-- Access is needed even for an empty continuation. Additional requirements
-- for a real prompt (current revision, eligibility and prepare) are external.
@[coder_level 3] def resume (a : Attempt) (native : List Nat) (es : List PermissionLoop.Event) :=
  (access a native).bind fun p => PermissionLoop.run p.1 p.2 es

@[coder_level 3] theorem continuation {es : List PermissionLoop.Event} {t : PermissionLoop.State} :
    resume a native es = some t ↔ ∃ i, (run a).outcome = .installed i ∧
      PermissionLoop.run (route a native i) (PermissionLoop.initial (route a native i)) es = some t := by
  constructor
  · intro h
    cases acc : access a native with
    | none => simp [resume,acc] at h
    | some p =>
      rcases p with ⟨r,s⟩
      obtain ⟨hit,park,model,rfl⟩ := selected.mp acc
      have eq : route a native r.session = r := by unfold route; rw [← park,← model]
      exact ⟨r.session,hit,by rw [eq]; simpa [resume,acc] using h⟩
  · rintro ⟨i,hit,path⟩
    simpa [resume,(bridge hit native).2.2] using path

@[coder_level 3] theorem frame {es : List PermissionLoop.Event} {t : PermissionLoop.State}
    (path : resume a native es = some t) :
    t.picker.native = native ∧ t.picker.agent = some a.row.2 ∧
    ∃ i, Ready a i ∧ fresh a.row a.after = true ∧ PermissionLoop.Valid (route a native i) t := by
  obtain ⟨i,hit,h⟩ := continuation.mp path
  have ok := (PermissionLoop.safe _).reachable ((PermissionLoop.execution h).reachable (.start rfl))
  obtain ⟨live,last⟩ := (installed a i).mp hit
  exact ⟨ok.1,ok.2.1,i,live,by simp [fresh,last],ok⟩

-- An actual permission at the head of the accepted queue belongs to the
-- installed session if affirmative. This is not a claim of peer delivery.
@[coder_level 3] theorem approval {es : List PermissionLoop.Event} {t : PermissionLoop.State}
    {p : PermissionLoop.Packet} {ps : List PermissionLoop.Packet} {optionId : Nat}
    (path : resume a native es = some t) (head : t.queued = p :: ps)
    (yes : p.decision = .selected .allow optionId) :
    ∃ i, (run a).outcome = .installed i ∧ p.question.session = .valid i ∧
      p.yes = true ∧ PermissionChoice.Offered p.question.request .allow optionId ∧
      ∃ pre mid post, es = pre ++ .issue p.question :: (mid ++ .answer p.yes :: post) := by
  obtain ⟨i,hit,h⟩ := continuation.mp path
  obtain ⟨_,_,pre,mid,post,_,_,cut,_,_,_,_,_,ok⟩ := PermissionLoop.at_read h head
  obtain ⟨_,session,offer,choice⟩ := ok optionId yes
  exact ⟨i,hit,session,choice,offer,pre,mid,post,cut⟩

-- Physical recipient labels are independent environmental data in this
-- model. The controller does not learn them from a revision or ACP id.
@[coder_level 0] structure Recipient where
  account : Nat
  executable : Nat
  directory : Nat
  deriving DecidableEq

@[coder_level 1] def audit (a : Attempt) (x : Recipient) : List (Exposure × Recipient) :=
  (run a).effects.map (fun e => (e,x))

-- Relational negative control: holding all controller inputs fixed does not
-- force recipient equality, even after every installation guard passed.
@[coder_level 2] theorem unbound (hit : (run a).outcome = .installed sid)
    (x y : Recipient) (different : x ≠ y) :
    audit a x ≠ audit a y ∧ (audit a x).map Prod.fst = (audit a y).map Prod.fst ∧
    (audit a x).map Prod.fst = both a := by
  have effects : (run a).effects = both a := by rw [finalCut ((installed a sid).mp hit).1]
  simp [audit,effects,both,different]

namespace Controls

@[coder_level 2] def choice : Attempt :=
  ⟨((4,8),3),12,true,⟨8,[3,5]⟩,true,⟨8,[3]⟩,.reply ⟨17,[5,3],some 3⟩,⟨8,[5,3]⟩⟩

-- Same ID on a revised listing, same revision without that ID, and a
-- peer that does not confirm the requested model are independent failures.
@[coder_level 2] theorem cuts :
    let lost : Listing := ⟨9,[3]⟩
    let empty : Listing := ⟨8,[5]⟩
    run {choice with eligible := false} = ⟨.blocked .ineligible,[]⟩ ∧
    run {choice with selection := lost} = ⟨.blocked .selection,[]⟩ ∧
    run {choice with selection := empty} = ⟨.blocked .selection,[]⟩ ∧
    run {choice with yes := false} = ⟨.blocked .declined,[]⟩ ∧
    run {choice with dialog := lost} = ⟨.blocked .dialog,[]⟩ ∧
    run {choice with dialog := empty} = ⟨.blocked .dialog,[]⟩ ∧
    run {choice with opening := .notLaunched} = ⟨.failedLaunch,[]⟩ ∧
    run {choice with opening := .launched} = ⟨.beforeRead,[.launch 12]⟩ ∧
    run {choice with opening := .readOnly} = ⟨.noSession,[.launch 12,.sessionNew 12]⟩ ∧
    run {choice with opening := .reply ⟨17,[5],some 3⟩} = ⟨.mismatch 17,both choice⟩ ∧
    run {choice with opening := .reply ⟨17,[3],some 5⟩} = ⟨.mismatch 17,both choice⟩ ∧
    run {choice with after := lost} = ⟨.stale 17,both choice⟩ ∧
    run {choice with after := empty} = ⟨.stale 17,both choice⟩ ∧
    run choice = ⟨.installed 17,both choice⟩ := by decide

-- One selected connection; no prompt after a stale final check. Equal
-- text labels may be submitted explicitly despite the native list frame.
@[coder_level 3] theorem prompt :
    let n := [20,21]
    let stale := {choice with after := ⟨9,[3]⟩}
    let live := resume choice n [.prompt 20]
    access stale n = none ∧ resume stale n [] = none ∧ resume stale n [.prompt 20] = none ∧
    (picker stale n).sessions = 1 ∧ (picker choice n).sessions = 2 ∧
    (access choice n).map (fun rs => (rs.1.model,rs.1.session)) = some (3,17) ∧
    live.map (fun t => (t.picker.native,t.picker.prompts,t.phase)) = some (n,[20],.live) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

@[coder_level 2] theorem swapped :
    let x : Recipient := ⟨1,2,3⟩
    ∀ y ∈ [Recipient.mk 4 2 3,⟨1,5,3⟩,⟨1,2,6⟩],
      audit choice x ≠ audit choice y ∧
      (audit choice x).map Prod.fst = (audit choice y).map Prod.fst := by
  intro x y mem
  have ne : x ≠ y := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl|rfl <;> decide
  have h := unbound (a := choice) (sid := 17) rfl x y ne
  exact ⟨h.1,h.2.1⟩

end Controls
end Coder.System.HandoffOpen
