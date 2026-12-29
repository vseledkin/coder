import Coder.System.CommandText
import Coder.System.TerminalRecheck

/-! One fresh reviewed terminal binding. Idle dialog history only, with no
selection change or unrelated editor activity inside a dialog. The lease,
canonical identities, trust table, frames and authenticated event tags are
external inputs. No simulated native grant write or graph self-enrollment. -/
namespace Coder.System.Authority.Enroll
open SigilTerminalGuard (Request admit)
open SigilTerminalAgent (fresh tools)

-- The direct route is a profile restriction, not implied by `responses`.
-- The launch directory is compared with the selected workspace, not the lock.
@[coder_level 2] structure Host where
  request : Request
  binding : Ownership.Binding
  path : Nat
  connection : Nat
  route : Connection.Route
  saved : BashGrants.Grants
  cwd : Nat
  directory : LockIdentity.Identity
  direct : Bool
  launch : Bool
  interactive : Bool

@[coder_level 2] def eligible (h : Host) : Bool :=
  admit h.request && h.launch && h.interactive && h.direct &&
    h.route.protocol == .responses && h.cwd == h.binding.workspace.cwd &&
    h.directory == h.binding.workspace.directory

@[coder_level 3] theorem admitted {h : Host} (ok : eligible h) :
    let r := h.request
    r.tty ∧ ¬r.plain ∧ r.fresh ∧ ¬r.locked ∧ r.oneHost ∧ ¬r.editorTools ∧
    r.reviewed ∧ r.declared ∧ r.bash ∧ r.full ∧ r.responses ∧ 0 < r.limit ∧ r.limit ≤ 65536 := by
  simp only [eligible,Bool.and_eq_true] at ok
  exact SigilTerminalGuard.explicit _ ok.1.1.1.1.1.1

@[coder_level 2] def start (h : Host) : CommandText.State :=
  let k := h.binding.root.record
  ⟨fresh .graph k h.saved,{key := k},false⟩

-- The sampled check belongs to the opening /tools command. A failed read,
-- missing sample or cancelled dialog supplies no open menu. Only successful
-- dialog/set_bash outcomes are reported as authenticated terminal picks.
@[coder_level 2] structure Check where
  noArgs : Bool
  bound : Bool
  tty : Bool
  full : Bool
  responses : Bool
  interactive : Bool
  noAcp : Bool
  sid : Nat
  route : Nat
  connection : Nat
  agent : Bool
  paths : TerminalRecheck.Paths

-- For the off state check_session returns Ok(Denied) after check_paths;
-- it need NOT pass check_launch. Task and maintenance modes are excluded.
-- `agent` here is the in-memory bit; paths.savedAgent is never permission.
@[coder_level 2] def allows (h : Host) (on : Bool) (c : Check) : Bool :=
  let p := c.paths
  c.noArgs && c.bound && c.tty && !h.request.locked && c.full && c.responses &&
    c.interactive && c.noAcp && c.sid == h.binding.root.record &&
    c.route == h.route.identity && c.connection == h.connection && c.agent == on &&
    p.path == h.path && p.directory == h.binding.root.directory &&
    p.cwd == h.binding.workspace.cwd && p.workspace == h.binding.workspace.directory &&
    p.savedSid == h.binding.root.record && p.savedCwd == p.cwd &&
    p.savedConnection == h.connection && p.savedRoute == h.route.identity &&
    (!on || p.canonical == p.cwd)

@[coder_level 2] structure Input where
  event : CommandText.Event
  check : Option Check := none

-- No new command interpreter. Filter the menu-opening bit only. A rejected
-- opening clears an older menu; picks cannot manufacture their own check.
@[coder_level 3] def step (h : Host) (s : CommandText.State) (i : Input) : CommandText.State :=
  let u := CommandText.step .graph s i.event
  match i.event with
  | .text .. => {u with menu := u.menu && i.check.any (allows h s.chat.active)}
  | .pick .. => u

@[coder_level 3] def screen (h : Host) (xs : List Input) := xs.foldl (step h) (start h)

-- Only eligible terminal picks (including redundant ones) enter the list.
@[coder_level 2] def choice (s : CommandText.State) (i : Input) : Option Bool :=
  match i.event with
  | .pick .terminal on => if s.menu then some on else none
  | _ => none

@[coder_level 3] def picks (h : Host) : CommandText.State → List Input → List Bool
  | _, [] => []
  | s, i :: xs => (choice s i).toList ++ picks h (step h s i) xs

@[coder_level 3] theorem one (h : Host) (s : CommandText.State) (i : Input) (k : Nat) :
    (step h s i).chat = (CommandText.step .graph s i.event).chat ∧
    (step h s i).chat = (choice s i).toList.foldl (tools .graph k) s.chat := by
  cases i with
  | mk e c =>
    cases e with
    | text => exact ⟨rfl,rfl⟩
    | pick o on =>
      cases o <;> cases m : s.menu <;>
        simp [step,CommandText.step,choice,m]
      exact (SigilTerminalAgent.menu_change .graph _ _ _).2.trans
        (SigilTerminalAgent.menu_change .graph _ _ _).2.symm

@[coder_level 3] theorem project (h : Host) (s : CommandText.State) (xs : List Input) (k : Nat) :
    (xs.foldl (step h) s).chat = (picks h s xs).foldl (tools .graph k) s.chat := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    rw [List.foldl_cons,picks,List.foldl_append,ih,← (one h s i k).2]

-- A site for the borrowed turn, never an independent choice list.
@[coder_level 3] def site (h : Host) (xs : List Input) (frames : List Bool) (_ok : eligible h) : TerminalRecheck.Site :=
  ⟨h.binding,h.path,h.connection,h.route.identity,h.request,h.saved,picks h (start h) xs,frames⟩

@[coder_level 3] theorem selected (h : Host) (xs : List Input) (frames : List Bool) (ok : eligible h) :
    ToolOrigin.selected (TerminalRecheck.initial (site h xs frames ok)) = (screen h xs).chat :=
  (project h (start h) xs h.binding.root.record).symm

@[coder_level 3] theorem isolated (h : Host) (xs : List Input) :
    (screen h xs).chat.grants = h.saved ∧
    (screen h xs).chat.active = (picks h (start h) xs).getLast?.getD true := by
  unfold screen
  rw [project h _ _ h.binding.root.record]
  have g := SigilTerminalAgent.grant_isolation h.binding.root.record h.saved (picks h (start h) xs)
  exact ⟨g.2.1,g.2.2.1⟩

-- `start` and `screen` are internal projections; only enroll exports an
-- environment. A fresh selection does not inherit a transcript or agent bit.
@[coder_level 3] def enroll (h : Host) (lock : LockIdentity.State) (trust : Trust.Table)
    (xs : List Input) : Option Environment :=
  if eligible h then some ⟨lock,trust,⟨h.route,[],0,0,none⟩,(screen h xs).chat⟩ else none

variable {h : Host} {lock : LockIdentity.State} {trust : Trust.Table} {xs : List Input} {e : Environment}

@[coder_level 3] theorem frame (hit : enroll h lock trust xs = some e) :
    eligible h ∧ admit h.request ∧ e.lock = lock ∧ e.trust = trust ∧ e.route = ⟨h.route,[],0,0,none⟩ ∧
    e.shell.grants = h.saved ∧ e.shell = (screen h xs).chat ∧
    ∀ frames (ok : eligible h), ToolOrigin.selected (TerminalRecheck.initial (site h xs frames ok)) = e.shell := by
  unfold enroll at hit
  split at hit
  · rename_i ok
    cases hit
    have yes := ok
    simp only [eligible,Bool.and_eq_true] at yes
    exact ⟨ok,yes.1.1.1.1.1.1,rfl,rfl,rfl,(isolated h xs).1,rfl,selected h xs⟩
  · contradiction

@[coder_level 3] theorem opened (ok : eligible h) (lock : LockIdentity.State) (trust : Trust.Table) :
    enroll h lock trust [] = some ⟨lock,trust,⟨h.route,[],0,0,none⟩,⟨h.saved,true⟩⟩ := by
  rw [enroll,ite_eq_left ok]
  have eq : (start h).chat = ⟨h.saved,true⟩ := by
    have g := SigilTerminalAgent.grant_isolation h.binding.root.record h.saved []
    have saved : (start h).chat.grants = h.saved := g.2.1
    have on : (start h).chat.active = true := g.1
    rw [← saved,← on]
  simp [screen,eq]

@[coder_level 3] theorem refusal (h : Host) (lock : LockIdentity.State) (trust : Trust.Table)
    (xs : List Input) : enroll h lock trust xs = none ↔ eligible h = false := by
  simp [enroll]

-- A text event can open a checked dialog, but it cannot itself activate Bash.
@[coder_level 3] theorem activation (h : Host) (s : CommandText.State) (i : Input)
    (off : s.chat.active = false) :
    (step h s i).chat.active = true ↔ s.menu = true ∧ i.event = .pick .terminal true := by
  rw [(one h s i 0).1]
  exact CommandText.activation .graph s i.event off

-- Locate the opening, even through intervening spurious non-terminal picks.
-- In particular the check tested the same live value as at answer time.
@[coder_level 3] def Dialog (h : Host) (xs : List Input) : Prop :=
  ∃ pre post o d n c, xs = pre ++ ⟨.text o d n,some c⟩ :: post ∧
    CommandText.route o d = .picker ∧ (o = .terminal ∨ o = .paste) ∧
    allows h (screen h pre).chat.active c ∧
    (screen h pre).chat = (screen h xs).chat ∧
    ∀ i ∈ post, ∃ a b, i.event = .pick a b ∧ a ≠ .terminal

@[coder_level 3] theorem snoc (h : Host) (xs : List Input) (i : Input) :
    screen h (xs ++ [i]) = step h (screen h xs) i := by simp [screen]

@[coder_level 3] theorem menu (up : (screen h xs).menu = true) : Dialog h xs := by
  rw [← List.reverse_reverse xs] at up ⊢
  generalize xs.reverse = rev at up ⊢
  induction rev with
  | nil => contradiction
  | cons i rest ih =>
    rw [List.reverse_cons] at up ⊢
    generalize rest.reverse = ys at ih up ⊢
    rw [snoc] at up
    obtain ⟨ev,sample⟩ := i
    cases ev with
    | text o d n =>
      cases sample with
      | none => simp [step] at up
      | some c =>
        simp only [step,CommandText.step,Bool.and_eq_true,decide_eq_true_eq,Option.any_some] at up
        refine ⟨ys,[],o,d,n,c,rfl,up.1,?_,up.2,?_,by simp⟩
        · by_cases a : o = .terminal ∨ o = .paste
          · exact a
          · simp [CommandText.route,a] at up
        · rw [snoc]; rfl
    | pick a b =>
      have ne : a ≠ .terminal := by
        intro same
        subst a
        cases seen : (screen h ys).menu <;> simp [step,CommandText.step,seen] at up
      have eq : screen h (ys ++ [⟨.pick a b,sample⟩]) = screen h ys := by
        rw [snoc]; simp [step,CommandText.step,ne]
      have last : (screen h ys).menu = true := by
        simpa [step,CommandText.step,ne] using up
      obtain ⟨pre,post,o,d,n,c,parts,cmd,src,ok,chat,rest⟩ := ih last
      refine ⟨pre,post ++ [⟨.pick a b,sample⟩],o,d,n,c,?_,cmd,src,ok,chat.trans (congrArg _ eq.symm),?_⟩
      · rw [parts,List.append_assoc]; rfl
      · intro j mem
        rcases List.mem_append.mp mem with old|new
        · exact rest j old
        · obtain rfl := List.mem_singleton.mp new
          exact ⟨a,b,rfl,ne⟩

-- True at all cuts, not just the endpoints. A redundant Enable cannot
-- replace the earlier rising edge as the source of the current permission.
@[coder_level 2] def Live (h : Host) (s : CommandText.State) (xs : List Input) : Prop :=
  ∀ pre post, xs = pre ++ post → (pre.foldl (step h) s).chat.active = true

@[coder_level 3] def Rise (h : Host) (s : CommandText.State) (xs : List Input) : Prop :=
  ∃ pre i post, xs = pre ++ i :: post ∧ i.event = .pick .terminal true ∧
    let u := pre.foldl (step h) s
    u.menu = true ∧ u.chat.active = false ∧ Live h (step h u i) post

@[coder_level 3] theorem last (h : Host) (s : CommandText.State) (xs : List Input)
    (on : (xs.foldl (step h) s).chat.active = true) : Live h s xs ∨ Rise h s xs := by
  induction xs generalizing s with
  | nil => left; intro pre post eq; simp at eq; rw [eq.1]; exact on
  | cons i xs ih =>
    rcases ih (step h s i) on with cont|⟨pre,j,post,parts,yes,edge⟩
    · cases bit : s.chat.active with
      | false =>
        have openedNow := (activation h s i bit).mp (cont [] xs rfl)
        exact .inr ⟨[],i,xs,rfl,openedNow.2,openedNow.1,bit,cont⟩
      | true =>
        left
        intro pre post eq
        cases pre with
        | nil => exact bit
        | cons j pre =>
          obtain ⟨rfl,tail⟩ := List.cons.inj eq
          exact cont pre post tail
    · exact .inr ⟨i::pre,j,post,by rw [parts]; rfl,yes,edge⟩

@[coder_invariant, coder_level 3] def Provenance (h : Host) (xs : List Input) (e : Environment) : Prop :=
  eligible h ∧ e.shell.grants = h.saved ∧
    (e.shell.active = true → Live h (start h) xs ∨
      ∃ pre i post, xs = pre ++ i :: post ∧ i.event = .pick .terminal true ∧
        Dialog h pre ∧ (screen h pre).menu = true ∧ (screen h pre).chat.active = false ∧
        Live h (step h (screen h pre) i) post)

@[coder_level 3] theorem provenance (hit : enroll h lock trust xs = some e) : Provenance h xs e := by
  obtain ⟨ok,_,_,_,_,saved,live,_⟩ := frame hit
  refine ⟨ok,saved,fun on => ?_⟩
  rw [live] at on
  rcases last h (start h) xs on with yes|⟨pre,i,post,parts,choice,up,off,kept⟩
  · exact .inl yes
  · exact .inr ⟨pre,i,post,parts,choice,menu (xs := pre) up,up,off,kept⟩

-- On supported event lists there is no normalization of the CommandText
-- stream, including manual effects. For rejected openings use project, not
-- the raw fold, which has no access to the host checks.
@[coder_level 3] def Checked (h : Host) (s : CommandText.State) (xs : List Input) : Prop :=
  ∀ pre post o d n x, xs = pre ++ ⟨.text o d n,x⟩ :: post → CommandText.route o d = .picker →
    x.any (allows h (pre.foldl (step h) s).chat.active) = true

@[coder_level 3] theorem commands (s : CommandText.State) (ok : Checked h s xs) :
    xs.foldl (step h) s = (xs.map Input.event).foldl (CommandText.step .graph) s := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    have tail : Checked h (step h s i) xs := by
      intro pre post o d n x eq
      exact ok (i::pre) post o d n x (by rw [eq]; rfl)
    have same : step h s i = CommandText.step .graph s i.event := by
      obtain ⟨ev,c⟩ := i
      cases ev with
      | pick => rfl
      | text o d n =>
        by_cases hit : CommandText.route o d = .picker
        · have present : c.any (allows h s.chat.active) = true := ok [] xs o d n c rfl hit
          simp [step,present]
        · simp [step,CommandText.step,hit]
    rw [List.foldl_cons,List.map_cons,List.foldl_cons,ih _ tail,same]

@[coder_level 3] theorem staysOff (s : CommandText.State) (off : s.chat.active = false)
    (noneOn : ∀ i ∈ xs, i.event ≠ .pick .terminal true) :
    (xs.foldl (step h) s).chat.active = false := by
  induction xs generalizing s with
  | nil => exact off
  | cons i xs ih =>
    obtain ⟨no,rest⟩ := List.forall_mem_cons.mp noneOn
    exact ih _ (Bool.eq_false_iff.mpr (fun yes => no ((activation h s i off).mp yes).2)) rest

-- Dialog refusal takes precedence even with a previous menu still up.
@[coder_level 3] theorem enable (h : Host) (s : CommandText.State) (off : s.chat.active = false)
    (o : Origin) (d : Paste.Draft) (n : Nat) (sample : Option Check) :
    let u := step h s ⟨.text o d n,sample⟩
    (step h u ⟨.pick .terminal true,none⟩).chat.active = true ↔
      CommandText.route o d = .picker ∧ sample.any (allows h false) := by
  intro u
  have still : u.chat.active = false := off
  rw [activation h u _ still]
  simp [u,step,CommandText.step,off]

-- Side condition for the coordinator's policy projection: eligibility alone
-- grants neither a descriptor nor access to project material.
@[coder_level 3] theorem policyAt (hit : enroll h lock trust xs = some e) (c : Context)
    (owner : c.owner = h.binding) (lease : lock.evidence = some (h.binding.lease,h.binding.descriptor))
    (read : visible c e = true) :
    policy c e = some (h.route.identity,(screen h xs).chat.active) := by
  obtain ⟨_,_,same,_,route,_,chat,_⟩ := frame hit
  simp [policy,held,read,same,owner,lease,route,chat]

-- Thread the actual guarded picks into the host even at distinct samples.
@[coder_level 3] theorem borrowed (hit : enroll h lock trust xs = some e) (frames : List Bool)
    (a b : SigilTerminalGuard.Identity) :
    let p := site h xs frames (frame hit).1
    p.binding = h.binding ∧ p.request = h.request ∧ p.route = e.route.route.identity ∧
    ToolOrigin.selected (TerminalRecheck.host p a b) = e.shell ∧ Provenance h xs e := by
  intro p
  obtain ⟨ok,_,_,_,route,_,_,same⟩ := frame hit
  exact ⟨rfl,rfl,by rw [route]; rfl,same frames ok,provenance hit⟩

-- Every extension reuses the same admission and resumes the exact menu
-- state. It cannot reset a disabled chat by beginning a second fresh fold.
@[coder_level 3] theorem extend (hit : enroll h lock trust xs = some e) (ys : List Input) :
    let next := {e with shell := ys.foldl (step h) (screen h xs) |>.chat}
    enroll h lock trust (xs ++ ys) = some next ∧ Provenance h (xs ++ ys) next ∧
      next.shell.grants = e.shell.grants ∧
      (e.shell.active = false → next.shell.active = true → Rise h (screen h xs) ys) := by
  intro next
  have result : enroll h lock trust (xs ++ ys) = some next := by
    unfold enroll at hit
    unfold next
    split at hit
    · rename_i yes
      cases hit
      simp [enroll,yes,screen]
    · contradiction
  have inv := provenance result
  refine ⟨result,inv,inv.2.1.trans (provenance hit).2.1.symm,?_⟩
  intro off on
  have chat := (frame hit).2.2.2.2.2.2.1
  rw [chat] at off
  exact (last h (screen h xs) ys on).resolve_left fun all =>
    Bool.false_ne_true (off.symm.trans (all [] ys rfl))

namespace Controls

@[coder_level 2] def host (saved : BashGrants.Grants) : Host :=
  ⟨SigilTerminalGuard.valid,⟨⟨1,2,⟨3,4⟩⟩,⟨5,6,⟨7,8⟩⟩,⟨9,10⟩,⟨7,11⟩,12,13⟩,
    14,15,⟨16,.responses,17,false⟩,saved,2,⟨3,4⟩,true,true,true⟩

@[coder_level 2] def sample (on : Bool) : Check :=
  ⟨true,true,true,true,true,true,true,6,16,15,on,⟨14,⟨7,8⟩,2,⟨3,4⟩,2,6,2,15,16,!on⟩⟩

@[coder_level 2] def ask (c : Check) : Input :=
  ⟨.text .paste ⟨.slash,false,6,0⟩ 18,some c⟩

@[coder_level 2] def answer (o : Origin) (on : Bool) : Input := ⟨.pick o on,none⟩

-- An arbitrary durable table, even one with an apparently matching grant.
-- The saved agent flag differs from the live bit in both samples.
@[coder_level 3] theorem again (saved : BashGrants.Grants) (lock : LockIdentity.State) (trust : Trust.Table) :
    let h := host saved
    let off := [ask (sample true),answer .terminal false]
    let data := [ask (sample false),answer .tool true,answer .recovered true,
      answer .model true,answer .graph true,answer .paste true]
    let all := off ++ data ++ [answer .terminal true]
    let env := fun on => Environment.mk lock trust ⟨h.route,[],0,0,none⟩ ⟨saved,on⟩
    enroll h lock trust [] = some (env true) ∧
    enroll h lock trust (off ++ data) = some (env false) ∧
    enroll h lock trust all = some (env true) ∧
    picks h (start h) all = [false,true] ∧ ¬Live h (start h) all := by
  intro h off data all env
  refine ⟨opened rfl lock trust,rfl,rfl,rfl,?_⟩
  intro live
  have bad : false = true := live off (data ++ [answer .terminal true]) rfl
  contradiction

-- Unguarded CommandText would accept this terminal answer. The host must
-- first be bound and pass the very opening's live session and path checks.
@[coder_level 3] theorem stale (saved : BashGrants.Grants) :
    let h := host saved
    let off := screen h [ask (sample true),answer .terminal false]
    let raw := fun c => [(ask c).event,(answer .terminal true).event]
    let guarded := fun c => [ask c,answer .terminal true].foldl (step h) off
    ((raw {sample false with bound := false}).foldl (CommandText.step .graph) off).chat.active = true ∧
    (guarded {sample false with bound := false}).chat.active = false ∧
    (guarded {sample false with noArgs := false}).chat.active = false ∧
    (guarded (sample true)).chat.active = false ∧
    (guarded {sample false with paths := {(sample false).paths with savedConnection := 42}}).chat.active = false ∧
    (guarded {sample false with paths := {(sample false).paths with directory := ⟨71,8⟩}}).chat.active = false ∧
    (guarded (sample false)).chat.active = true := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

@[coder_level 3] theorem rejected (saved : BashGrants.Grants) (lock : LockIdentity.State)
    (trust : Trust.Table) (xs : List Input) :
    let h := host saved
    let no := fun t => enroll t lock trust xs = none
    no {h with launch := false} ∧ no {h with direct := false} ∧
    no {h with request := {h.request with bash := false}} ∧
    no {h with request := {h.request with full := false}} ∧
    no {h with request := {h.request with fresh := false}} ∧
    no {h with request := {h.request with locked := true}} ∧
    no {h with directory := ⟨20,4⟩} ∧ no {h with route := {h.route with protocol := .chat}} := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Controls
end Coder.System.Authority.Enroll
