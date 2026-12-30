import Coder.Sigil.EditorGuard

/-! One registered editor counter, same ACP lease throughout. The editor model
combines cancellation and worker cleanup, and counts a rotation at the next
counter launch. Refine the gap with the old observation, host publication,
read-back and dispatch check. No second editor trace or independent usage. -/
namespace Coder.SigilEditorRenewal
open SigilEditor (Trace Connection Pending Event Action step engine run)
open SigilEditorGuard (Request Identity current select same_owner registered)
open SigilWorkspace (Grant dispatch recheck perform)

-- Active and removed name sets have nominal labels. Marker identities are
-- synthetic publication generations local to this lease, not physical sockets.
@[coder_level 0] structure Pin where
  id : Identity
  active : Nat
  removed : Nat
  deriving DecidableEq

@[coder_level 1] structure Lease where
  request : Request
  peer : Nat
  original : Pin

@[coder_level 0] def key (l : Lease) := l.original.id.sid

@[coder_level 1] def atGeneration (l : Lease) (n : Nat) : Pin :=
  {l.original with id := {l.original.id with marker := l.original.id.marker + n}}

@[coder_level 1] theorem generation (l : Lease) (m n : Nat) :
    atGeneration l m = atGeneration l n ↔ m = n := by
  constructor
  · intro h
    exact Nat.add_left_cancel (congrArg (fun p : Pin => p.id.marker) h)
  · rintro rfl; rfl

@[coder_level 2] def check (r : Request) (held : Pin) (seen : Option Pin) : Grant :=
  SigilWorkspace.attenuate (current r held.id (seen.map Pin.id))
    (seen.any fun p => p.active == held.active && p.removed == held.removed)

@[coder_level 2] theorem checked (r : Request) (held : Pin) (seen : Option Pin) :
    check r held seen = .workspace ↔ select r = .workspace ∧ seen = some held := by
  cases seen with
  | none => simp [check, SigilWorkspace.attenuate]
  | some p =>
    by_cases names : p.active = held.active ∧ p.removed = held.removed
    · simp [check, SigilWorkspace.attenuate, names.1, names.2, same_owner]
      cases p; cases held; simp_all
    · have ne : p ≠ held := by rintro rfl; exact names ⟨rfl,rfl⟩
      simp [check, SigilWorkspace.attenuate, names, ne]

@[coder_level 2] def tick (l : Lease) (t : Trace) (a : Action) : Trace :=
  step (engine .graph) (key l) t ⟨key l,l.peer,a⟩

-- The durable pin is retained on drop. Its generation comes from the
-- *same* editor connection as the counter, not a caller-supplied epoch.
@[coder_level 1] def rotations (t : Trace) := (t.chat.live.map Connection.rotations).getD 0

@[coder_level 2] def bound (l : Lease) (t : Trace) (renew : Bool) : Bool :=
  l.request.editorTools && t.chat.binding == .owned &&
    t.chat.live.any (fun c => c.owner == l.peer && c.registered && c.renew == renew)

@[coder_level 2] def broker (l : Lease) (t : Trace) : Option Pin :=
  if bound l t false then some (atGeneration l (rotations t)) else none

@[coder_level 2] def dropped (l : Lease) (t : Trace) : Bool :=
  bound l t true && t.chat.pending.isNone

@[coder_level 2] theorem drop_iff (l : Lease) (t : Trace) :
    dropped l t ↔ l.request.editorTools ∧ t.chat.binding = .owned ∧
      t.chat.pending = none ∧ ∃ n, t.chat.live = some ⟨l.peer,true,n,true,rotations t⟩ := by
  cases h : t.chat.live with
  | none => simp [dropped, bound, h]
  | some c =>
    cases c
    simp [dropped, bound, h, rotations]
    grind

@[coder_level 2] theorem absent {l : Lease} {t : Trace} (h : dropped l t) :
    broker l t = none := by
  obtain ⟨_,_,_,n,live⟩ := (drop_iff l t).mp h
  simp [broker, bound, live]

@[coder_level 0] structure Samples where
  prior : Option Pin
  publication : Option Pin
  readback : Option Pin
  launch : Option Pin
  deriving DecidableEq

@[coder_level 1] def sampleAt (l : Lease) (n : Nat) : Samples :=
  let fresh := some (atGeneration l (n + 1))
  ⟨some (atGeneration l n),fresh,fresh,fresh⟩

@[coder_level 1] def exactSamples (l : Lease) (t : Trace) : Samples :=
  sampleAt l (rotations t)

-- A grant on the old marker is necessary, not sufficient. Only a host
-- publication for the next generation of this registration may be pinned.
@[coder_level 3] def repin (l : Lease) (t : Trace) (s : Samples) : Option Pin :=
  let prior := atGeneration l (rotations t)
  let next := atGeneration l (rotations t + 1)
  if dropped l t ∧ dispatch (check l.request prior s.prior)
      (check l.request next s.publication) = .workspace then some next else none

@[coder_level 3] def authority (l : Lease) (t : Trace) (s : Samples) : Grant :=
  match repin l t s with
  | none => .none
  | some pin => dispatch (check l.request pin s.readback) (check l.request pin s.launch)

@[coder_level 3] def counter (l : Lease) (t : Trace) (s : Samples) (prompt : Nat) : Option Trace :=
  if authority l t s = .workspace then some (tick l t (.launch prompt .counter)) else none

@[coder_level 3] theorem permit (l : Lease) (t : Trace) (s : Samples) :
    authority l t s = .workspace ↔
      dropped l t ∧ select l.request = .workspace ∧ s = exactSamples l t := by
  cases s
  simp only [authority, repin, recheck, checked, exactSamples, sampleAt, Samples.mk.injEq]
  split
  · grind
  · simp only [recheck, checked]; grind

@[coder_level 3] theorem blocked (l : Lease) (t : Trace) (s : Samples) (prompt : Nat)
    (bad : s ≠ exactSamples l t ∨ ¬dropped l t ∨ select l.request ≠ .workspace) :
    counter l t s prompt = none ∧
    ∀ file call, perform (authority l t s) file call = .skipped := by
  have no : authority l t s ≠ .workspace := by rw [Ne, permit]; grind
  refine ⟨by simp [counter, no], ?_⟩
  cases h : authority l t s <;> simp_all [perform]

-- Inspect the result, not a supplied proof of validity at the new pin.
@[coder_level 3] theorem accepted {l : Lease} {t u : Trace} {s : Samples} {prompt : Nat}
    (h : counter l t s prompt = some u) :
    dropped l t ∧ select l.request = .workspace ∧ s = exactSamples l t ∧
    repin l t s = some (atGeneration l (rotations t + 1)) ∧
    u = tick l t (.launch prompt .counter) := by
  unfold counter at h
  split at h
  · rename_i auth
    obtain ⟨drop, grant, rfl⟩ := (permit ..).mp auth
    refine ⟨drop, grant, rfl, ?_, (Option.some.inj h).symm⟩
    simp [repin, exactSamples, sampleAt, drop, recheck, checked, grant]
  · contradiction

@[coder_level 3] theorem consent {l : Lease} {t u : Trace} {s : Samples} {prompt : Nat}
    (h : counter l t s prompt = some u) :
    l.request.editorTools ∧ l.request.mcp ∧ l.request.validNames ∧
    l.request.declared ∧ l.request.agent ∧ l.request.bash ∧ ¬l.request.denyBash ∧
    l.request.reviewed ∧ l.request.responses ∧ l.request.oneHost ∧ l.request.full ∧
    0 < l.request.limit ∧ l.request.limit ≤ 65536 := by
  obtain ⟨drop, grant, _⟩ := accepted h
  have tools := ((drop_iff ..).mp drop).1
  obtain ⟨d,a,r,o,f,p,lo,hi,b,n,allowed⟩ := (SigilEditorGuard.consent _).mp grant
  exact ⟨tools, (allowed.resolve_left (fun no => no tools)).1,
    (allowed.resolve_left (fun no => no tools)).2, d,a,b,n,r,p,o,f,lo,hi⟩

@[coder_level 3] theorem stale (l : Lease) (t : Trace) (s : Samples) (prompt : Nat)
    (lost : s.prior = none ∨ s.publication = none ∨ s.readback = none ∨ s.launch = none ∨
      ∃ n ≤ rotations t, some (atGeneration l n) = s.publication ∨
        some (atGeneration l n) = s.readback ∨ some (atGeneration l n) = s.launch) :
    counter l t s prompt = none := by
  apply (blocked l t s prompt (.inl ?_)).1
  rintro rfl
  simp [exactSamples, sampleAt, generation] at lost
  omega

-- General cut for a running owned worker. A dropped worker is not a
-- disconnected editor: the lease and the last published marker persist.
@[coder_level 3] theorem cancel (l : Lease) (t : Trace) (p : Pending) (late : Nat)
    (alive : bound l t false) (running : t.chat.pending = some p) :
    let d := tick l t .cancel
    dropped l d ∧ broker l d = none ∧ rotations d = rotations t ∧
    d.chat.saved = p.input ++ [.output .interrupted, .interrupted] ∧
    d.chat.updates = t.chat.updates ++ [.finish .interrupted,.result .cancelled] ∧
    d.chat.writes = t.chat.writes ∧ d.wire = t.wire ∧ d.usage = t.usage ∧
    tick l d (.complete late) = d ∧ tick l d .cancel = d := by
  cases h : t.chat.live with
  | none => simp [bound,h] at alive
  | some c =>
    simp [bound,h] at alive
    obtain ⟨⟨tools,owned⟩,⟨peer,reg⟩,_⟩ := alive
    have once := SigilEditor.cancel_once .graph (key l) t c p h running late
    rw [peer] at once
    refine ⟨?_,?_,?_,once⟩ <;>
      simp [dropped, broker, bound, rotations, tick, step, SigilEditor.route, h,
        SigilEditor.act, running, tools, owned, peer, reg]

@[coder_level 3] theorem rotated {l : Lease} {t u : Trace} {s : Samples} {prompt : Nat}
    (h : counter l t s prompt = some u) :
    let input := t.chat.saved ++ [.user prompt]
    let next := atGeneration l (rotations t + 1)
    broker l u = some next ∧ rotations u = rotations t + 1 ∧
    u.chat.live = some ⟨l.peer,true,1,false,rotations t + 1⟩ ∧
    u.chat.binding = t.chat.binding ∧ u.chat.saved = t.chat.saved ∧
    u.chat.pending = some ⟨input ++ [.call .counter], .count 1⟩ ∧
    u.chat.updates = t.chat.updates ++ [.start] ∧ u.chat.writes = t.chat.writes ∧
    u.wire = t.wire ++ [⟨key l,input,true⟩] ∧
    u.usage = Accounting.record t.usage (SigilProvider.usage t.usage.calls) ∧
    ∀ again id, counter l u again id = none := by
  obtain ⟨drop,_,_,_,rfl⟩ := accepted h
  obtain ⟨tools,owned,idle,n,live⟩ := (drop_iff ..).mp drop
  have go : (engine .graph [.bash]).runs = 1 := rfl
  have state : (tick l t (.launch prompt .counter)).chat.live =
      some ⟨l.peer,true,1,false,rotations t + 1⟩ := by
    simp [tick,step,SigilEditor.route,live,SigilEditor.act,idle,go,
      SigilEditor.launch,SigilEditor.target,Binding.resolve]
  have no : ¬dropped l (tick l t (.launch prompt .counter)) := by
    simp [dropped,bound,state]
  have rot : rotations (tick l t (.launch prompt .counter)) = rotations t + 1 := by
    simp [rotations, state]
  refine ⟨?_,rot,state,?_,?_,?_,?_,?_,?_,?_,fun a i => (blocked _ _ a i (.inr (.inl no))).1⟩
  · simp only [broker,bound,state,rot]; simp [tools,tick,step,SigilEditor.route,live,SigilEditor.act,
      idle,go,SigilEditor.launch,SigilEditor.target,Binding.resolve,owned]
  all_goals simp [tick,step,SigilEditor.route,live,SigilEditor.act,idle,go,
    SigilEditor.launch,SigilEditor.target,Binding.resolve]

-- Chronological histories use the original editor events. This prefix
-- completes one counter then leaves a hold pending (as in Editor.reset).
@[coder_level 2] def events (l : Lease) : Nat → List Event
  | 0 => [⟨key l,l.peer,.connect (some l.original.active)⟩,
          ⟨key l,l.peer,.launch 10 .counter⟩, ⟨key l,l.peer,.complete 11⟩,
          ⟨key l,l.peer,.launch 20 .hold⟩]
  | n+1 => events l n ++ [⟨key l,l.peer,.cancel⟩,⟨key l,l.peer,.launch 30 .counter⟩]

-- One stable opening observation for the prefix; no per-cycle lease input.
@[coder_level 3] def start (l : Lease) (seen : Option Pin) : Option Trace :=
  if l.request.editorTools ∧ check l.request l.original seen = .workspace then
    some (run .graph (key l) (events l 0))
  else none

@[coder_level 3] def replay (l : Lease) (seen : Option Pin) (xs : List Samples) : Option Trace :=
  xs.foldl (fun prev s => prev.bind fun t => counter l (tick l t .cancel) s 30) (start l seen)

@[coder_level 2] theorem snoc (l : Lease) (seen : Option Pin) (xs : List Samples) (s : Samples) :
    replay l seen (xs ++ [s]) =
      (replay l seen xs).bind fun t => counter l (tick l t .cancel) s 30 := by
  simp [replay, List.foldl_append]

@[coder_invariant, coder_level 3] def Running (l : Lease) (n : Nat) (t : Trace) : Prop :=
  select l.request = .workspace ∧ bound l t false ∧ t.chat.pending.isSome ∧
  rotations t = n ∧ t.wire.length = 3 + n ∧ t = run .graph (key l) (events l n)

@[coder_level 3] theorem opened {l : Lease} {seen : Option Pin} {t : Trace}
    (h : start l seen = some t) : seen = some l.original ∧ Running l 0 t := by
  unfold start at h
  split at h
  · rename_i ok
    obtain ⟨tools,ok⟩ := ok
    obtain ⟨grant,matchPin⟩ := (checked ..).mp ok
    cases Option.some.inj h
    have go : (engine .graph [.bash]).runs = 1 := rfl
    have done : (engine .graph [.bash,.answer]).status = .done := rfl
    refine ⟨matchPin, grant, ?_, ?_, ?_, ?_, rfl⟩ <;>
      simp [bound,tools,rotations,run,events,step,SigilEditor.route,SigilEditor.act,
        go,done,SigilEditor.acquire,Startup.openTask,SigilEditor.launch,SigilEditor.target,
        Binding.resolve,Binding.remember,SigilEditor.answer]
  · contradiction

@[coder_level 3] theorem preserve {l : Lease} {n : Nat} {t u : Trace} {s : Samples}
    (before : Running l n t) (h : counter l (tick l t .cancel) s 30 = some u) :
    Running l (n+1) u := by
  obtain ⟨grant,alive,running,epoch,len,path⟩ := before
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp running
  obtain ⟨drop,_,same,_,_,_,wire,_⟩ := cancel l t p 0 alive hp
  obtain ⟨_,rot,live,binding,_,pending,_,_,sent,_⟩ := rotated h
  obtain ⟨tools,owned,_⟩ := (drop_iff ..).mp drop
  refine ⟨grant, ?_, ?_, ?_, ?_, ?_⟩
  · simp [bound, binding, owned, live, tools]
  · simp [pending]
  · rw [rot, same, epoch]
  · simp [sent, wire, len, Nat.add_assoc]
  · rw [(accepted h).2.2.2.2,path]
    simp only [events,run,List.foldl_append,List.foldl_cons,List.foldl_nil,tick]

@[coder_level 3] theorem history {l : Lease} {seen : Option Pin} {xs : List Samples} {t : Trace}
    (h : replay l seen xs = some t) : seen = some l.original ∧ Running l xs.length t := by
  rw [← List.reverse_reverse xs] at h ⊢
  generalize xs.reverse = ys at h ⊢
  induction ys generalizing t with
  | nil => exact opened h
  | cons s ys ih =>
    rw [List.reverse_cons] at h ⊢
    rw [snoc] at h
    cases e : replay l seen ys.reverse with
    | none => simp [e] at h
    | some prior =>
      simp only [e, Option.bind] at h
      obtain ⟨seen,run⟩ := ih e
      exact ⟨seen, by simpa only [List.length_append,List.length_singleton] using preserve run h⟩

-- With an actual checked history, derive the next guard, including
-- the old observation. Nothing is assumed about the incoming samples.
@[coder_level 3] theorem extend {l : Lease} {seen : Option Pin} {xs : List Samples} {t : Trace}
    (h : replay l seen xs = some t) (s : Samples) :
    let d := tick l t .cancel
    dropped l d ∧ broker l d = none ∧
    (authority l d s = .workspace ↔ s = sampleAt l xs.length) ∧
    replay l seen (xs ++ [s]) =
      if s = sampleAt l xs.length then some (tick l d (.launch 30 .counter)) else none := by
  obtain ⟨_,grant,alive,pending,epoch,_⟩ := history h
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp pending
  obtain ⟨drop,out,same,_⟩ := cancel l t p 0 alive hp
  have iff : authority l (tick l t .cancel) s = .workspace ↔ s = sampleAt l xs.length := by
    simp [permit,drop,grant,exactSamples,sampleAt,same,epoch]
  refine ⟨drop,out,iff,?_⟩
  simp [snoc,h,counter,iff]

@[coder_level 3] theorem noReuse {l : Lease} {seen : Option Pin} {xs : List Samples} {t : Trace}
    (h : replay l seen xs = some t) (k : Nat) (old : k < xs.length) :
    replay l seen (xs ++ [sampleAt l k]) = none := by
  have ne : sampleAt l k ≠ sampleAt l xs.length := by
    intro eq
    have := congrArg Samples.prior eq
    simp only [sampleAt, Option.some.injEq, generation] at this
    omega
  rw [(extend h _).2.2.2, ite_eq_right ne]

@[coder_level 3] theorem accounting {l : Lease} {seen : Option Pin} {xs : List Samples} {t : Trace}
    (h : replay l seen xs = some t) :
    SigilEditor.Valid (key l) t ∧ t.usage.calls = 3 + xs.length ∧
    broker l t = some (atGeneration l xs.length) := by
  obtain ⟨_,_,alive,_,epoch,len,path⟩ := history h
  refine ⟨path.symm ▸ SigilEditor.accounting .graph (key l) (events l xs.length),?_,?_⟩
  · rw [← len,path]
    exact (SigilEditor.usage_totals .graph (key l) (events l xs.length)).1
  · simp [broker,alive,epoch]

@[coder_level 2] def honest (l : Lease) : Nat → List Samples
  | 0 => []
  | n+1 => honest l n ++ [sampleAt l n]

@[coder_level 2] theorem honest_length (l : Lease) (n : Nat) : (honest l n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [honest,ih]

-- Positive paths are constructed from the initial registration, not from
-- an assumed well-formed post-cancellation state or an assumed new grant.
@[coder_level 3] theorem reachable (l : Lease) (tools : l.request.editorTools)
    (choice : select l.request = .workspace) (n : Nat) :
    replay l (some l.original) (honest l n) = some (run .graph (key l) (events l n)) := by
  induction n with
  | zero => simp [replay, honest, start, tools, checked, choice]
  | succ n ih =>
    rw [honest, (extend ih _).2.2.2, honest_length, ite_eq_left rfl]
    simp only [events,run,List.foldl_append,List.foldl_cons,List.foldl_nil,tick]

@[coder_level 3] theorem unique {l : Lease} {seen : Option Pin} {xs : List Samples} {t : Trace}
    (h : replay l seen xs = some t) : xs = honest l xs.length := by
  rw [← List.reverse_reverse xs] at h ⊢
  generalize xs.reverse = ys at h ⊢
  induction ys generalizing t with
  | nil => rfl
  | cons s ys ih =>
    rw [List.reverse_cons] at h ⊢
    cases e : replay l seen ys.reverse with
    | none => simp [snoc,e] at h
    | some prior =>
      rw [(extend e s).2.2.2] at h
      split at h
      · rename_i eq
        rw [List.length_append,List.length_singleton,honest]
        rw [eq]
        exact congrArg (fun w => w ++ [sampleAt l ys.reverse.length]) (ih e)
      · contradiction

@[coder_level 3] theorem replay_iff (l : Lease) (seen : Option Pin) (xs : List Samples) (t : Trace) :
    replay l seen xs = some t ↔ l.request.editorTools ∧ select l.request = .workspace ∧
      seen = some l.original ∧ xs = honest l xs.length ∧
      t = run .graph (key l) (events l xs.length) := by
  constructor
  · intro h
    obtain ⟨pin,grant,alive,_,_,_,path⟩ := history h
    have tools := (Bool.and_eq_true _ _ |>.mp (Bool.and_eq_true _ _ |>.mp alive).1).1
    exact ⟨tools,grant,pin,unique h,path⟩
  · rintro ⟨tools,grant,rfl,word,rfl⟩
    exact (congrArg (replay l (some l.original)) word).trans (reachable l tools grant _)

-- A cancellation by another peer cannot create the cleanup cut. Even
-- matching all publication samples is insufficient while the broker lives.
@[coder_level 3] theorem premature {l : Lease} {seen : Option Pin} {xs : List Samples} {t : Trace}
    (h : replay l seen xs = some t) (other : Nat) (foreign : other ≠ l.peer) :
    let unchanged := step (engine .graph) (key l) t ⟨key l,other,.cancel⟩
    unchanged = t ∧ broker l unchanged = some (atGeneration l xs.length) ∧
    ∀ s prompt, counter l unchanged s prompt = none := by
  obtain ⟨_,_,alive,_,_⟩ := history h
  have pinned := (accounting h).2.2
  have no : ¬dropped l t := by
    intro drop
    rw [absent drop] at pinned
    contradiction
  cases e : t.chat.live with
  | none => simp [bound,e] at alive
  | some c =>
    simp [bound,e] at alive
    have owner : c.owner = l.peer := alive.2.1.1
    have same := SigilEditor.owner_only .graph (key l) other t c e
      (by rwa [owner]) .cancel (by simp)
    dsimp only
    rw [same]
    exact ⟨rfl,pinned,fun s prompt => (blocked _ _ s prompt (.inr (.inl no))).1⟩

-- Do not conflate refusal of the next counter with undoing cleanup. A
-- re-pin can have succeeded even though the launch sample has gone stale.
@[coder_level 3] theorem lateLoss {l : Lease} {seen : Option Pin} {xs : List Samples} {t : Trace}
    (h : replay l seen xs = some t) (last : Option Pin)
    (lost : last ≠ some (atGeneration l (xs.length + 1))) :
    let d := tick l t .cancel
    let s := {sampleAt l xs.length with launch := last}
    repin l d s = some (atGeneration l (xs.length + 1)) ∧
    counter l d s 30 = none ∧ replay l seen (xs ++ [s]) = none ∧
    d.chat.pending = none ∧ d.wire = t.wire ∧ d.usage = t.usage ∧
    ∀ file call, perform (authority l d s) file call = .skipped := by
  obtain ⟨_,grant,alive,pending,epoch,_⟩ := history h
  obtain ⟨p,hp⟩ := Option.isSome_iff_exists.mp pending
  obtain ⟨drop,_,same,_,_,_,wire,usage,_⟩ := cancel l t p 0 alive hp
  let s := {sampleAt l xs.length with launch := last}
  have ne : s ≠ exactSamples l (tick l t .cancel) := by
    intro eq
    exact lost (by simpa only [s, exactSamples, sampleAt, same, epoch] using congrArg Samples.launch eq)
  obtain ⟨refused,skipped⟩ := blocked _ _ _ 30 (.inl ne)
  refine ⟨?_,refused,?_,((drop_iff ..).mp drop).2.2.1,wire,usage,skipped⟩
  · simp [repin,drop,recheck,checked,sampleAt,grant,same,epoch]
  · rw [snoc,h]; exact refused

namespace Controls

@[coder_level 0] def lease : Lease := ⟨registered,1,⟨⟨1,2,3,4⟩,7,8⟩⟩

@[coder_level 4] theorem witness (n : Nat) :
    let t := run .graph (key lease) (events lease n)
    replay lease (some lease.original) (honest lease n) = some t ∧
    broker lease t = some (atGeneration lease n) ∧
    SigilEditor.Valid (key lease) t ∧ t.usage.calls = 3 + n := by
  have h := reachable lease rfl rfl n
  obtain ⟨ok,calls,pin⟩ := accounting h
  rw [honest_length] at pin calls
  exact ⟨h,pin,ok,calls⟩

-- Same full trace as the original reset prediction, including its completion.
@[coder_level 4] theorem reset :
    let initial := run .graph 1 (events lease 0)
    let d := tick lease initial .cancel
    let next := sampleAt lease 0
    let fresh := atGeneration lease 1
    let final := run .graph 1 SigilEditor.reset
    broker lease initial = some lease.original ∧ broker lease d = none ∧
    repin lease d next = some fresh ∧ authority lease d next = .workspace ∧
    (replay lease (some lease.original) [next]).map (fun t => tick lease t (.complete 31)) =
      some final ∧ final.counts = [1,1] ∧ final.stops = [.endTurn,.cancelled,.endTurn] ∧
    final.chat.live = some ⟨1,true,1,false,1⟩ ∧ final.usage.calls = 5 := by
  have h := (witness 1).1
  change replay lease (some lease.original) [sampleAt lease 0] = _ at h
  refine ⟨rfl,rfl,rfl,rfl,?_,rfl,rfl,rfl,rfl⟩
  rw [h]; rfl

-- A naive re-use of the last successful check would still pass after
-- cancellation. The unguarded Editor transition also cannot see pin loss.
@[coder_level 4] theorem oldOnly :
    let d := tick lease (run .graph 1 (events lease 0)) .cancel
    let old := some lease.original
    current registered lease.original.id (old.map Pin.id) = .workspace ∧
    (tick lease d (.launch 30 .counter)).chat.live = some ⟨1,true,1,false,1⟩ ∧
    counter lease d ⟨old,old,old,old⟩ 30 = none ∧
    counter lease d ⟨old,none,none,none⟩ 30 = none := by
  exact ⟨rfl,rfl,rfl,rfl⟩

-- Mutating a single boundary cannot be repaired by matching later samples.
@[coder_level 4] theorem substitutions :
    let p := some lease.original
    let good := sampleAt lease 0
    let fresh := atGeneration lease 1
    let denied := fun s => replay lease p [s] = none
    denied {good with prior := none} ∧ denied {good with prior := some fresh} ∧
    denied {good with publication := none} ∧ denied {good with publication := p} ∧
    denied {good with readback := none} ∧ denied {good with readback := p} ∧
    denied {good with launch := none} ∧ denied {good with launch := p} ∧
    denied {good with launch := some {fresh with id := {fresh.id with project := 5}}} ∧
    replay lease p [good,good] = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

@[coder_level 4] theorem registration :
    let old := some lease.original
    let fresh := atGeneration lease 1
    let replace := fun p : Pin => replay lease old [⟨old,some p,some p,some p⟩] = none
    replace {fresh with active := 9} ∧ replace {fresh with removed := 9} ∧
    select SigilEditorGuard.agent = .workspace ∧
    replay {lease with request := SigilEditorGuard.agent} old [] = none ∧
    replay {lease with request := {registered with mcp := false}} old [] = none ∧
    replay lease none [] = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end Controls
end Coder.SigilEditorRenewal
