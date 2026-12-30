import Coder.System.Coupled
import Coder.System.PublishPair
import Coder.System.Fence

/-! A delayed logical publication of a two-reply writer. The initial
certificate is for a post-send segment. Only the paired publication can
replace the desk; there is no single-reply commit or host-only save. -/
namespace Coder.System.PairPort
open SecondWriter (Plan Node)
open PublishPair (Image image Submit)

@[coder_level 1] structure Key where
  address : Fence.Address
  writer : Lease.Key
  attempt : Nat
  payload : Image

@[coder_level 1] inductive Result where
  | failed | uncertain | saved (payload : Image)

@[coder_level 1] inductive Host where
  | idle (x : Node) (next : Nat)
  | writing (x : Node) (k : Key)
  | unknown (x : Node) (k : Key)
  | published (desk : Refresh.State) (k : Key)

@[coder_level 0] def desk : Host → Refresh.State
  | .idle x _ | .writing x _ | .unknown x _ => x.1
  | .published d _ => d

@[coder_level 1] inductive Action where
  | advance (e : SecondWriter.Event)
  | write (k : Key)
  | consume (k : Key) (r : Result)

@[coder_level 1] abbrev State := Coupled.State Host Key Result
@[coder_level 1] abbrev Event := Coupled.Event Action Key Result

@[coder_level 1] def route : Port.Event Key Result → Option Action
  | .issue k => some (.write k)
  | .consume k r => some (.consume k r)
  | _ => none

@[coder_level 1] def fits (k : Key) : Result → Prop
  | .saved i => i = k.payload
  | _ => True

@[coder_level 1] def check : Event → Prop
  | .localStep (.advance _) => True
  | .localStep _ => False
  | .operation (.produce k r) => fits k r
  | _ => True

variable (p : Bridge.Profile) (q : Plan) (dst : Fence.Address)

-- No assumed ownership certificate in the issue guard.
@[coder_level 2] def Shape (x : Node) (k : Key) : Prop :=
  k.address = dst ∧ k.writer = q.key ∧ ∃ l, x.2 = .done l ∧ k.payload = image p q l

@[coder_level 3] def Authorized (x : Node) (k : Key) : Prop :=
  k.address = dst ∧ PublishPair.Allowed p q x k.writer k.payload

@[coder_level 3] theorem authorize {x k} (reach : Reachable (SecondWriter.system p q) x)
    (shape : Shape p q dst x k) : Authorized p q dst x k ∧
      Submit p q x k.writer k.payload true (PublishPair.close x.1 k.writer k.payload) := by
  have hit := (PublishPair.decide_save p q reach k.writer k.payload).2.1.mpr shape.2
  exact ⟨⟨shape.1,by cases hit with | saved ok => exact ok⟩,hit⟩

@[coder_level 3] inductive Move : Host → Action → Host → Prop where
  | advance {x y n e} : SecondWriter.Step p q x e y → Move (.idle x n) (.advance e) (.idle y n)
  | issue {x k} : Shape p q dst x k → Move (.idle x k.attempt) (.write k) (.writing x k)
  | failed {x k} : Move (.writing x k) (.consume k .failed) (.idle x (k.attempt+1))
  | uncertain {x k} : Move (.writing x k) (.consume k .uncertain) (.unknown x k)
  | saved {x k d} : Submit p q x k.writer k.payload true d →
      Move (.writing x k) (.consume k (.saved k.payload)) (.published d k)

@[coder_level 3] def Start : Host → Prop
  | .idle x 0 => Reachable (SecondWriter.system p q) x
  | _ => False

@[coder_invariant, coder_level 3] def Valid : Host → Prop
  | .idle x _ => Reachable (SecondWriter.system p q) x
  | .writing x k | .unknown x k => Reachable (SecondWriter.system p q) x ∧ Shape p q dst x k
  | .published d k => ∃ x, Reachable (SecondWriter.system p q) x ∧ Shape p q dst x k ∧
      Submit p q x k.writer k.payload true d

@[coder_level 3] def Permitted : Host → Action → Prop
  | .idle x _, .advance e => SecondWriter.Allowed p q x e
  | .idle x n, .write k => n = k.attempt ∧ Authorized p q dst x k
  | .writing x j, .consume k r => j = k ∧ Authorized p q dst x k ∧ fits k r
  | _, _ => False

@[coder_level 3] def host : Machine Host Action :=
  ⟨Start p q,Move p q dst,Valid p q dst,Permitted p q dst⟩

@[coder_level 3] theorem host_safe : Safe (host p q dst) := by
  constructor
  · intro s h
    change Start p q s at h
    cases s with
    | idle x n => cases n with | zero => exact h | succ => contradiction
    | _ => contradiction
  · intro s e t v h
    change Move p q dst s e t at h
    change Valid p q dst s at v
    cases h with
    | advance step => exact ⟨(SecondWriter.safe p q).dispatch v step,.next v step⟩
    | issue shape => exact ⟨⟨rfl,(authorize p q dst v shape).1⟩,v,shape⟩
    | failed => exact ⟨⟨rfl,(authorize p q dst v.1 v.2).1,trivial⟩,v.1⟩
    | uncertain => exact ⟨⟨rfl,(authorize p q dst v.1 v.2).1,trivial⟩,v⟩
    | saved hit => exact ⟨⟨rfl,(authorize p q dst v.1 v.2).1,rfl⟩,_,v.1,v.2,hit⟩

@[coder_invariant, coder_level 3] def Joined (s : State) : Prop :=
  match s.channel.slot with
  | none => ∀ x k, s.host ≠ .writing x k
  | some (k,f) => (∃ x, s.host = .writing x k) ∧ ∀ r, f = .answered r → fits k r

@[coder_level 3] def Pending (s : State) (k : Key) :=
  ∃ x, s.host = .writing x k ∧ Authorized p q dst x k

@[coder_level 3] def Authority (s : State) : Event → Prop
  | .operation (.launch k) => Pending p q dst s k
  | .operation (.produce k r) | .operation (.enqueue k r) => Pending p q dst s k ∧ fits k r
  | .operation (.consume k r) => Pending p q dst s k ∧ fits k r ∧ s.channel.queue = some (k,r)
  | e => check e

@[coder_level 3] def profile : Coupled.Profile Host Action Key Result :=
  ⟨host p q dst,route,check,Joined,Authority p q dst⟩
@[coder_level 3] abbrev system := Coupled.system (profile p q dst)

@[coder_level 3] theorem occupied {s : State} {k f} (v : Valid p q dst s.host) (j : Joined s)
    (eq : s.channel.slot = some (k,f)) :
    Pending p q dst s k ∧ ∀ r, f = .answered r → fits k r := by
  unfold Joined at j; rw [eq] at j
  obtain ⟨⟨x,h⟩,ok⟩ := j
  rw [h] at v
  exact ⟨⟨x,h,(authorize p q dst v.1 v.2).1⟩,ok⟩

@[coder_level 3] theorem preserve (s : State) (e : Event) (t : State)
    (v : Coupled.Valid (profile p q dst) s) (hit : Coupled.Step (profile p q dst) s e t) :
    Authority p q dst s e ∧ Joined t := by
  obtain ⟨s,c⟩ := s
  obtain ⟨t,d⟩ := t
  obtain ⟨v,ok,j⟩ := v
  obtain ⟨allow,h,g⟩ := hit
  change Valid p q dst s at v
  change Joined ⟨s,c⟩ at j
  change check e at allow
  cases e with
  | localStep e =>
    change d = c at g; subst d
    change Move p q dst s e t at h
    cases h with
    | advance =>
      refine ⟨trivial,?_⟩
      unfold Joined at j ⊢
      cases eq : c.slot <;> simp [eq] at j ⊢
    | _ => contradiction
  | operation e =>
    change Port.Step c e d at g
    cases g with
    | issue eq =>
      change Move p q dst s (.write _) t at h
      cases h
      exact ⟨trivial,⟨_,rfl⟩,by simp⟩
    | launch eq =>
      change t = s at h; subst t
      have pen := (occupied p q dst v j eq).1
      obtain ⟨x,a,auth⟩ := pen
      exact ⟨⟨x,a,auth⟩,⟨x,a⟩,by simp⟩
    | produce eq =>
      change t = s at h; subst t
      have pen := (occupied p q dst v j eq).1
      obtain ⟨x,a,auth⟩ := pen
      exact ⟨⟨⟨x,a,auth⟩,allow⟩,⟨x,a⟩,by rintro _ h; cases h; exact allow⟩
    | enqueue eq _ =>
      change t = s at h; subst t
      have pen := occupied p q dst v j eq
      exact ⟨⟨pen.1,pen.2 _ rfl⟩,j⟩
    | @consume k r eq =>
      have pen := occupied p q dst v j (ok.2 _ _ eq)
      refine ⟨⟨pen.1,pen.2 _ rfl,eq⟩,?_⟩
      change Move p q dst s (.consume k r) t at h
      cases h <;> simp [Joined]
    | reject _ =>
      change t = s at h; subst t
      exact ⟨trivial,j⟩

@[coder_level 3] theorem safe : Safe (system p q dst) := by
  apply Coupled.safe _ (host_safe p q dst) _ (preserve p q dst)
  rintro ⟨s,c⟩ ⟨init,rfl⟩
  change Start p q s at init
  change Joined ⟨s,{}⟩
  cases s <;> simp [Joined] <;> contradiction

@[coder_level 3] abbrev Trace := Execution (system p q dst) (fun e => [e])

variable {s t : State} {es : List Event} {e : Event} {k : Key}

@[coder_level 3] theorem project (run : Trace p q dst s es t) :
    Execution (Port.system Key Result) (fun e => [e]) s.channel
      (es.filterMap Coupled.channelEvent) t.channel ∧
    Execution (host p q dst) (fun e => [e]) s.host
      (es.filterMap (Coupled.hostEvent (profile p q dst))) t.host :=
  ⟨Coupled.project (Coupled.channel (profile p q dst)) run,
   Coupled.project (Coupled.host (profile p q dst)) run⟩

-- Desk-changing steps cannot be classified as local or silent events.
@[coder_level 3] theorem visible (hit : Coupled.Step (profile p q dst) s e t)
    (changeDesk : desk t.host ≠ desk s.host) :
    ∃ x k d, e = .operation (.consume k (.saved k.payload)) ∧ s.host = .writing x k ∧
      t.host = .published d k ∧ Submit p q x k.writer k.payload true d := by
  obtain ⟨a,c⟩ := s
  obtain ⟨b,f⟩ := t
  obtain ⟨ok,h,_⟩ := hit
  change desk b ≠ desk a at changeDesk
  change check e at ok
  cases e with
  | localStep e =>
    change Move p q dst a e b at h
    cases h with
    | advance step => exact (changeDesk (SecondWriter.simulate p q step).1.symm).elim
    | _ => contradiction
  | operation op =>
    cases op with
    | issue k => change Move p q dst a (.write k) b at h; cases h; exact (changeDesk rfl).elim
    | consume k r =>
      change Move p q dst a (.consume k r) b at h
      cases h with
      | saved pub => exact ⟨_,_,_,rfl,rfl,rfl,pub⟩
      | _ => exact (changeDesk rfl).elim
    | _ => change b = a at h; subst b; exact (changeDesk rfl).elim

@[coder_level 3] theorem predecessor {d l}
    (done : Reachable (SecondWriter.system p q) (d,.done l)) :
    Reachable (SecondWriter.system p q) (d,.held l) := by
  cases done with
  | start init => cases init.2
  | next prev hit =>
    change SecondWriter.Step p q _ _ (d,.done l) at hit
    cases hit; exact prev

-- The actual terminal desk, not another witness built from the same plan.
@[coder_level 3] theorem publication {d} (v : Valid p q dst (.published d k)) :
    ∃ old l, Reachable (SecondWriter.system p q) (old,.done l) ∧
      k.address = dst ∧ k.writer = q.key ∧ k.payload = image p q l ∧
      Bridge.Owns p old k.writer ∧ Submit p q (old,.done l) k.writer k.payload true d ∧
      Refresh.Valid p.fd p.cfg d ∧ WriterStop.Retired p d k.writer ∧
      d.lock.core.disk = k.payload.saved ∧ d.lock.core.disk.state.bill.calls = 2 ∧
      Lineage.Linked p.origin k.payload.journal d.lock.core.disk.state ∧
      (k.payload.journal.map Lineage.Entry.stamp).Nodup ∧ d ≠ old ∧
      ∀ j a u, Refresh.Step p.fd p.cfg old (.commit j a) u → u.lock.core.disk ≠ d.lock.core.disk := by
  obtain ⟨⟨old,point⟩,reach,shape,hit⟩ := v
  have own := (authorize p q dst reach shape).1.2.2.1
  obtain ⟨addr,key,l,eq,payload⟩ := shape
  change point = .done l at eq; subst point
  obtain ⟨valid,retired,disk,_,_,link,stamps,_⟩ := PublishPair.published p q reach hit
  refine ⟨old,l,reach,addr,key,payload,own,hit,valid,retired,disk,?_,by rw [disk]; exact link,stamps,?_,?_⟩
  · rw [disk,payload]; rfl
  · intro same
    have freed := retired.1
    rw [same,own.1] at freed; contradiction
  · intro j a u edge
    rw [disk,payload]
    exact SecondWriter.no_single_commit p q (predecessor p q reach) edge

@[coder_level 3] theorem confirmed {i : Image} (reach : Reachable (system p q dst) s)
    (hit : Coupled.Step (profile p q dst) s (.operation (.consume k (.saved i))) t) :
    ∃ x d, s.host = .writing x k ∧ Reachable (SecondWriter.system p q) x ∧
      s.channel.queue = some (k,.saved i) ∧ i = k.payload ∧ Authorized p q dst x k ∧
      Submit p q x k.writer i true d ∧ t.host = .published d k ∧
      d ≠ x.1 ∧ WriterStop.Retired p d k.writer ∧ d.lock.core.disk = i.saved ∧
      ∀ j a u, Refresh.Step p.fd p.cfg x.1 (.commit j a) u → u.lock.core.disk ≠ d.lock.core.disk := by
  obtain ⟨a,c⟩ := s
  obtain ⟨b,f⟩ := t
  have v := (safe p q dst).reachable reach
  have auth := (preserve p q dst _ _ _ v hit).1
  have hostStep := hit.2.1
  change Move p q dst a (.consume k (.saved i)) b at hostStep
  cases hostStep with
  | @saved x k d sub =>
    change Coupled.Valid (profile p q dst) _ at v
    have vx : Valid p q dst (.writing x k) := v.1
    have pub := (PublishPair.published p q vx.1 sub)
    have ok := (authorize p q dst vx.1 vx.2).1
    refine ⟨x,d,rfl,vx.1,auth.2.2,rfl,ok,sub,rfl,?_,pub.2.1,pub.2.2.1,?_⟩
    · intro same
      have freed := pub.2.1.1
      rw [same,ok.2.2.1.1] at freed; contradiction
    · intro j a u edge
      obtain ⟨l,point,payload⟩ := vx.2.2.2
      obtain ⟨old,x⟩ := x
      change x = .done l at point; subst x
      rw [pub.2.2.1,payload]
      exact SecondWriter.no_single_commit p q (predecessor p q vx.1) edge

-- The attempt number is not a free retry label. It counts retired
-- operations on this one channel, from zero at the segment entrance.
@[coder_level 0] def number : Host → Nat
  | .idle _ n => n
  | .writing _ k => k.attempt
  | .unknown _ k | .published _ k => k.attempt+1

@[coder_invariant, coder_level 3] def Clock (s : State) := number s.host = s.channel.retired

@[coder_level 3] theorem clock_step (ih : Clock s) (step : Coupled.Step (profile p q dst) s e t) :
    Clock t := by
  obtain ⟨a,c⟩ := s
  obtain ⟨b,d⟩ := t
  obtain ⟨checkE,h,g⟩ := step
  change number a = c.retired at ih
  change number b = d.retired
  change check e at checkE
  cases e with
  | localStep e =>
    change d = c at g; subst d
    change Move p q dst a e b at h
    cases h with
    | advance => exact ih
    | _ => contradiction
  | operation op =>
    change Port.Step c op d at g
    cases g with
    | issue => change Move p q dst a (.write _) b at h; cases h; exact ih
    | consume =>
      change Move p q dst a (.consume _ _) b at h
      cases h <;> exact congrArg Nat.succ ih
    | _ => change b = a at h; subst b; exact ih

@[coder_level 3] theorem clock (reach : Reachable (system p q dst) s) : Clock s := by
  induction reach with
  | @start s init =>
    obtain ⟨a,c⟩ := s
    obtain ⟨init,rfl⟩ := init
    change Start p q a at init
    cases a with
    | idle x n => cases n with | zero => rfl | succ => contradiction
    | _ => contradiction
  | next _ step ih => exact clock_step p q dst ih step

@[coder_level 3] theorem issue_iff {x n c} (free : c.slot = none) :
    (∃ u, Coupled.Step (profile p q dst) ⟨.idle x n,c⟩ (.operation (.issue k)) u) ↔
      n = k.attempt ∧ Shape p q dst x k := by
  constructor
  · rintro ⟨⟨a,_⟩,_,h,_⟩
    change Move p q dst (.idle x n) (.write k) a at h
    cases h with | issue shape => exact ⟨rfl,shape⟩
  · rintro ⟨rfl,shape⟩
    exact ⟨⟨.writing x k,_⟩,trivial,Move.issue shape,Port.Step.issue free⟩

@[coder_level 3] theorem retry (reach : Reachable (system p q dst) s)
    (hit : Coupled.Step (profile p q dst) s (.operation (.consume k .failed)) t) :
    ∃ x, s.host = .writing x k ∧ t.host = .idle x (k.attempt+1) ∧
      Authorized p q dst x k ∧ t.channel.retired = k.attempt+1 ∧
      (∀ a u, ¬Coupled.Step (profile p q dst) t (.localStep a) u) ∧
      ∀ j, (∃ u, Coupled.Step (profile p q dst) t (.operation (.issue j)) u) ↔
        j = {k with attempt := k.attempt+1} := by
  obtain ⟨a,c⟩ := s
  obtain ⟨b,d⟩ := t
  have num := clock p q dst (.next reach hit)
  have v := (safe p q dst).reachable reach
  obtain ⟨_,h,g⟩ := hit
  change Move p q dst a (.consume k .failed) b at h
  change Port.Step c (.consume k .failed) d at g
  cases h with
  | @failed x k =>
    have vx : Valid p q dst (.writing x k) := v.1
    have free : d.slot = none := by cases g; rfl
    refine ⟨x,rfl,rfl,(authorize p q dst vx.1 vx.2).1,Eq.symm num,?_,?_⟩
    · rintro action ⟨u,f⟩ ⟨chk,edge,_⟩
      change check (.localStep action) at chk
      change Move p q dst (.idle x (k.attempt+1)) action u at edge
      generalize k.attempt+1 = n at edge
      cases edge with
      | issue => contradiction
      | advance step =>
        obtain ⟨l,eq,_⟩ := vx.2.2.2
        cases step <;> cases eq
    · intro j
      rw [issue_iff p q dst free]
      obtain ⟨addr,key,l,eq,pay⟩ := vx.2
      constructor
      · rintro ⟨n,addr',key',l',eq',pay'⟩
        cases eq'.symm.trans eq
        cases j; simp_all
      · rintro rfl; exact ⟨rfl,addr,key,l,eq,pay⟩

-- A frozen writer cannot issue even with an empty channel. Every
-- remaining step is a visible, non-mutating rejected proposal.
@[coder_level 3] theorem frozen (off : ∀ a h, ¬ Move p q dst s.host a h)
    (empty : s.channel.slot = none) (run : Trace p q dst s es t) :
    t = s ∧ ∀ e ∈ es, ∃ k r, e = .operation (.reject k r) := by
  induction run with
  | nil => simp
  | @cons a e b xs z hit tail ih =>
    obtain ⟨_,h,g⟩ := hit
    cases e with
    | localStep => exact (off _ _ h).elim
    | operation op =>
      obtain ⟨a,c⟩ := a
      obtain ⟨b,d⟩ := b
      change Port.Step c op d at g
      change c.slot = none at empty
      cases g with
      | issue | consume => exact (off _ _ h).elim
      | launch eq | produce eq | enqueue eq => rw [empty] at eq; contradiction
      | reject =>
        change b = a at h; subst b
        obtain ⟨same,rest⟩ := ih off empty
        refine ⟨same,?_⟩
        intro e mem
        rcases List.mem_cons.mp mem with rfl|mem
        · exact ⟨_,_,rfl⟩
        · exact rest e mem

-- Both confirmation and uncertainty retire this attempt without
-- enabling another save; only definite noncommit can reopen the slot.
@[coder_level 3] theorem final_suffix {r : Result} {u}
    (hit : Coupled.Step (profile p q dst) s (.operation (.consume k r)) t)
    (stop : r ≠ .failed) (tail : Trace p q dst t es u) :
    u = t ∧ ∀ e ∈ es, ∃ j v, e = .operation (.reject j v) := by
  obtain ⟨a,c⟩ := s
  obtain ⟨b,d⟩ := t
  obtain ⟨_,h,g⟩ := hit
  change Move p q dst a (.consume k r) b at h
  change Port.Step c (.consume k r) d at g
  apply frozen p q dst _ _ tail
  · intro act next step
    change Move p q dst b act next at step
    cases h with
    | failed => contradiction
    | saved | uncertain => cases step
  · cases g; rfl

@[coder_level 3] theorem uncertainty (hit : Coupled.Step (profile p q dst) s
    (.operation (.consume k .uncertain)) t) :
    ∃ x, s.host = .writing x k ∧ t.host = .unknown x k ∧
      ∀ xs u, Trace p q dst t xs u → u = t ∧ ∀ e ∈ xs, ∃ j r, e = .operation (.reject j r) := by
  obtain ⟨a,c⟩ := s
  obtain ⟨b,d⟩ := t
  have h := hit.2.1
  change Move p q dst a (.consume k .uncertain) b at h
  cases h
  exact ⟨_,rfl,rfl,fun _ _ => final_suffix p q dst hit (by simp)⟩

@[coder_level 1] theorem tick {u} (step : Coupled.Step (profile p q dst) s e t)
    (tail : Trace p q dst t es u) : Trace p q dst s (e :: es) u := .cons step tail

-- Lift only a genuine local writer execution. The publication itself
-- stays visible in the extended host; it is NOT projected to a stutter
-- on the old SecondWriter node.
@[coder_level 0] def localEvent (e : SecondWriter.Event) : Event := .localStep (.advance e)

@[coder_level 3] theorem lift {x y xs n c} (run : SecondWriter.Trace p q x xs y) :
    Trace p q dst ⟨.idle x n,c⟩ (xs.map localEvent) ⟨.idle y n,c⟩ := by
  induction run with
  | nil => exact .nil
  | @cons a e b _ _ step _ ih =>
    exact tick p q dst (e := localEvent e) (t := ⟨.idle b n,c⟩) ⟨trivial,Move.advance step,rfl⟩ ih

@[coder_level 2] theorem append {u fs} (a : Trace p q dst s es t) (b : Trace p q dst t fs u) :
    Trace p q dst s (es ++ fs) u := by
  induction a with
  | nil => exact b
  | cons step _ ih => rw [List.append_assoc]; exact .cons step (ih b)

@[coder_level 0] def key (l : Sigil.Ledger) (n : Nat) : Key := ⟨dst,q.key,n,image p q l⟩

-- Resolve the structural match on the source of an actual issue, including
-- a retry. Derive the exact payload and writer rights, not just key equality.
@[coder_level 3] theorem issued (reach : Reachable (system p q dst) s)
    (hit : Coupled.Step (profile p q dst) s (.operation (.issue k)) t) :
    ∃ d l, s.host = .idle (d,.done l) k.attempt ∧ t.host = .writing (d,.done l) k ∧
      k = key p q dst l s.channel.retired ∧ Bridge.Owns p d k.writer ∧
      SecondWriter.Posted p q d l ∧ Reachable (SecondWriter.system p q) (d,.held l) := by
  obtain ⟨a,c⟩ := s
  obtain ⟨b,f⟩ := t
  have v := (safe p q dst).reachable reach
  have num := clock p q dst reach
  have edge := hit.2.1
  change Move p q dst a (.write k) b at edge
  cases edge with
  | @issue x k shape =>
    have h : Reachable (SecondWriter.system p q) x := v.1
    have own := (authorize p q dst h shape).1.2.2.1
    obtain ⟨d,stage⟩ := x
    obtain ⟨addr,writer,l,eq,payload⟩ := shape
    change stage = .done l at eq; subst stage
    refine ⟨d,l,rfl,rfl,?_,own,SecondWriter.posted_once p q h,predecessor p q h⟩
    change k.attempt = c.retired at num
    cases k; simp_all [key]

-- When the consumer has not taken the current result the entire writer,
-- not merely its desk, is fixed through launches, enqueues and refusals.
@[coder_level 3] theorem waiting {x} (start : s.host = .writing x k)
    (run : Trace p q dst s es t) (openSlot : ∀ r, .operation (.consume k r) ∉ es) :
    t.host = .writing x k := by
  induction run with
  | nil => exact start
  | @cons a e b xs u hit _ ih =>
    refine ih ?_ (fun r mem => openSlot r (List.mem_cons_of_mem _ mem))
    obtain ⟨ok,h,_⟩ := hit
    rw [start] at h
    cases e with
    | localStep e =>
      change Move p q dst (.writing x k) e b.host at h
      change check (.localStep e) at ok
      generalize b.host = target at h
      cases h <;> contradiction
    | operation op =>
      cases op with
      | issue j => change Move p q dst (.writing x k) (.write j) b.host at h; cases h
      | consume j r =>
        change Move p q dst (.writing x k) (.consume j r) b.host at h
        have same : k = j := by generalize b.host = target at h; cases h <;> rfl
        subst j; exact (openSlot r (by simp)).elim
      | _ => exact h

@[coder_level 1] def idle (x : Node) (n : Nat) : State :=
  ⟨.idle x n,{issued := n,retired := n}⟩
@[coder_level 1] def queued (x : Node) (k : Key) (r : Result) : State :=
  ⟨.writing x k,⟨some (k,.answered r),some (k,r),k.attempt+1,k.attempt⟩⟩
@[coder_level 0] def stage (k : Key) (r : Result) : List Event :=
  [.operation (.issue k),.operation (.launch k),.operation (.produce k r),.operation (.enqueue k r)]

@[coder_level 3] theorem delay {x r} (shape : Shape p q dst x k) (ok : fits k r) :
    Trace p q dst (idle x k.attempt) (stage k r) (queued x k r) := by
  let c : Port.State Key Result := {issued := k.attempt,retired := k.attempt}
  let a := {c with slot := some (k,.issued),issued := k.attempt+1}
  let b := {a with slot := some (k,.working)}
  let f := {b with slot := some (k,.answered r)}
  refine tick p q dst (e := .operation (.issue k)) (t := ⟨.writing x k,a⟩)
    ⟨trivial,Move.issue shape,Port.Step.issue rfl⟩ ?_
  refine tick p q dst (e := .operation (.launch k)) (t := ⟨.writing x k,b⟩)
    ⟨trivial,rfl,Port.Step.launch rfl⟩ ?_
  refine tick p q dst (e := .operation (.produce k r)) (t := ⟨.writing x k,f⟩)
    ⟨ok,rfl,Port.Step.produce rfl⟩ ?_
  exact tick p q dst (e := .operation (.enqueue k r)) (t := queued x k r)
    ⟨trivial,rfl,Port.Step.enqueue rfl rfl⟩ .nil

@[coder_level 3] theorem refuse {x r j v} (ne : (k,r) ≠ (j,v)) :
    let src := queued x k r
    Coupled.Step (profile p q dst) src (.operation (.reject j v)) src ∧
    ∀ u, ¬Coupled.Step (profile p q dst) src (.operation (.consume j v)) u := by
  intro src
  have miss : src.channel.queue ≠ some (j,v) := fun h => ne (Option.some.inj h)
  refine ⟨⟨trivial,rfl,Port.Step.reject miss⟩,?_⟩
  rintro ⟨a,c⟩ ⟨_,_,g⟩
  change Port.Step _ (.consume j v) _ at g
  cases g; contradiction

@[coder_level 0] def sessionPath (l : Sigil.Ledger) :=
  (SecondWriter.path p q l ++ [SecondWriter.settle p q l]).map localEvent

@[coder_level 3] theorem segment {d l}
    (held : Reachable (SecondWriter.system p q) (d,.held l)) :
    (system p q dst).init (idle (d,.first) 0) ∧
    Trace p q dst (idle (d,.first) 0) (sessionPath p q l) (idle (d,.done l) 0) := by
  have launch := ((SecondWriter.safe p q).reachable held).1
  have run := (SecondWriter.common p q held).1
  have endStep := (SecondWriter.finish p q held).1
  have finish : SecondWriter.Trace p q (d,.held l) [SecondWriter.settle p q l] (d,.done l) :=
    .cons endStep .nil
  refine ⟨⟨Reachable.start ⟨launch,rfl⟩,rfl⟩,?_⟩
  unfold sessionPath; rw [List.map_append]
  exact append p q dst (lift p q dst run) (lift p q dst finish)

@[coder_level 0] def retryPath (a b : Key) : List Event :=
  stage a .failed ++ [.operation (.reject a (.saved a.payload)),.operation (.consume a .failed)] ++
  stage b (.saved b.payload) ++
    [.operation (.reject a (.saved a.payload)),.operation (.consume b (.saved b.payload))]

@[coder_level 1] def closed (d : Refresh.State) (k : Key) : State :=
  ⟨.published (PublishPair.close d k.writer k.payload) k,
    {issued := k.attempt+1, retired := k.attempt+1}⟩

-- Two different negative controls on this run: first a forged success
-- with the right key, then an identical saved payload with the old key.
@[coder_level 3] theorem publish_retry {d l}
    (done : Reachable (SecondWriter.system p q) (d,.done l)) :
    let x : Node := (d,.done l)
    let a := key p q dst l 0
    let b := key p q dst l 1
    let wrong := Result.saved a.payload
    Trace p q dst (idle x 0) (retryPath a b) (closed d b) ∧
    (∀ u, ¬Coupled.Step (profile p q dst) (queued x a .failed) (.operation (.consume a wrong)) u) ∧
    (∀ u, ¬Coupled.Step (profile p q dst) (queued x b (.saved b.payload)) (.operation (.consume a wrong)) u) := by
  intro x a b wrong
  have shapeA : Shape p q dst x a := ⟨rfl,rfl,l,rfl,rfl⟩
  have shapeB : Shape p q dst x b := ⟨rfl,rfl,l,rfl,rfl⟩
  have first := delay p q dst (r := .failed) shapeA trivial
  have second := delay p q dst (r := .saved b.payload) shapeB rfl
  have forged := refuse p q dst (x := x) (k := a) (r := .failed) (j := a) (v := wrong)
    (by intro h; have bad : Result.failed = Result.saved a.payload := (Prod.mk.inj h).2; cases bad)
  have stale := refuse p q dst (x := x) (k := b) (r := .saved b.payload) (j := a) (v := wrong)
    (by intro h; have bad : 1 = (0 : Nat) := congrArg Key.attempt (Prod.mk.inj h).1; cases bad)
  have failed : Coupled.Step (profile p q dst) (queued x a .failed)
      (.operation (.consume a .failed)) (idle x 1) := ⟨trivial,Move.failed,Port.Step.consume rfl⟩
  have submit := (authorize p q dst done shapeB).2
  have saved : Coupled.Step (profile p q dst) (queued x b (.saved b.payload))
      (.operation (.consume b (.saved b.payload))) (closed d b) :=
    ⟨trivial,Move.saved submit,Port.Step.consume rfl⟩
  refine ⟨?_,forged.2,stale.2⟩
  exact append p q dst (append p q dst (append p q dst first
    (tick p q dst forged.1 (tick p q dst failed .nil))) second)
    (tick p q dst stale.1 (tick p q dst saved .nil))

@[coder_level 3] theorem unknown_path {d l}
    (done : Reachable (SecondWriter.system p q) (d,.done l)) :
    let x : Node := (d,.done l)
    let a := key p q dst l 0
    let stop : State := ⟨.unknown x a,{issued := 1,retired := 1}⟩
    Trace p q dst (idle x 0) (stage a .uncertain ++ [.operation (.consume a .uncertain)]) stop ∧
    (∀ xs u, Trace p q dst stop xs u → u = stop) ∧ Bridge.Owns p (desk stop.host) a.writer := by
  intro x a stop
  have shape : Shape p q dst x a := ⟨rfl,rfl,l,rfl,rfl⟩
  have h : Coupled.Step (profile p q dst) (queued x a .uncertain)
      (.operation (.consume a .uncertain)) stop := ⟨trivial,Move.uncertain,Port.Step.consume rfl⟩
  obtain ⟨_,_,_,freeze⟩ := uncertainty p q dst h
  exact ⟨append p q dst (delay p q dst shape trivial) (tick p q dst h .nil),
    fun xs u tail => (freeze xs u tail).1,(authorize p q dst done shape).1.2.2.1⟩

@[coder_level 4] theorem witness (graph : Bool) (address : Fence.Address) :
    let p := SecondWriter.Example.profile graph
    let q := SecondWriter.Example.plan
    let l : Sigil.Ledger := ⟨1,[Mixed.second,Mixed.first]⟩
    let a := key p q address l 0
    let b := key p q address l 1
    let xs := sessionPath p q l ++ retryPath a b
    ∃ d, (system p q address).init (idle (d,.first) 0) ∧
      Trace p q address (idle (d,.first) 0) xs (closed d b) ∧
      Execution (Port.system Key Result) (fun e => [e]) {} (xs.filterMap Coupled.channelEvent)
        {issued := 2,retired := 2} ∧
      let t := desk (closed d b).host
      WriterStop.Retired p t q.key ∧ t.lock.core.disk.state.bill.calls = 2 ∧
      t.lock.core.disk.state.goal.used = 55 ∧
      Submit p q (d,.done l) q.key {b.payload with journal := []} false d ∧
      (∀ u, ¬Coupled.Step (profile p q address) (idle (d,.done l) 0)
        (.operation (.issue {a with payload := {a.payload with journal := []}})) u) := by
  intro p q l a b xs
  obtain ⟨d,_,_,held,_⟩ := SecondWriter.Example.witness graph
  obtain ⟨init,start⟩ := segment p q address held
  have done := Reachable.next held (SecondWriter.finish p q held).1
  have run := append p q address start (publish_retry p q address done).1
  have v := (safe p q address).reachable (run.reachable (.start init))
  have final : Valid p q address (closed d b).host := v.1
  have pub := publication p q address (d := PublishPair.close d b.writer b.payload) (k := b) final
  obtain ⟨_,_,_,_,_,_,_,_,_,retired,_⟩ := pub
  have removed := PublishPair.refused p q (d := d) (l := l) (k := q.key)
    (i := {b.payload with journal := []}) (.inr (by intro h; cases h))
  refine ⟨d,init,run,(project p q address run).1,retired,rfl,rfl,removed.1,?_⟩
  intro u step
  have gate := (issue_iff p q address (x := (d,.done l)) (n := 0)
    (c := {issued := 0,retired := 0}) (k := {a with payload := {a.payload with journal := []}}) rfl).mp ⟨u,step⟩
  exact removed.2 _ (authorize p q address done gate.2).2

end Coder.System.PairPort
