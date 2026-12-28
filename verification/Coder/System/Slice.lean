import Coder.System.Recovery
import Coder.System.Attempts

/-! First foreground slice: one submitted session, normalized attempts and
one reserved reply. A cut is a loss of the live process, not a second
reply. Recovery has no edge back to autonomous work. No physical retries,
concurrent writers, or proof of operating-system durability. Atomic
metadata and reliable recovery I/O are premises of the disk projection. -/
namespace Coder.System.Slice
open Session Recovery

@[coder_level 1] inductive Phase where
  | live (s : State)
  | down (j : Job) (cut : Cut) (disk : Disk)
  | stopped (j : Job) (cut : Cut) (disk : Disk)

@[coder_level 1] inductive Action where
  | accept (e : Event)
  | reject (e : Event)
  | crash (id : Sigil.Visit) (r : Receipt) (stamp : Nat) (base : Journal.Ledger) (cut : Cut)
  | recover

variable (c : Config)

-- Distinguish an observed refusal from an accepted, possibly idempotent,
-- input. Each transition consumes one action, including repeated failures.
inductive Step : Phase → Action → Phase → Prop
  | accept {s e t} : step c s e = some t → Step (.live s) (.accept e) (.live t)
  | reject {s e} : step c s e = none → Step (.live s) (.reject e) (.live s)
  | crash {s id r stamp base cut} : s.pending = true → id = fresh c s →
      Step (.live s) (.crash id r stamp base cut)
        (.down ⟨c,s,r,stamp,base⟩ cut (interrupt ⟨c,s,r,stamp,base⟩ cut))
  | recover {j k d} : Step (.down j k d) .recover (.stopped j k (reopen j d))
  | again {j k d} : Step (.stopped j k d) .recover (.stopped j k (reopen j d))

@[coder_invariant] def Active (s : State) : Prop :=
  Reachable (machine c) s ∧ (machine c).valid s ∧ Balanced s

@[coder_invariant] def Reserved (j : Job) : Prop :=
  j.config = c ∧ Active c j.source ∧ j.source.pending = true

@[coder_invariant] def Valid : Phase → Prop
  | .live s => Active c s
  | .down j k d => Reserved c j ∧ d = interrupt j k
  | .stopped j k d => Reserved c j ∧ d = settled j k ∧ Durable j d ∧ Balanced d.session

-- No dispatch permission for a refusal. Recovery may settle only the
-- original visit and an additional reopen cannot post it a second time.
def Allowed : Phase → Action → Prop
  | .live s, .accept e => Permit c s e
  | .live s, .reject e => ∀ t, ¬(machine c).step s e t
  | .live s, .crash id r _ _ _ => Permit c s (.post id r)
  | .down j k d, .recover => d.pending = true ∧
      Permit c j.source (.post (fresh c j.source) (reply j (committed k)))
  | .stopped j _ d, .recover => d.pending = false ∧ d.billing.last = some j.stamp ∧
      d.session.goal.status ≠ .active
  | _, _ => False

def system : Machine Phase Action where
  init p := ∃ s, (machine c).init s ∧ p = .live s
  step := Step c
  valid := Valid c
  permitted := Allowed c

theorem active {s : State} (h : Reachable (machine c) s) : Active c s :=
  ⟨h,(safe c).reachable h,Session.balanced c h⟩

@[coder_level 4] theorem safe_slice : Safe (system c) := by
  constructor
  · rintro _ ⟨s,init,rfl⟩; exact active c (.start init)
  · intro p a q valid hit
    change Valid c p at valid
    change Allowed c p a ∧ Valid c q
    cases hit with
    | accept ok => exact ⟨(safe c).dispatch valid.1 ok,active c (.next valid.1 ok)⟩
    | reject bad => exact ⟨fun t => by simp [machine,bad],valid⟩
    | crash owed eq =>
      subst_vars
      exact ⟨⟨owed,rfl,valid.2.1.2.2.2.2.2 owed⟩,⟨rfl,valid,owed⟩,rfl⟩
    | @recover j k d =>
      obtain ⟨res,rfl⟩ := valid
      obtain ⟨rfl,h,owed⟩ := res
      have auth := (post_authorized j k h.1 owed).1
      refine ⟨⟨?_,auth⟩,⟨rfl,h,owed⟩,normalize j k,durable j k h.1 owed,
        Recovery.balanced j k h.1 owed⟩
      cases k <;> rfl
    | @again j k d =>
      obtain ⟨res,rfl,durable,tokens⟩ := valid
      refine ⟨⟨rfl,rfl,Goal.no_unattended_restart _⟩,?_⟩
      rw [idempotent]; exact ⟨res,rfl,durable,tokens⟩

-- Keep all proposals, including visible rejections and repeated reopen.
@[coder_level 1] abbrev Trace := Execution (system c) (fun e => [e])

@[coder_level 1] theorem cons {p q r : Phase} {a : Action} {xs : List Action}
    (hit : Step c p a q) (tail : Trace c q xs r) : Trace c p (a :: xs) r := .cons hit tail

@[coder_level 4] theorem prefixes {p q : Phase} {xs ys : List Action} (start : Reachable (system c) p)
    (run : Trace c p (xs ++ ys) q) :
    ∃ t, Trace c p xs t ∧ Trace c t ys q ∧ Valid c t ∧
      ∀ a rest, ys = a :: rest → Allowed c t a := by
  induction xs generalizing p with
  | nil =>
    refine ⟨p,.nil,run,(safe_slice c).reachable start,?_⟩
    intro a rest eq
    subst ys
    cases run with
    | cons hit _ => exact (safe_slice c).dispatch start hit
  | cons a xs ih =>
    cases run with
    | cons hit tail =>
      obtain ⟨t,first,last,valid,ok⟩ := ih (.next start hit) tail
      exact ⟨t,cons c hit first,last,valid,ok⟩

theorem closed {j k d a t} (reach : Reachable (system c) (.stopped j k d))
    (hit : Step c (.stopped j k d) a t) :
    a = .recover ∧ t = .stopped j k d ∧ Durable j d ∧ Balanced d.session := by
  have valid : Valid c (.stopped j k d) := (safe_slice c).reachable reach
  obtain ⟨_,rfl,done,tokens⟩ := valid
  cases hit with
  | again => exact ⟨rfl,by rw [idempotent],done,tokens⟩

-- A successful request does not entitle a second in-flight send. A
-- committed reply can be closed or replayed but cannot be charged again.
@[coder_level 4] theorem witnesses :
    let j := Recovery.fixture
    let cfg := j.config
    let s := initial cfg
    let id := fresh cfg s
    let t := posted cfg j.source j.receipt
    let done := fresh cfg t
    let first : List Action := [.accept (.send id),.reject (.send id)]
    (system cfg).init (.live s) ∧
    Trace cfg (.live s) (first ++ [.accept (.post id j.receipt),.reject (.post id j.receipt),
      .reject (.send done)]) (.live t) ∧
    t.goal.status = .complete ∧ t.goal.used = 27 ∧ t.bill.calls = 1 ∧
    ∀ k, Trace cfg (.live s) (first ++ [.crash id j.receipt j.stamp j.base k,.recover,.recover])
      (.stopped j k (settled j k)) := by
  intro j cfg s id t done first
  have send : Step cfg (.live s) (.accept (.send id)) (.live j.source) := .accept rfl
  have refused : Step cfg (.live j.source) (.reject (.send id)) (.live j.source) := .reject rfl
  refine ⟨⟨s,⟨rfl,by simp [Admissible,cfg,j,Recovery.fixture,Session.fixture,Option.mem_def]⟩,rfl⟩,
    cons cfg send (cons cfg refused (cons cfg (.accept rfl)
      (cons cfg (.reject rfl) (cons cfg (.reject rfl) .nil)))),rfl,rfl,rfl,?_⟩
  intro k
  refine cons cfg send (cons cfg refused (cons cfg (.crash rfl rfl) (cons cfg .recover ?_)))
  change Trace cfg (.stopped j k (reopen j (interrupt j k))) [.recover] (.stopped j k (settled j k))
  rw [normalize]
  have again : Step cfg (.stopped j k (settled j k)) .recover
      (.stopped j k (reopen j (settled j k))) := .again
  rw [idempotent] at again
  exact cons cfg again .nil

@[coder_level 1] theorem join {p q r : Phase} {xs ys : List Action} (a : Trace c p xs q) (b : Trace c q ys r) :
    Trace c p (xs ++ ys) r := by
  induction a with
  | nil => exact b
  | cons hit _ ih => exact cons c hit (ih b)

-- The executable validator determines the verdict. Rejected proposals
-- cannot simply disappear, even if the next event has identical payload.
@[coder_level 0] def observation (o : Attempts.Observation State Event) : Action :=
  match o.verdict with
  | .accepted => .accept o.event
  | .rejected => .reject o.event

theorem realize {s} (reach : Reachable (machine c) s) (es : List Event) :
    let t := Attempts.run (Attempts.session c) s es
    Trace c (.live s) (t.log.map observation) (.live t.state) := by
  induction es generalizing s with
  | nil => exact .nil
  | cons e es ih =>
    simp only [Attempts.run,Attempts.checked _ (safe c) reach,
      show (Attempts.session c).eval s e = step c s e from rfl]
    cases h : step c s e with
    | none => exact cons c (.reject h) (ih reach)
    | some t => exact cons c (.accept h) (ih (.next reach h))

-- After any checked live prefix ending with a pending visit, a crash
-- at any modeled cut followed by recovery is safe and does not reenable work.
@[coder_level 4] theorem handoff {s} (start : (machine c).init s) (es : List Event)
    (r : Receipt) (stamp : Nat) (base : Journal.Ledger) (cut : Cut)
    (pending : (Attempts.run (Attempts.session c) s es).state.pending = true) :
    let t := Attempts.run (Attempts.session c) s es
    let j := Job.mk c t.state r stamp base
    let endState := settled j cut
    let crash := Action.crash (fresh c t.state) r stamp base cut
    Trace c (.live s) (t.log.map observation ++ [crash,.recover]) (.stopped j cut endState) ∧
      Durable j endState ∧ Balanced endState.session ∧
      endState.session.bill = Accounting.record t.state.bill r.call ∧
      endState.session.goal.used = t.state.goal.used + r.amount.getD 0 := by
  intro t j endState crash
  have h : Reachable (machine c) s := .start start
  have reach := (Attempts.safety (Attempts.session c) (safe c) h es).reach
  obtain ⟨used,bill,_⟩ := usage_once j cut ((Session.balanced c reach).1 pending)
  have dur := durable j cut reach pending
  have tokens := Recovery.balanced j cut reach pending
  rw [normalize] at used bill dur tokens
  refine ⟨?_,dur,tokens,bill,used⟩
  have tail : Trace c (.live t.state) [crash,.recover] (.stopped j cut endState) := by
    unfold endState
    rw [← normalize]
    exact cons c (.crash pending rfl) (cons c .recover .nil)
  exact join c (realize c h es) tail

end Coder.System.Slice
