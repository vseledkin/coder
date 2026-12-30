import Coder.System.Selective

/-! Field frames for the single-owner selective profile. Read sets include
pre-state checks; copying an untouched field is not a computational read.
The complete action, including its candidate binding, and fixed c,u are inputs. -/
namespace Coder.System.Footprint
open Session Recovery Selective
open Reservation (Phase)

@[coder_level 0] inductive Field where
  | config | mode | slot | image | origin
  | goal | tickets | bill | pending | view | queued | cancelled | estimated
  | billing | transcript | saved | diskPending | repairs
  deriving DecidableEq

@[coder_level 0] inductive Mode | live | held | down | stopped deriving DecidableEq

@[coder_level 0] def mode : Phase → Mode
  | .live _ => .live
  | .held .. => .held
  | .down .. => .down
  | .stopped .. => .stopped

@[coder_level 0] def state : Phase → State
  | .live s | .held s .. => s
  | .down _ _ d _ | .stopped _ _ d _ => d.session

@[coder_level 0] def disk : Phase → Option Disk
  | .down _ _ d _ | .stopped _ _ d _ => some d
  | _ => none

@[coder_level 0] def origin : Phase → Option (Job × Cut)
  | .down j k .. | .stopped j k .. => some (j,k)
  | _ => none

@[coder_level 0] def image : Phase → Option Image.Pending
  | .live _ => none
  | .held _ _ p | .down _ _ _ p | .stopped _ _ _ p => some p

@[coder_level 0] def config (c : Config) (p : Phase) := ((origin p).map (·.1.config)).getD c

/-- Session fields always project the current session, not the archived source. -/
@[coder_level 1] def Same (c : Config) (p q : Phase) : Field → Prop
  | .config => config c q = config c p
  | .mode => mode q = mode p
  | .slot => (Reservation.view q).2 = (Reservation.view p).2
  | .image => image q = image p
  | .origin => origin q = origin p
  | .goal => (state q).goal = (state p).goal
  | .tickets => (state q).tickets = (state p).tickets
  | .bill => (state q).bill = (state p).bill
  | .pending => (state q).pending = (state p).pending
  | .view => (state q).view = (state p).view
  | .queued => (state q).queued = (state p).queued
  | .cancelled => (state q).cancelled = (state p).cancelled
  | .estimated => (state q).estimated = (state p).estimated
  | .billing => (disk q).map Disk.billing = (disk p).map Disk.billing
  | .transcript => (disk q).map Disk.transcript = (disk p).map Disk.transcript
  | .saved => (disk q).map Disk.saved = (disk p).map Disk.saved
  | .diskPending => (disk q).map Disk.pending = (disk p).map Disk.pending
  | .repairs => (disk q).map Disk.repairs = (disk p).map Disk.repairs

@[coder_level 0] def sessionFields : List Field :=
  [.goal,.tickets,.bill,.pending,.view,.queued,.cancelled,.estimated]

@[coder_level 0] def debit : List Field := [.goal,.bill,.pending,.view,.estimated]

/-- `u.base` is an arbitrary function of the entire State, even on denial.
Recovery includes proof-only origin for Slice authorization, not for load. -/
@[coder_level 2] def reads (a : Action) : List Field := .mode :: match a with
  | .accept (.send _) | .reject (.send _) =>
    [.config,.goal,.tickets,.bill,.pending,.view,.queued,.cancelled]
  | .accept (.post ..) | .reject (.post ..) => [.config,.bill,.pending,.tickets]
  | .accept .enqueue | .accept .cancel | .reject .enqueue | .reject .cancel | .denyDirect .. => []
  | .direct .. => [.config,.tickets,.pending,.goal,.bill,.estimated]
  | .reserve .. | .denyReserve .. => .config :: sessionFields
  | .settle _ => [.config,.slot,.tickets,.pending,.goal,.bill,.estimated]
  | .mismatch _ => [.slot]
  | .crash .. => [.config,.slot,.image] ++ sessionFields
  | .recover => [.config,.origin,.image,.billing,.transcript,.saved,.diskPending,.repairs] ++ debit

@[coder_level 2] def writes : Action → List Field
  | .accept (.send _) => [.tickets,.pending,.view,.goal]
  | .accept .enqueue => [.queued]
  | .accept .cancel => [.cancelled]
  | .accept (.post ..) | .reject _ | .denyDirect .. | .denyReserve .. | .mismatch _ => []
  | .direct .. => debit
  | .reserve .. => [.mode,.slot,.image]
  | .settle _ => [.mode,.slot,.image] ++ debit
  | .crash _ k => [.mode,.slot,.origin,.billing,.transcript,.saved,.diskPending,.repairs] ++
      (if committed k then debit else [])
  | .recover => [.mode,.billing,.transcript,.diskPending,.repairs] ++ debit

variable (c : Config) (u : Supply)

@[coder_level 2] def Frame (p : Phase) (a : Action) (q : Phase) : Prop :=
  ∀ f, f ∉ writes a → Same c p q f

@[coder_level 2] theorem load_keeps (d : Disk) (i : Image.Pending) :
    let t := Image.load c d i
    t.session.tickets = d.session.tickets ∧ t.session.queued = d.session.queued ∧
      t.session.cancelled = d.session.cancelled ∧ t.saved = d.saved := by
  simp only [Image.load,reopen,repair,merge,commit,park]
  by_cases gen : (d.pending && d.transcript.generation == i.generation) = true <;>
    by_cases paid : (Billing.clear d.billing).last = some i.stamp <;> simp [gen, paid, posted]

@[coder_level 2] theorem load_frame (j : Job) (k : Cut) (d : Disk) (i : Image.Pending) :
    let t := Phase.stopped j k (Image.load c d i) i
    Frame c (.down j k d i) .recover t ∧ Frame c (.stopped j k d i) .recover t := by
  obtain ⟨tickets,queued,cancelled,saved⟩ := load_keeps c d i
  constructor <;> intro f h <;> cases f <;>
    first | rfl | exact tickets | exact queued | exact cancelled | exact congrArg some saved
          | exact False.elim (h (by simp only [writes]; decide))

/-- No validity hypothesis, including for noncanonical disks. -/
@[coder_level 3] theorem frame {p a q} (hit : Step c u p a q) : Frame c p a q := by
  cases hit with
  | accept direct ok =>
    rename_i s t e
    cases e with
    | post => exact False.elim direct
    | send =>
      obtain ⟨_,_,_,rfl⟩ := sent c ok
      intro f h; cases f <;> first | rfl | exact False.elim (h (by simp only [writes]; decide))
    | enqueue | cancel =>
      simp [step] at ok; subst t
      intro f h; cases f <;> first | rfl | exact False.elim (h (by simp only [writes]; decide))
  | direct _ ok =>
    simp [step] at ok; rw [← ok.2]
    intro f h; cases f <;> first | rfl | exact False.elim (h (by simp only [writes]; decide))
  | recover => exact (load_frame c _ _ _ _).1
  | again => exact (load_frame c _ _ _ _).2
  | @crash s b k i =>
    intro f h; cases k <;> cases f <;> first | rfl | exact False.elim (h (by simp only [writes]; decide))
  | _ => intro f h; cases f <;> first | rfl | exact False.elim (h (by simp only [writes]; decide))

/-- Independent participant equations; skipped fields are subject to `Frame`.
In particular a session rejection and a policy refusal have no local writes. -/
@[coder_level 3] def Effect (p : Phase) (a : Action) (q : Phase) : Prop :=
  let s := state p
  match a with
  | .accept (.send id) => id = fresh c s ∧ ∃ l, ticket c s = some l ∧
      q = .live {s with
        tickets := l, pending := true, view := none, goal := {s.goal with turn := s.goal.turn + 1}}
  | .accept .enqueue => q = .live {s with queued := true}
  | .accept .cancel => q = .live {s with cancelled := true}
  | .accept (.post ..) => False
  | .reject _ | .denyDirect .. | .denyReserve .. | .mismatch _ => q = p
  | .reserve _ b => q = .held s b (Image.capture (b.job c s))
  | .direct _ _ r => q = .live (posted c s r)
  | .settle b => q = .live (posted c s b.receipt)
  | .crash b k =>
    let j := b.job c s
    origin q = some (j,k) ∧ disk q = some (interrupt j k) ∧ mode q = .down
  | .recover => ∃ d i, disk p = some d ∧ image p = some i ∧
      disk q = some (Image.load c d i) ∧ mode q = .stopped

@[coder_level 3] theorem local_step {p a q} (hit : Step c u p a q) :
    Effect c p a q ∧ Frame c p a q := by
  refine ⟨?_, frame c u hit⟩
  cases hit with
  | @accept s t e direct ok =>
    cases e with
    | post => exact False.elim direct
    | send =>
      obtain ⟨key,l,tk,rfl⟩ := sent c ok
      exact ⟨key,l,tk,rfl⟩
    | enqueue | cancel => simp [step] at ok; subst t; rfl
  | direct _ ok => simp [step] at ok; rw [← ok.2]; rfl
  | crash => exact ⟨rfl,rfl,rfl⟩
  | recover | again => exact ⟨_,_,rfl,rfl,rfl,rfl⟩
  | _ => rfl

@[coder_level 2] theorem posting (s : State) (r : Receipt) :
    posted c s r = {s with
      bill := Accounting.record s.bill r.call, pending := false,
      goal := Goal.settle s.goal r.amount r.update, view := some c.owner,
      estimated := s.estimated || (s.goal.status == .active && (!r.cacheMeasured || r.amount.isNone))} := by
  rfl

/-- Project the cut into current Session fields. In particular the first
 two cuts have not performed a debit, despite the saved result at recorded. -/
@[coder_level 2] theorem at_cut (j : Job) (k : Cut) :
    (interrupt j k).session = (if committed k then posted j.config j.source (reply j true)
      else j.source) ∧ (interrupt j k).saved = (k != .reserved) ∧
    (interrupt j k).pending = true := by
  cases k <;> exact ⟨rfl,rfl,rfl⟩

@[coder_level 3] theorem repaired {j k d i q}
    (ok : Valid c u (.down j k d i)) (hit : Step c u (.down j k d i) .recover q) :
    q = .stopped j k (settled j k) i ∧ Durable j (settled j k) ∧
    (state q).tickets = d.session.tickets ∧ ticket c (state q) = none ∧
    nativeTicket c (state q) = none ∧ (settled j k).repairs = (k != .merged).toNat ∧
    ∀ a t, Step c u q a t → a = .recover ∧ t = q := by
  have valid : Slice.Valid c (.down j k d) := ok.1.1.1
  have cap : i = Image.capture j := ok.1.2
  obtain ⟨⟨rfl,active,owed⟩,rfl⟩ := valid
  have dur := durable j k active.1 owed
  rw [normalize] at dur
  cases hit
  subst i
  have keep := (load_keeps j.config (interrupt j k) (Image.capture j)).1
  rw [Image.sufficient] at keep ⊢
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,off,off'⟩ := (show Durable j (settled j k) from dur)
  refine ⟨rfl,dur,keep,off,off',rfl,?_⟩
  intro a t again
  cases again
  rw [Image.closed]; exact ⟨rfl,rfl⟩

@[coder_level 3] theorem untouched {p q xs} (run : Trace c u p xs q) (f : Field)
    (outside : ∀ a ∈ xs, f ∉ writes a) : Same c p q f := by
  induction run with
  | nil => cases f <;> rfl
  | @cons s a t xs v hit _ ih =>
    have next := ih (fun e h => outside e (List.mem_cons_of_mem a h))
    have now := frame c u hit f (outside a (by simp))
    cases f <;> exact Eq.trans next now

@[coder_invariant, coder_level 2] def Bound (p : Phase) :=
  config c p = c ∧ (config c p).owner = c.owner

@[coder_level 3] theorem owner {p} (reach : Reachable (system c u) p) : Bound c p := by
  induction reach with
  | start h => obtain ⟨s,_,rfl⟩ := h; exact ⟨rfl,rfl⟩
  | @next s a t _ hit ih =>
    have keep : config c t = config c s := frame c u hit .config (by
      cases a <;> simp [writes,debit] <;> split <;> simp)
    unfold Bound; rw [keep,ih.1]; exact ⟨rfl,rfl⟩

@[coder_level 1] def Agree (p q : Phase) : List Field → Prop
  | [] => True
  | f :: fs => Same c p q f ∧ Agree p q fs

@[coder_level 1] theorem agree_iff (p q : Phase) (fs : List Field) :
    Agree c p q fs ↔ ∀ f ∈ fs, Same c p q f := by
  induction fs with
  | nil => simp [Agree]
  | cons _ _ ih => simp [Agree,ih]

@[coder_level 1] theorem same_state {p q} (h : Agree c p q sessionFields) : state q = state p := by
  simp only [Agree,sessionFields,Same] at h
  generalize state p = s at *; generalize state q = t at *
  cases s; cases t; simp_all

/-- The field inventory separates phases: there is no unobserved residue. -/
@[coder_level 2] theorem separates {p q} (eq : ∀ f, Same c p q f) : q = p := by
  have st := same_state c ((agree_iff c p q _).2 (fun f _ => eq f))
  have md := eq .mode
  have sl := eq .slot
  have im := eq .image
  have job := eq .origin
  have bill := eq .billing
  have tr := eq .transcript
  have sv := eq .saved
  have dp := eq .diskPending
  have rp := eq .repairs
  clear eq
  cases p <;> cases q <;> simp [Same,mode] at md
  case' down.down _ _ d _ _ _ e _ => cases d; cases e
  case' stopped.stopped _ _ d _ _ _ e _ => cases d; cases e
  all_goals simp [Same,Reservation.view,image,origin,disk,state] at *
  all_goals simp_all

/-- Same ticket decision even if the estimate flag differs. -/
@[coder_level 1] theorem ticket_read {s t : State}
    (h : Agree c (.live s) (.live t) (reads (.accept (.send (fresh c s))))) :
    ticket c t = ticket c s ∧ fresh c t = fresh c s ∧ t.goal = s.goal := by
  simp only [reads,Agree,Same,state] at h
  obtain ⟨_,_,g,tks,b,p,v,q,x,_⟩ := h
  simp [ticket,gate,spent,fresh,g,tks,b,p,v,q,x]
  rfl

@[coder_level 2] theorem post_read {s t : State} (r : Receipt)
    (hg : t.goal = s.goal) (hb : t.bill = s.bill) (he : t.estimated = s.estimated) :
    Agree c (.live (posted c s r)) (.live (posted c t r)) debit := by
  simp [Agree,Same,state,debit,posted,SigilQueue.delivery,hg,hb,he]

/-- Recovery may compute from the persisted fields, not from the current
queue, cancellation latch or ticket history. -/
@[coder_level 2] theorem load_read {d e : Disk} {i i' : Image.Pending} {j j' : Job} {k k' : Cut}
    (h : Agree c (.down j k d i) (.down j' k' e i') (reads .recover)) :
    Agree c (.stopped j k (Image.load c d i) i) (.stopped j' k' (Image.load c e i') i')
      (writes .recover) := by
  cases d; cases e
  rename_i s b tr sv pend n t b' tr' sv' pend' n'
  simp [reads,Agree,Same,mode,origin,image,disk,state,debit] at h
  obtain ⟨_,_,ei,eb,et,es,ep,en,hg,hb,hp,hv,he⟩ := h
  subst i' b' tr' sv' pend' n'
  simp only [writes,Agree,Same,mode,disk,state,debit,Image.load,reopen,repair,merge,commit,
    List.cons_append,List.nil_append,Option.map_some]
  by_cases gen : (pend && tr.generation == i.generation) = true <;>
    by_cases paid : (Billing.clear b).last = some i.stamp <;>
    simp [gen,paid,park,posted,reply,tail,hg,hb,hp,hv,he]

/-- Equal reads suffice to replay the same action with identical written
values. No reachability assumption on either input. -/
@[coder_level 3] theorem replay {p a q z} (hit : Step c u p a q) (h : Agree c p z (reads a)) :
    ∃ w, Step c u z a w ∧ Agree c q w (writes a) := by
  have hm : mode z = mode p := h.1
  cases hit <;> cases z <;> simp only [mode,reduceCtorEq] at hm
  case accept.live s t e direct ok v =>
    cases e with
    | post => exact False.elim direct
    | enqueue => simp [step] at ok; subst t; exact ⟨_,.accept direct rfl,rfl,trivial⟩
    | cancel => simp [step] at ok; subst t; exact ⟨_,.accept direct rfl,rfl,trivial⟩
    | send id =>
      obtain ⟨tk,key,g⟩ := ticket_read c (s := s) (t := v) h
      obtain ⟨rfl,l,grant,rfl⟩ := sent c ok
      refine ⟨.live (dispatched v l), .accept direct (by simp [step,key,tk,grant]), ?_⟩
      simp [writes,Agree,Same,state,dispatched,g,SigilQueue.delivery]
  case reject.live s e bad v =>
    refine ⟨_,.reject ?_,trivial⟩
    cases e with
    | enqueue | cancel => contradiction
    | send =>
      obtain ⟨tk,key,_⟩ := ticket_read c (s := s) (t := v) h
      simpa [step,key,tk] using bad
    | post =>
      have bill : v.bill = s.bill := h.2.2.1
      have pending : v.pending = s.pending := h.2.2.2.1
      simpa [step,fresh,bill,pending] using bad
  case direct.live s t shape id r text ok v =>
    simp [step] at ok
    obtain ⟨⟨owed,key⟩,rfl⟩ := ok
    have bill : v.bill = s.bill := h.2.2.2.2.2.1
    have pending : v.pending = s.pending := h.2.2.2.1
    refine ⟨.live (posted c v r),.direct text ?_,post_read c r h.2.2.2.2.1 bill h.2.2.2.2.2.2.1⟩
    simp [step,pending,owed,key,fresh,bill]
  case denyDirect.live bad _ => exact ⟨_,.denyDirect bad,trivial⟩
  case reserve.live s shape b ok v =>
    have eq : v = s := same_state c (p := .live s) (q := .live v) h.2.2
    subst v; exact ⟨_,.reserve ok,rfl,rfl,rfl,trivial⟩
  case denyReserve.live s shape b bad v =>
    have eq : v = s := same_state c (p := .live s) (q := .live v) h.2.2
    subst v; exact ⟨_,.denyReserve bad,trivial⟩
  case mismatch.held s b x i diff t y o =>
    have eq : y = b := Option.some.inj h.2.1
    subst y; exact ⟨_,.mismatch diff,trivial⟩
  case settle.held s b i t y o =>
    have eq : y = b := Option.some.inj h.2.2.1
    subst y
    obtain ⟨_,_,_,_,_,goal,bill,estimate,_⟩ := h
    exact ⟨_,.settle,rfl,rfl,rfl,post_read c b.receipt goal bill estimate⟩
  case crash.held s b k i t y o =>
    have eq : y = b := Option.some.inj h.2.2.1
    have cap : o = i := Option.some.inj h.2.2.2.1
    have src : t = s := same_state c (p := .held s b i) (q := .held t y o) h.2.2.2.2
    subst_vars; refine ⟨_,.crash,?_⟩
    rw [agree_iff]; intro f _; cases f <;> rfl
  case recover.down => exact ⟨_,.recover,load_read c h⟩
  case again.stopped j k d i j' k' e i' =>
    have down : Agree c (.down j k d i) (.down j' k' e i') (reads .recover) := ⟨rfl,h.2⟩
    exact ⟨_,.again,load_read c down⟩

/-- The two latches are independent even on repeated arrivals. -/
@[coder_level 3] theorem latch {p q a} (hit : Step c u p a q) :
    ((state q).queued = true ↔ (state p).queued = true ∨ a = .accept .enqueue) ∧
    ((state q).cancelled = true ↔ (state p).cancelled = true ∨ a = .accept .cancel) := by
  have ef := (local_step c u hit).1
  have fr := frame c u hit
  have only : (Field.queued ∈ writes a ↔ a = .accept .enqueue) ∧
      (Field.cancelled ∈ writes a ↔ a = .accept .cancel) := by
    cases a <;> simp [writes,debit] <;> split <;> simp <;> grind
  constructor
  · by_cases h : a = .accept .enqueue
    · subst a; change q = .live _ at ef; rw [ef]; simp [state]
    · have same : (state q).queued = (state p).queued := fr _ (mt only.1.mp h)
      simp [same,h]
  · by_cases h : a = .accept .cancel
    · subst a; change q = .live _ at ef; rw [ef]; simp [state]
    · have same : (state q).cancelled = (state p).cancelled := fr _ (mt only.2.mp h)
      simp [same,h]

@[coder_level 3] theorem latches {p q xs} (run : Trace c u p xs q) :
    ((state q).queued = true ↔ (state p).queued = true ∨ .accept .enqueue ∈ xs) ∧
    ((state q).cancelled = true ↔ (state p).cancelled = true ∨ .accept .cancel ∈ xs) := by
  induction run with
  | nil => simp
  | cons hit _ ih =>
    obtain ⟨q,cx⟩ := latch c u hit
    simp only [List.singleton_append,List.mem_cons,ih.1,ih.2,q,cx]
    grind

@[coder_level 3] theorem inhibited {p q xs} (run : Trace c u p xs q)
    (stop : (state p).queued = true ∨ (state p).cancelled = true) :
    ∀ id, Action.accept (.send id) ∉ xs := by
  induction run with
  | nil => simp
  | @cons s a t rest v hit _ ih =>
    obtain ⟨q,cx⟩ := latch c u hit
    have still : (state t).queued = true ∨ (state t).cancelled = true := by
      rw [q,cx]; exact stop.imp Or.inl Or.inl
    intro id h
    rcases List.mem_cons.mp h with rfl | mem
    · have off := blocked c (state s) (stop.elim (fun x => .inr (.inl x))
        (fun x => .inr (.inr (.inl x))))
      obtain ⟨_,_,ticketed,_⟩ := (local_step c u hit).1
      rw [off] at ticketed; contradiction
    · exact ih still id mem

open Selective.Demo in
/-- A real pending tool with both input latches set. A mutant can balance
both calls while corrupting one of these nonparticipant fields. -/
@[coder_level 3] theorem simultaneous :
    let s := {source with queued := true, cancelled := true}
    let t := posted cfg s tool.receipt
    Reachable (system cfg supply) (.live t) ∧ t.queued = true ∧ t.cancelled = true ∧
      t.bill.calls = 2 ∧ t.goal.used = 54 ∧ ticket cfg t = none := by
  intro s t
  have start : Reachable (system cfg supply) (.live seed) := .start path.1
  have firstSend : Reachable (system cfg supply) (.live waiting) :=
    .next start (Step.accept (e := .send first) trivial rfl)
  have paid : Reachable (system cfg supply) (.live progress) :=
    .next firstSend (Step.direct (shape := .text) (id := first) (r := text) ⟨rfl,rfl⟩ rfl)
  have next : Reachable (system cfg supply) (.live source) :=
    .next paid (Step.accept (e := .send second) trivial rfl)
  have both : Reachable (system cfg supply) (.live s) :=
    .next (.next next (Step.accept (e := .enqueue) trivial rfl)) (Step.accept (e := .cancel) trivial rfl)
  have can : Offer cfg supply s singleton tool := ⟨⟨rfl,rfl⟩,⟨rfl,rfl⟩,rfl,rfl⟩
  exact ⟨.next (.next both (Step.reserve can)) Step.settle,rfl,rfl,rfl,rfl,rfl⟩

end Coder.System.Footprint
