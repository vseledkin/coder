import Coder.System.EditorPayment

/-! A returned exchange is distinct from the later charge. A held second
Bash tool in the same reply does not make another wire entry. -/
namespace Coder.System.EditorPayment
open SigilEditor (Trace engine route)
open SigilEditorRenewal EditorConnection

@[coder_level 3] def receive (l : Lease) (mode : SigilHosts.Mode) (s : State)
    (cap : Option Nat) (id : Nat) (a : SigilEditor.Action) (r : Session.Receipt) : Option State := do
  if s.debt.isSome || (broker l s.log).isNone || admission s cap id ≠ .start then none
  else
    let (chat,input) := route (engine mode) (key l) s.log.chat ⟨key l,l.peer,a⟩
    let sent ← input
    let trace := {s.log with chat, wire := s.log.wire ++ [⟨key l,sent,true⟩]}
    return {s with debt := some r, log := trace}

@[coder_level 3] theorem received {l : Lease} {mode : SigilHosts.Mode} {s t : State}
    {cap : Option Nat} {id : Nat} {a : SigilEditor.Action} {r : Session.Receipt}
    (ok : Balanced s) (hit : receive l mode s cap id a r = some t) :
    s.debt = none ∧ (broker l s.log).isSome ∧ admission s cap id = .start ∧
    Balanced t ∧ t.debt = some r ∧ t.booked = s.booked ∧ t.log.usage = s.log.usage ∧
    ∃ input, t.log.wire = s.log.wire ++ [⟨key l,input,true⟩] := by
  obtain ⟨meter,len⟩ := ok
  unfold receive at hit
  split at hit
  · contradiction
  rename_i ready
  simp at ready
  cases e : (route (engine mode) (key l) s.log.chat ⟨key l,l.peer,a⟩).2 with
  | none => simp [e] at hit
  | some input =>
    simp [e] at hit
    subst t
    simp [Balanced,meter,len,ready]
    cases h : broker l s.log <;> simp_all

-- After counter completion the second tool waits, with the same receipt.
@[coder_level 2] def hold (s : State) : Option State := do
  let p ← s.log.chat.pending
  let .count n := p.output | none
  let _ ← s.debt
  let chat := {s.log.chat with
    pending := some ⟨p.input ++ [.call .hold,.output (.count n)],.interrupted⟩
    updates := s.log.chat.updates ++ [.finish p.output,.start]}
  return {s with log := {s.log with chat}}

@[coder_level 3] theorem same_answer {s t : State} (ok : Balanced s) (hit : hold s = some t) :
    Balanced t ∧ t.log.wire = s.log.wire ∧ t.log.usage = s.log.usage ∧ t.booked = s.booked ∧
    t.debt = s.debt ∧ t.debt.isSome ∧ t.log.chat.pending.isSome := by
  cases a : s.log.chat.pending with
  | none => simp [hold,a] at hit
  | some p =>
    cases c : p.output <;> cases b : s.debt <;> simp [hold,a,b,c] at hit
    subst t
    exact ⟨⟨ok.1,by simpa [b] using ok.2⟩,rfl,rfl,rfl,rfl,rfl,rfl⟩

@[coder_level 3] def interrupt (l : Lease) (s : State) :=
  settle {s with log := tick l s.log .cancel}

@[coder_level 3] theorem interrupted {l : Lease} {s : State} {p : SigilEditor.Pending}
    {r : Session.Receipt} (ok : Balanced s) (live : bound l s.log false)
    (running : s.log.chat.pending = some p) (paid : s.debt = some r) :
    let t := interrupt l s
    Balanced t ∧ t.debt = none ∧ t.booked = s.booked ++ [r] ∧
    t.log.usage = Accounting.record s.log.usage r.call ∧ t.log.wire = s.log.wire ∧
    broker l t.log = none ∧ dropped l t.log ∧ interrupt l t = t := by
  obtain ⟨drop,out,_,_,_,_,wire,bill,_,again⟩ := cancel l s.log p 0 live running
  let u : State := {s with log := tick l s.log .cancel}
  have bal : Balanced u := by simp [Balanced,u,bill,wire,ok.1,ok.2]
  obtain ⟨valid,free,_,calls,same,_⟩ := payment bal
  refine ⟨valid,free,?_,?_,same.trans wire,?_,?_,?_⟩
  · simp [interrupt,u] at calls ⊢; rw [calls,paid]; rfl
  · simp [interrupt,settle,paid,bill]
  · simp only [interrupt,settle,paid]; exact out
  · simp only [interrupt,settle,paid]; exact drop
  · have idle := ((drop_iff ..).mp drop).2.2.1
    have owner := ((drop_iff ..).mp drop).2.2.2
    obtain ⟨n,own⟩ := owner
    simp [interrupt,settle,paid]
    generalize tick l s.log .cancel = v at idle own ⊢
    simp [tick,SigilEditor.step,route,own,SigilEditor.act,idle]

-- Model the saved items separately from live updates. The held slot has
-- no result yet; the disk's provisional placeholder is not an output here.
@[coder_level 3] theorem batch_order {l : Lease} {s t : State} {input : SigilEditor.History}
    {n : Nat} {r : Session.Receipt} (ok : Balanced s)
    (first : s.log.chat.pending = some ⟨input ++ [.call .counter],.count n⟩)
    (hit : hold s = some t) (live : bound l t.log false) (paid : s.debt = some r) :
    hold t = none ∧ (interrupt l t).log.chat.saved = input ++
      [.call .counter,.call .hold,.output (.count n),.output .interrupted,.interrupted] ∧
    (interrupt l t).booked = s.booked ++ [r] ∧ (interrupt l t).log.wire = s.log.wire := by
  have ready : t.log.chat.pending = some
      ⟨input ++ [.call .counter,.call .hold,.output (.count n)],.interrupted⟩ := by
    simp [hold,first,paid] at hit
    subst t
    simp
  obtain ⟨bal,wire,_,book,debt,_⟩ := same_answer ok hit
  have out := debt.trans paid
  obtain ⟨_,_,added,_,same,_⟩ := interrupted bal live ready out
  have saved := (cancel l t.log _ 0 live ready).2.2.2.1
  exact ⟨by simp [hold,ready],by simp [interrupt,settle,out,saved],by rw [added,book],same.trans wire⟩

@[coder_level 2] def ordinal (s : State) := (s.log.chat.live.map (·.calls)).getD 0

@[coder_level 2] def socket (l : Lease) (s : State) := (broker l s.log).isSome

@[coder_level 2] def probe (l : Lease) (s : State) : Nat × State :=
  if socket l s then
    let calls := ordinal s + 1
    let chat := {s.log.chat with live := s.log.chat.live.map fun c => {c with calls}}
    (calls,{s with log := {s.log with chat}})
  else (0,s)

@[coder_level 3] theorem probe_frame (l : Lease) (s : State) :
    (probe l s).2.log.wire = s.log.wire ∧ (probe l s).2.log.usage = s.log.usage ∧
    (probe l s).2.booked = s.booked ∧ (probe l s).2.debt = s.debt ∧
    (probe l s).2.log.chat.saved = s.log.chat.saved ∧
    rotations (probe l s).2.log = rotations s.log ∧ socket l (probe l s).2 = socket l s := by
  cases h : s.log.chat.live with
  | none => simp [socket,broker,bound,rotations,probe,h]
  | some c =>
    unfold probe
    split <;> simp [rotations,h,socket,broker,bound]

end Coder.System.EditorPayment
