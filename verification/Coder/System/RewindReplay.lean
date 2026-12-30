import Coder.System.RewindLedger
import Coder.System.Basis

/-! Four isolated native histories. A content ID denotes both affected paths;
the unrelated file is outside that projection. Commit tokens are not user
indices or charge identities. Only the local raw journal survives rewind
unchanged; the next wire request is built from the *current* transcript. -/
namespace Coder.System.RewindReplay
open RewindLedger

@[coder_level 0] def tariff : Basis.Tariff := ⟨"local","openai-responses",[10,2,12,24,30],false,none,none,none⟩
@[coder_level 0] def usage (i : Nat) : Basis.Usage := ⟨1000*i,some (100*i),10*i,0,11*i,none⟩
@[coder_level 1] def charge (i : Nat) := (Basis.receipt tariff (usage i)).call

@[coder_level 1] def first : Request := ⟨none,1,2,charge 1⟩
@[coder_level 1] def audit : Request := ⟨none,3,8,charge 4⟩
@[coder_level 1] def base := initial ⟨1,1,0,0⟩ 0 1 {} []
@[coder_level 2] def anchor := send base first
@[coder_level 1] def edit : Turn := ⟨2,6,2,some 41,charge 2,charge 3⟩
@[coder_level 2] def edited := bracket anchor edit

-- The tool debit and transcript merge precede request three. No message
-- has the before-commit yet: publication waits for the final answer.
@[coder_level 2] def held : State :=
  {anchor with items := anchor.items ++ [.user edit.prompt,.tools],
               records := ⟨edit.prompt,anchor.items.length,none⟩ :: anchor.records,
               generation := anchor.generation + 2,file := edit.changed,
               raw := anchor.raw ++ [edit.tool],bill := Accounting.record anchor.bill edit.tool}

@[coder_level 2] def prepare (i : Nat) : State :=
  {edited with file := if i == 2 then 3 else edited.file,
               fixed := {edited.fixed with unrelated := 1}}

@[coder_level 1] def guardFor (i : Nat) (s : State) : Checks :=
  {number := if i == 3 then 9 else 2, inverse := 73,disk := s.items,observed := s.file}

-- The explicit chat-only branch does not require a file plan. This
-- projection accepts only an aligned final record at its exact position.
@[coder_level 2] def chatOnly (s : State) (g : Checks) : Verdict × State :=
  match s.records.head? with
  | none => (.invalid,s)
  | some r =>
    if !s.halted && g.lease && g.number == s.records.length && r.text != 0 &&
       s.items[r.position]? == some (.user r.text) && g.disk == s.items then
      (.restored,{s with items := s.items.take r.position,records := s.records.tail,
                         generation := s.generation + 1,context := {}})
    else (.unavailable,s)

@[coder_level 2] def control (i : Nat) (s : State) :=
  if i == 0 then chatOnly s (guardFor i s) else rewind s (guardFor i s)

@[coder_level 3] theorem survive {s : State} {b : Accounting.Ledger} (h : Valid b s) (i : Nat) :
    let t := (control i s).2
    Valid b t ∧ t.raw = s.raw ∧ t.bill = s.bill ∧ t.fixed = s.fixed ∧ t.items <+: s.items := by
  unfold control
  split
  · unfold chatOnly
    split
    · exact ⟨h,rfl,rfl,rfl,⟨[],List.append_nil _⟩⟩
    rename_i r found
    split
    · have cut := trim h.1 found
      exact ⟨⟨cut.1,h.2⟩,rfl,rfl,rfl,cut.2.2⟩
    · exact ⟨h,rfl,rfl,rfl,⟨[],List.append_nil _⟩⟩
  · obtain ⟨f,c,r,p,_⟩ := retained s (guardFor i s) .success
    exact ⟨rewind_valid h _ _,r,c,f,p⟩

@[coder_level 2] theorem prepared (i : Nat) : Valid {} (prepare i) := by
  exact bracket_valid (s := anchor) (a := edit) (send_valid (start _ _ _ _ _) _) (by decide)

-- A rewind can change future provider input without changing the
-- protected amount, including when the price has never been known.
@[coder_level 3] theorem same_gate {s : State} {b : Accounting.Ledger} (h : Valid b s)
    (i : Nat) (cap : Option Nat) :
    gate (control i s).2 cap = gate s cap := by
  unfold gate spent; rw [(survive h i).2.2.1]

@[coder_level 3] theorem denied {s : State} {b : Accounting.Ledger} (h : Valid b s) (i : Nat)
    (q : Request) (stop : gate s q.cap ≠ .allow) :
    let t := (control i s).2
    payload t q = none ∧ send t q = t := by
  simp [payload,send,allowed,same_gate h,stop]

@[coder_level 3] theorem follow {s : State} {b : Accounting.Ledger} (h : Valid b s) (i : Nat)
    (q : Request) (go : allowed (control i s).2 q = true) :
    let t := (control i s).2
    let next := send t q
    Valid b next ∧ next.raw = s.raw ++ [q.call] ∧ next.bill = Accounting.record s.bill q.call ∧
    next.bill.calls = s.bill.calls + 1 ∧ payload t q = some (t.items ++ [.user q.prompt]) ∧
    next.file = t.file ∧ next.fixed = s.fixed := by
  obtain ⟨ok,r,cost,f,_⟩ := survive h i
  refine ⟨send_valid ok _,?_⟩
  simp [send,payload,go,r,cost,f,Accounting.record]

@[coder_level 2] theorem held_prefix :
    Valid {} held ∧ held.items <+: edited.items ∧ held.raw <+: edited.raw ∧
    held.changes = [] ∧ held.bill.calls = 2 ∧ edited.bill.calls = 3 := by
  have anchorOk : Valid {} anchor := send_valid (start _ _ _ _ _) _
  exact ⟨⟨.add anchorOk.1 (by decide) _,rfl⟩,⟨[.answer 6],rfl⟩,⟨[charge 3],rfl⟩,rfl,rfl,rfl⟩

@[coder_level 3] theorem branches :
    let keep := control 0 (prepare 0)
    let both := control 1 (prepare 1)
    let conflict := control 2 (prepare 2)
    let invalid := control 3 (prepare 3)
    keep.1 = .restored ∧ both.1 = .restored ∧ keep.2.file = 2 ∧ both.2.file = 1 ∧
    keep.2.items = anchor.items ∧ both.2.items = anchor.items ∧
    payload both.2 audit = some (anchor.items ++ [.user 3]) ∧
    conflict = (.unavailable,prepare 2) ∧ invalid = (.invalid,prepare 3) ∧
    payload conflict.2 audit = some (edited.items ++ [.user 3]) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

@[coder_level 0] def digits (xs : List Nat) := xs.foldl (fun n x => 10*n+x) 0
@[coder_level 0] def encode (xs : List Item) := xs.flatMap fun x => match x with
  | .user n => [if n == 1 then 1 else if n == 2 then 3 else 7]
  | .tools => [4,5]
  | .answer n => [n]
@[coder_level 0] def common : List Nat → List Nat → Nat
  | a :: xs, b :: ys => if a == b then common xs ys + 1 else 0
  | _,_ => 0

@[coder_level 3] def row (i stage : Nat) : List Nat :=
  let pre := prepare i
  let (verdict,after) := control i pre
  let posted := stage >= 6
  let ready := stage >= 2
  let rewound := decide (stage >= 4) && verdict == .restored
  let live := if stage == 0 then anchor else if stage == 1 then held else
    if stage == 2 then edited else if stage == 3 then pre else
    if posted then send after audit else after
  let wire := if stage == 0 then (payload base first).getD [] else
    if posted then (payload after audit).getD [] else held.items
  let prompts := digits (live.records.reverse.map Message.text)
  let listing := stage == 5 || stage == 7
  let outcome := if listing then 4 else if stage != 4 then 0 else
    match verdict with | .restored => 1 | .invalid => 3 | _ => 2
  let items := encode live.items
  let linked := live.records.filter fun r => live.changes.any fun c => r.commit == some c.token
  let shape := match live.changes.head? with | none => 0 | some c => if c.token == 41 then 1 else 2
  let starts := if stage == 0 then 1 else if posted then 4 else 3
  let sessions := if stage == 0 then 1 else 2 + (stage - 3)
  let tools := (stage != 0).toNat
  let logSize := live.raw.length
  let bill := live.bill
  let writes := ((List.range' 1 logSize).map fun j => (usage j).written).sum
  [i,stage,starts,digits (encode wire),outcome,if listing then prompts else 0,
    live.file,(live.file != 1).toNat,live.fixed.unrelated,items.length,digits items,
    if ready then common items (encode edited.items) else 0,live.records.length,prompts,linked.length,
    live.changes.length,shape,(decide ready && live.items == edited.items).toNat,
    (decide ready && live.records == edited.records).toNat,
    (decide ready && live.changes == edited.changes).toNat,
    rewound.toNat,rewound.toNat,rewound.toNat,if rewound then after.records.length else 0,
    sessions,starts,tools,tools,logSize,logSize,logSize,bill.calls,bill.calls,tools,tools,
    bill.input,bill.cached,writes,bill.output,bill.cost / 1000]

@[coder_level 3] def observations := (List.range 4).flatMap fun i => (List.range 8).map (row i)
end Coder.System.RewindReplay
@[coder_level 3] def Coder.snapshotRewindJoint := Coder.System.RewindReplay.observations
