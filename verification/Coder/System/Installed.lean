import Coder.Invocation

/-! One native Cargo path install, one well-formed manifest entry. The
launcher checks identity and bytes in the harness, not in the update command.
The update child refuses without modifying the prefix. No successful update,
concurrent filesystem changes, malformed records or package-manager claims. -/
namespace Coder.System.Installed

@[coder_level 1] structure Record where
  -- A parsed local coder path, optional bins field and checkout availability.
  localPath : Bool := true
  bins : Option (List String) := some ["coder"]
  source : Bool := true

@[coder_level 1] def eligible (r : Record) : Bool :=
  r.localPath && (r.bins.map fun bs => bs.contains "coder").getD true

@[coder_level 0] inductive Action | advise | missing | spawn | conflict
  deriving DecidableEq

@[coder_level 1] def choose (bin : Bool) (r : Record) : Action :=
  if bin && eligible r then if r.source then .spawn else .missing else .advise

-- Home and rebuild attempt count are distinct effects of dispatch.
@[coder_level 2] structure State where
  home : Bool := false
  attempts : Nat := 0
  last : Action := .advise
  deriving DecidableEq

@[coder_level 1] structure Request where
  print : Bool := false
  flags : List Invocation.Flag := []
  bin : Bool := true
  record : Record := {}

@[coder_level 1] def launch (q : Request) : Invocation.Input := ⟨.command,q.print,false,q.flags⟩

@[coder_level 3] def update (s : State) (q : Request) : State :=
  let action := choose q.bin q.record
  let (t,status,_) := Invocation.dispatch (launch q) s fun old =>
    {home := true, attempts := old.attempts + (decide (action = .spawn)).toNat, last := action}
  if status = 2 then {t with last := .conflict} else t

@[coder_level 3] theorem early (s : State) (q : Request)
    (conflict : q.print = true ∨ ∃ f, f ∈ q.flags) :
    update s q = {s with last := .conflict} := by
  simp only [update,Invocation.no_interference (launch q) (by intro h; cases h) conflict]
  rfl

@[coder_level 3] def allowed (q : Request) : Bool :=
  !Invocation.conflict (launch q) && q.bin && eligible q.record && q.record.source

@[coder_level 3] theorem exact_effect (s : State) (q : Request) :
    let t := update s q
    t.attempts = s.attempts + (allowed q).toNat ∧
    (t.last = .spawn ↔ allowed q = true) ∧
    t.home = (s.home || !Invocation.conflict (launch q)) := by
  cases c : Invocation.conflict (launch q) <;> cases b : q.bin <;>
    cases e : eligible q.record <;> cases src : q.record.source <;>
    simp [update,Invocation.dispatch,c,choose,b,e,src,allowed]

@[coder_level 3] theorem history (s : State) (qs : List Request) :
    (qs.foldl update s).attempts = s.attempts + (qs.filter allowed).length := by
  induction qs generalizing s with
  | nil => simp
  | cons q qs ih =>
    rw [List.foldl_cons,ih,(exact_effect s q).1]
    cases h : allowed q <;> simp [List.filter,h] <;> omega

@[coder_level 3] theorem relocated (s : State) (q : Request) (moved : q.bin = false) :
    (update s q).attempts = s.attempts ∧ (update s q).last ≠ .spawn := by
  simp [(exact_effect s q).1,(exact_effect s q).2.1,allowed,moved]

@[coder_level 4] def probes : List Request :=
  [{print := true},{},{bin := false},{},
   {record := {bins := some ["other"],source := false}}, {record := {source := false}}]

@[coder_level 4] theorem witnesses :
    let s := probes.foldl update {}
    s.attempts = 2 ∧ s.last = .missing ∧ s.home ∧
    (update {} {print := true}).home = false ∧
    (update {} {bin := false}).last = .advise := by decide

@[coder_level 1] def selection (present same bytes : Bool) : Nat :=
  if !present then 1 else if !same then 2 else if !bytes then 3 else 0

@[coder_level 1] theorem selected (p s b : Bool) : selection p s b = 0 ↔ p ∧ s ∧ b := by
  cases p <;> cases s <;> cases b <;> decide

@[coder_level 4] def launches : List (List Nat) := Id.run do
  let mut s : State := {}
  let mut rows := []
  for (q,k) in probes.zipIdx 6 do
    s := update s q
    let (code,msg) := match s.last with
      | .conflict => (2,3) | .advise => (0,4) | .missing => (1,5) | .spawn => (1,6)
    rows := rows ++ [[k,2,code,msg,s.home.toNat]]
  return rows

@[coder_level 4] def check (k : Nat) (p s b : Bool) :=
  [k,1,selection p s b,s.toNat,b.toNat]

end Coder.System.Installed

open Coder.System.Installed in
@[coder_level 4] def Coder.installedLocal : List (List Nat) :=
  [[0,0,1,1,1], check 1 true true true, check 2 true false true, check 3 false false false,
   [4,2,0,1,0],[5,2,0,2,0]] ++ launches ++ [[12,0,1,1,1], check 13 true true false]
