import Coder.System.HandoffPrompt

/-! Finite projections for a cooperating stdio peer. Successful initialize,
valid new-session replies, stable offered sets through config, two chunks on
submitted prompts and timely EOF are fixture inputs. No callbacks. The
synthetic parked list stands for user, private reasoning, assistant. -/
namespace Coder.System.HandoffReplay
open HandoffOpen

@[coder_level 0] inductive Cut where
  | keep | before | after | missing | refused | select | submit | already
  deriving DecidableEq

@[coder_level 1] def submit (c : Cut) := c == .submit || c == .already

@[coder_level 1] def initial (c : Cut) : Live :=
  ⟨17,if c == .missing then [5] else [5,3],some (if c == .already then 3 else 5)⟩

@[coder_level 1] def setting (p : Live) (m : Nat) : Bool :=
  p.offered.contains m && p.current != some m

@[coder_level 1] def negotiated (c : Cut) (p : Live) (m : Nat) : Live :=
  if setting p m && c != .refused then {p with current := some m} else p

@[coder_level 2] def attempt (c : Cut) : Attempt :=
  let original : Listing := ⟨8,[5,3]⟩
  let replaced : Listing := {original with revision := 9}
  let dialog := if c == .before then replaced else original
  ⟨((4,8),3),12,true,original,c != .keep,dialog,.reply (negotiated c (initial c) 3),
    if c == .after then replaced else dialog⟩

@[coder_level 1] def outcome : Outcome → Nat
  | .blocked .declined => 1
  | .blocked .dialog | .stale _ => 2
  | .installed _ => 5
  | _ => 0

@[coder_level 0] inductive Frame where
  | init | initialized | create | created | set | configured | prompt | chunk | done
  deriving DecidableEq

@[coder_level 1] def frames (opened change send : Bool) : List Frame :=
  (if opened then [.init,.initialized,.create,.created] else []) ++
  (if change then [.set,.configured] else []) ++
  (if send then [.prompt,.chunk,.chunk,.done] else [])

@[coder_level 1] def ordinal (xs : List Frame) (e : Frame) : Nat :=
  if xs.contains e then xs.idxOf e + 1 else 0

@[coder_level 3] def response (a : Attempt) (n : List Nat) (send : Bool) : Option HandoffPrompt.Result :=
  if send then
    HandoffPrompt.run a n HandoffPrompt.Controls.edit (.typed 30) [.report false,.finish]
  else none

-- Profile, terminal and filesystem canaries are explicit expectations,
-- not deductions about OS identity, environment inheritance or rendering.
@[coder_level 3] def row (c : Cut) : List Nat :=
  let n := [20,21,22]
  let p := initial c
  let a := attempt c
  let r := run a
  let opened := r.effects.contains (.launch a.project)
  let created := r.effects.contains (.sessionNew a.project)
  let member := p.offered.contains a.row.2
  let set := created && setting p a.row.2
  let confirmed := set && agrees a.row.2 (negotiated c p a.row.2)
  let result := match r.outcome with
    | .mismatch _ => if member then 4 else 3
    | o => outcome o
  let z := response a n (submit c)
  let owned := match z.map HandoffPrompt.Result.verdict with
    | some (.prompt _ sid _) => sid == p.session
    | _ => false
  let v := (z.map (fun e => e.state.picker)).getD (picker a n)
  let send := !v.prompts.isEmpty
  let xs := frames opened set send
  let leaked := v.prompts.any (n.contains ·)
  [c.ctorIdx,a.yes.toNat,(submit c).toNat,1,1,1,(a.dialog.revision != a.selection.revision).toNat,
   if set then (if a.after.revision == a.selection.revision then 1 else 2) else 0,
   (a.after.revision != a.selection.revision).toNat,(a.after.models == a.selection.models).toNat,
   opened.toNat,opened.toNat,opened.toNat,xs.count .init,xs.count .initialized,
   xs.count .create,created.toNat,created.toNat,ordinal xs .create,ordinal xs .created,
   (created && member).toNat,(created && p.current == some a.row.2).toNat,
   xs.count .set,ordinal xs .set,ordinal xs .configured,confirmed.toNat,result,v.agent.isSome.toNat,
   xs.count .prompt,ordinal xs .prompt,owned.toNat,
   (v.prompts == [30]).toNat,xs.count .chunk,ordinal xs .done,send.toNat,xs.length,opened.toNat,
   (picker a n).prompts.length,leaked.toNat,0,0,(v.native == n).toNat,1,1]

@[coder_level 3] theorem same_refusal :
    let x := row .before
    let y := row .after
    x[26]? = some 2 ∧ y[26]? = some 2 ∧ x[10]? = some 0 ∧ y[10]? = some 1 ∧
    x[15]? = some 0 ∧ y[15]? = some 1 ∧ x[28]? = some 0 ∧ y[28]? = some 0 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Coder.System.HandoffReplay
namespace Coder
open System.HandoffReplay
@[coder_level 3] def handoffCut :=
  [Cut.keep,.before,.after,.missing,.refused,.select,.submit,.already].map row
end Coder
