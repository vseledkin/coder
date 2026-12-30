import Coder.System.PickLock
import Coder.System.HandoffOptions
import Coder.System.HandoffReplay
import Coder.System.ReturnReplay

/-! An empty composer under the picker and a single shared label (2, `m`).
The peer keeps both labels, confirms each change and answers an ordinary
prompt with two chunks. Journal, profile and terminal samples are expected
canaries, not derived from lock identity or permission safety. -/
namespace Coder.System.PickReplay
open PickReclaim PickLock

@[coder_level 0] inductive Case where
  | palette | ordinary | raw
  deriving DecidableEq

@[coder_level 1] def cfg := Session.fixture 100
@[coder_level 1] def fd : LockIdentity.Identity := ⟨5,12⟩
@[coder_level 1] def empty := Refresh.initial {state := Session.initial cfg}
@[coder_level 1] def screen : Screen := {side := .external}
@[coder_level 1] def target := Choice.native 1 ((1,8),2)
@[coder_level 1] def normal : Input := ⟨"delegate check",none⟩
@[coder_level 1] def raw : Input := ⟨command target,none⟩
@[coder_level 1] def submit : Case → Input
  | .palette => ⟨command target,some target⟩
  | .ordinary => normal
  | .raw => raw

@[coder_level 2] def owner (k : Case) :=
  if k == .raw then empty else Refresh.claimed fd empty ⟨7,1⟩

@[coder_level 2] def first (k : Case) := claim fd cfg (owner k) 4 (.path fd) {}

-- In the old controller only, busy recovery merged the choice command
-- as if it were manual text. No forwarding takes place inside restoration.
@[coder_level 2] def restore (legacy : Bool) (k : Case) :=
  let i := submit k
  if legacy && (first k).1 == .busy then (update screen {i with choice := none} {},none)
  else handle screen i {} (first k).1

@[coder_level 2] def unlocked (k : Case) := Refresh.close (first k).2 (first k).2.lock.core.disk

@[coder_level 2] def nextInput (legacy : Bool) (k : Case) :=
  let z := restore legacy k
  if k == .raw then z.2 else
  let retry := enter z.1 none {}
  retry.2.bind fun (_,i) =>
    (handle retry.1 i {} (claim fd cfg (unlocked k) 4 (.path fd) {}).1).2

@[coder_level 2] def setup : HandoffOptions.Case :=
  let listing : HandoffOpen.Listing := ⟨8,[0,1,2]⟩
  ⟨((4,8),1),12,true,listing,true,listing,17,⟨[0,1,2],0⟩,⟨[0,1,2],1⟩,listing⟩

@[coder_level 2] def select (i : Option (Side × Input)) : HandoffOptions.Selection :=
  let old := (HandoffOptions.pick setup).final
  if i == some (Side.external,raw) then HandoffOptions.select setup.sid 2 old ⟨old.offered,2⟩
  else ⟨none,old,true⟩

-- Reconfigure the already installed external route, not another session/new.
@[coder_level 3] def probe (i : Option (Side × Input)) (typed : Bool) := do
  let (r,s) ← HandoffOpen.access (HandoffOptions.evidence setup) []
  let p := select i
  guard (p.ok && (typed || i == some (Side.external,normal)))
  let m := p.final.current
  let u := {r with model := m}
  let q := {s with picker := {s.picker with agent := some m}}
  let live := {HandoffOptions.cache setup with opening := .reply ⟨r.session,p.final.offered,some m⟩}
  let v := HandoffPrompt.judge live u HandoffPrompt.Controls.edit (some 30)
  HandoffPrompt.finish u q v [.report false,.finish]

@[coder_level 3] def back (s : Refresh.State) (z : HandoffPrompt.Result) := do
  let (_,i) ← (pick screen .palette target none {}).2
  guard (i.choice == some target && i.text == command target)
  let k : Lease.Key := ⟨4,s.lock.core.epoch+1⟩
  let t := Refresh.claimed fd s k
  guard ((claim fd cfg s 4 (.path fd) {}).1 == Decision.ready k)
  LeaveLease.exitAt t k {} [] (ReturnReplay.request .switch) z

@[coder_level 3] def row (legacy : Bool) (k : Case) : List Nat :=
  let initial := (HandoffOptions.pick setup).final
  let contention := k != .raw
  let busy := (first k).1 == .busy
  let picked := k == .palette
  let z := restore legacy k
  let reopen := busy && picked && !legacy
  let composer := if !busy then 0 else if z.1.text == "" then 1 else if z.1.text == normal.text then 2
    else if z.1.text == raw.text then 3 else 4
  let free := unlocked k
  let taken := claim fd cfg free 4 (.path fd) {}
  let held := (claim fd cfg (first k).2 9 (.path fd) {}).1 == .busy
  let released := taken.1 == Decision.ready ⟨4,free.lock.core.epoch+1⟩
  let i := nextInput legacy k
  let after := select i
  let m := after.final.current
  let switched := after.call.isSome
  let response := probe i (k != .ordinary)
  let sent := response.any fun a => a.verdict == .prompt m setup.sid 30 && a.state.picker.prompts == [30]
  let blocked := (claim fd cfg taken.2 9 (.path fd) {}).1 == .busy
  let r := response.bind (back (Refresh.close taken.2 taken.2.lock.core.disk))
  let saved := r.any fun b => b.command == some ((1,8),2)
  let opened := (HandoffOptions.report setup).outcome == .installed setup.sid
  let activation := (HandoffOptions.request setup).isSome
  let a := HandoffReplay.frames opened activation false
  let b := HandoffReplay.frames false switched sent
  let ordinal := fun e => if b.contains e then a.length + HandoffReplay.ordinal b e else 0
  [k.ctorIdx,contention.toNat,picked.toNat,initial.current,(initial.offered.contains 2).toNat,
    2*picked.toNat,picked.toNat,picked.toNat,contention.toNat,busy.toNat,reopen.toNat,
    (busy && !reopen).toNat,composer,(busy && held).toNat,(busy && z.2.isNone).toNat,
    (busy && z.2.isNone).toNat,busy.toNat,(busy && released).toNat,busy.toNat,m,
    switched.toNat,(k == .ordinary && sent).toNat,m,sent.toNat,blocked.toNat,if sent then m else 0,
    1,2,1,r.isSome.toNat,if saved then 3 else 0,r.isSome.toNat,opened.toNat,a.count .create,
    a.count .set,b.count .set,ordinal .set,ordinal .prompt,b.count .prompt,b.count .done,
    a.length+b.length,1,0,GoalResume.calls taken.2.lock.core.disk,(r.any fun e => e.items == []).toNat,
    1,saved.toNat,1]

@[coder_level 3] theorem distinction :
    (restore true .palette).2 = none ∧ (restore false .palette).2 = none ∧
    nextInput true .palette = some (Side.external,raw) ∧ nextInput false .palette = none ∧
    nextInput false .ordinary = some (Side.external,normal) ∧ nextInput false .raw = some (Side.external,raw) ∧
    (select (nextInput true .palette)).call = some (17,2) ∧
    (select (nextInput false .palette)).call = none := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Coder.System.PickReplay
namespace Coder
open System.PickReplay
@[coder_level 3] def busyPick := [Case.palette,.ordinary,.raw].map (row false)
end Coder
