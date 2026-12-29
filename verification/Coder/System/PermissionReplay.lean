import Coder.System.PermissionHistory

/-! Cooperative peer schedule. Permission issues are serialized; frame
ordinals include the six handshake frames and peer updates. The emitted
verdict, echo and option position come from received packets only. -/
namespace Coder.System.PermissionReplay
open PermissionChoice PermissionLoop

@[coder_level 1] def route : Route := ⟨[71,72],5,9⟩

@[coder_level 0] inductive Close | normal | early | localStop deriving DecidableEq

@[coder_level 1] structure Stimulus where
  question : Question
  yes : Bool

@[coder_level 1] structure Turn where
  text : Nat
  offers : List Stimulus
  close : Close

@[coder_level 1] def offer (n : Nat) (yes : Bool) : Stimulus :=
  let kinds : List Kind := if n = 3 then [.always .allow,.once .allow]
    else if n = 4 then [.once .reject,.always .allow,.once .allow]
    else [.always .allow,.once .allow,.once .reject]
  let options := kinds.zipIdx.map fun (k,i) => Row.mk k (.valid (n*10+i))
  let owner := if n = 2 then 8 else route.session
  ⟨⟨if n = 5 then 4 else n,.valid owner,⟨.valid n,some options⟩⟩,yes⟩

@[coder_level 4] def peer : List Turn :=
  [⟨1,[offer 1 false],.normal⟩,⟨2,[offer 2 false,offer 3 false],.normal⟩,
   ⟨3,[offer 4 true,offer 5 false],.normal⟩,⟨4,[offer 6 true],.early⟩]

@[coder_level 4] def interrupted : List Turn := [⟨5,[offer 7 true],.localStop⟩]

@[coder_level 1] def script (t : Turn) : List Event :=
  .prompt t.text :: (t.offers.flatMap fun a => [.issue a.question] ++
    (if t.close = .early then [.report true] else []) ++ [.answer a.yes,.receive]) ++
  match t.close with
  | .normal => [.report false,.finish]
  | .early => [.finish]
  | .localStop => [.interrupt]

@[coder_level 0] structure Timing where
  slot : Nat
  start : Nat
  issue : Nat
  receipt : Nat
  boundary : Nat
  close : Close

-- Each ordinary turn ends with an update and a result. A local interrupt
-- replaces the result by a cancel; the early peer stop omits the update.
@[coder_level 1] def times : Nat → List Turn → List Timing
  | _, [] => []
  | frame, t :: ts =>
    let start := frame+1
    let n := t.offers.length
    let early := decide (t.close = .early)
    let stop := start + 2*n + (if early then 0 else 2)
    let stamps := (List.range n).map fun i =>
      let issue := start + 2*i + 1
      Timing.mk (i+1) start issue (issue+1+early.toNat) stop t.close
    stamps ++ times (stop + early.toNat) ts

@[coder_level 0] def position (rows : List Row) (test : Row → Bool) :=
  ((rows.findIdx? test).map (· + 1)).getD 0

@[coder_level 4] def row (runId : Nat) (ids : List Nat) (p : Packet) (t : Timing) : List Nat :=
  let c := callback p.question
  let key := if asks (some route.session) p.prompt.isSome c then 1+p.yes.toNat else 0
  let rows := p.question.request.options.getD []
  let code : Nat × Nat := match p.decision with
    | .cancelled => (0,0)
    | .selected side id => (if side = Side.allow then 2 else 1,position rows (·.id == Field.valid id))
  let endCode := match t.close with | .normal => 1 | .early => 2 | .localStop => 3
  [runId,key,p.prompt.getD 0,t.slot,ids.idxOf p.question.id+1,ids.idxOf p.echo+1,
    (owned (some route.session) c).toNat,position rows (·.kind == .once .allow),
    position rows (·.kind == .once .reject),code.1,code.2,t.start,t.issue,t.receipt,t.boundary,endCode]

@[coder_level 4] def predict (runId : Nat) (ts : List Turn) : List (List Nat) :=
  let ids := ts.flatMap (fun t => t.offers.map (·.question.id))
  let stamps := times 6 ts
  match run route (initial route) (ts.flatMap script) with
  | none => []
  | some t => if t.read.length = stamps.length ∧ t.queued.isEmpty ∧ t.phase = .offline then
      List.zipWith (row runId ids) t.read stamps else []

end Coder.System.PermissionReplay

namespace Coder
open System.PermissionReplay
@[coder_level 4] def permissionReceipt : List (List Nat) := predict 1 peer ++ predict 2 interrupted
end Coder
