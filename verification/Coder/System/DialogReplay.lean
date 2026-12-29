import Coder.System.ConsentRetry

/-! Direct nonfresh switch, one ordinary text follow-up and a new invocation
on reopen after a local logout. Only synthetic direct plan or anonymous
Responses. Successful storage; all POSTs return exactly one priced-or-unpriced
usage observation. Counting local postings, not estimating their cost. -/
namespace Coder.System.DialogReplay
open KeyHistory SplitLogin
open PendingDestination (Pending finish carries)
open Connection (Item)

@[coder_level 1] inductive Change where
  | same | replace | logout
  deriving DecidableEq

@[coder_level 2] def original : Connection.State :=
  ⟨⟨0,.responses,0,false⟩,[.user 1,.privateReasoning,.answer 2,.opaqueState],1,0,none⟩

@[coder_level 1] def replacement : List Action :=
  [.begin 8 true,.finish 8 ⟨8,2,[.wrongState,.code true true],⟨20,21,3600⟩,true⟩]

@[coder_level 2] def edits : Change → List Action
  | .same => []
  | .replace => replacement
  | .logout => [.logout]

@[coder_level 3] def dialog (m : Change) : ConsentRetry.Cut :=
  let a : Store := ⟨some 1, fun i => if i = 1 then some (⟨10,11,4102444800⟩,true) else none⟩
  ⟨a,original,{},[],⟨1,original,a⟩,[],edits m,.switch⟩

@[coder_level 1] def route (c : Connection.State) : Nat :=
  if c.route.identity = plan.identity then 2 else 1

-- Anonymous requests use no bearer. The plan request uses a fresh pin,
-- not necessarily the subject selected when confirmation was offered.
@[coder_level 3] def wire (s : State) : Option Nat :=
  if route s.chat = 1 then some 0 else
    match (request s none [] ⟨0,none,.terminal⟩).2 with
    | some (_,.dispatch (.plan i) (some _)) => some i
    | _ => none

@[coder_level 1] def features (c : Connection.State) : List Nat :=
  [(c.items.contains (.user 1) && c.items.contains (.answer 2)).toNat,
    (c.items.contains .privateReasoning).toNat,(c.items.contains .opaqueState).toNat,
    (c.epoch != original.epoch).toNat]

@[coder_level 3] def post (s : State) : List Nat :=
  match wire s with
  | none => List.replicate 7 0
  | some i => [route s.chat,i,(route s.chat == 2).toNat] ++ features s.chat

-- The user message precedes the credential gate. Only an actual reply
-- adds an answer and a local posting in this fixture.
@[coder_level 3] def submit (s : State) : Connection.State :=
  let sent := (wire s).isSome
  {s.chat with
    items := s.chat.items ++ [.user 3] ++ (if sent then [.answer 4] else [])
    calls := s.chat.calls + sent.toNat}

@[coder_level 3] def row (m : Change) (yes : Bool) : List Nat :=
  let x := dialog m
  let d := DialogTrail.screen x.initial x.pending x.pre x.label x.wait
  let s := finish d (if yes then .switch else .keep)
  let c := s.chat
  let switched := c.epoch != original.epoch
  let t := submit s
  let again := m == .logout
  let z : State := ⟨if again then (run (init s.auth) replacement).store else s.auth,t⟩
  let extra := again && (wire z).isSome
  [m.ctorIdx,yes.toNat,(d.label == .planMethod).toNat,1,1,1,s.auth.active.getD 0,
    (select s.auth).isSome.toNat,1,if switched then 1 else 2,route c,
    switched.toNat,switched.toNat,(c.items.contains (.user 1)).toNat,
    (c.items.contains (.answer 2)).toNat] ++ (features c).drop 1 ++ post s ++
   [if (wire s).isSome then 1 else 2,(t.items.contains (.user 3)).toNat,c.calls+1,t.calls,
    t.calls,route t] ++
   (if again then [z.auth.active.getD 0] ++ post z ++
     [(extra && t.items.contains (.user 3)).toNat,(extra && t.items.contains (.answer 4)).toNat,
       if extra then 3 else 2] else List.replicate 11 0) ++
   [route t,t.calls + extra.toNat,1,1]

end Coder.System.DialogReplay
namespace Coder
open System.DialogReplay
@[coder_level 3] def dialogAccount := [Change.same,.replace,.logout].flatMap fun m => [row m true,row m false]
end Coder
