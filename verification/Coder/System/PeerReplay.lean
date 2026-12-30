import Coder.System.PeerSessions

/-! Native Full text-only history. Measure calls and token counters, not cost.
Lock epochs and posting names are ghost labels. The lock's disk projection
is unused: this slice records the replies in one separate common history. -/
namespace Coder.System.Authority.PeerReplay
open PeerSessions

@[coder_level 2] structure Book where
  lock : LockIdentity.State
  chats : Pool
  opens : Nat := 0
  prompts : List Nat := []
  answers : List Nat := []
  stamps : List Nat := []
  bill : Accounting.Ledger := {}

@[coder_level 2] def start : Book := ⟨⟨{disk := Cases.disk},none⟩,empty,0,[],[],[],{}⟩
@[coder_level 1] def script : List Request :=
  [⟨1,some .allow⟩,⟨2,some .inheritGrant⟩,⟨3,some .revoke⟩,⟨2,none⟩,⟨4,some .inheritGrant⟩]

@[coder_level 1] def usage (n : Nat) : Accounting.Call :=
  {input := 40, cached := if n = 1 then 8 else 0, output := n, counted := true}

@[coder_level 2] def key (s : Book) (r : Request) : Lease.Key := ⟨r.alias,s.lock.core.epoch + 1⟩

@[coder_level 2] def takeLock (s : Book) (r : Request) :=
  let fd := Cases.ctx.owner.descriptor
  LockIdentity.next fd Cases.ctx.config s.lock (.reclaim r.alias (.path fd))

@[coder_level 3] def context (s : Book) (r : Request) : Context :=
  {Cases.ctx with owner := {Cases.ctx.owner with lease := key s r},projectPayload := false}

@[coder_level 3] def view (s : Book) (r : Request) : Environment :=
  let site := context s r
  let route := Cases.start.env.route
  let chats := update site.owner.root.record route.route.identity s.chats r
  ⟨takeLock s r,Trust.record (fun _ => none) site.projectKey false,route,
    ⟨chats.saved,(chats.live r.alias).getD false⟩⟩

@[coder_level 3] def record (s : Book) (r : Request) : Book :=
  let n := s.prompts.length + 1
  let site := context s r
  let lock := LockIdentity.next site.owner.descriptor site.config (takeLock s r) (.idle (key s r))
  ⟨lock,update site.owner.root.record Cases.start.env.route.route.identity s.chats r,
    s.opens + r.opening.isSome.toNat,s.prompts ++ [n],s.answers ++ [n],
    s.stamps ++ [(key s r).epoch],Accounting.record s.bill (usage n)⟩

-- Valid schedules only: no silent fallback from a missing terminal to an off
-- grant, no accounting after a denied acquisition or failed identity sample.
@[coder_level 3] def admissible (s : Book) (r : Request) : Bool :=
  (r.opening.isSome || (s.chats.live r.alias).isSome) &&
    (policy (context s r) (view s r)).isSome

@[coder_level 3] def row (s : Book) (r : Request) : List Nat :=
  let e := view s r
  let c := context s r
  let t := record s r
  [(s.prompts.length + 1),r.alias,(e.shell.grants c.owner.root.record).isSome.toNat,
    ((policy c e).any Prod.snd).toNat,(t.chats.saved c.owner.root.record).isSome.toNat,
    (visible {c with projectPayload := true} e).toNat,s.prompts.length + 1,s.answers.length,
    e.lock.core.held.isSome.toNat,t.lock.core.held.isNone.toNat,t.opens,t.stamps.length,
    t.stamps.eraseDups.length,t.bill.calls,t.bill.input,t.bill.output,t.bill.cached,t.prompts.length]

@[coder_level 3] def rows (s : Book) : List Request → List (List Nat)
  | [] => []
  | r :: rs => if admissible s r then row s r :: rows (record s r) rs else []

@[coder_level 4] theorem witness :
    let seen := rows start script
    let last := script.foldl record start
    seen.length = 5 ∧ seen.map (fun x => x[3]?) = [some 1,some 1,some 0,some 1,some 0] ∧
    last.chats.live 2 = some true ∧ last.chats.live 4 = some false ∧
    last.chats.saved Cases.ctx.owner.root.record = none ∧ last.opens = 4 ∧
    last.stamps.Nodup ∧ last.stamps = last.prompts ∧ last.answers = last.prompts ∧
    last.bill.calls = last.stamps.length ∧ last.bill.priced = false ∧ last.bill.complete = true := by
  decide +kernel

end Coder.System.Authority.PeerReplay
namespace Coder
open System.Authority.PeerReplay
@[coder_level 3] def peerGrant := rows start script
end Coder
