import Coder.System.SplitLogin

/-! A fixed explicit plan route, one request invocation. An outer proposal is
externally authorized to try again; an inner proposal supplies an eligible
first 401 (not preview, and retryable if submission tracking requires it).
Neither is proof of network delivery. The only bearer passed back as rejected
comes from the outer dispatch. All labels and times are synthetic. -/
namespace Coder.System.PinRenew
open KeyHistory
open SplitLogin (World Action)
open RequestPin (Source Effect Sample)

@[coder_level 1] structure Mint where
  now : Nat
  reply : Reply

-- `before` precedes outer reselection. `gap` ends at the locked mint cut.
-- Lists are external account actions, never additional transport attempts.
@[coder_level 2] inductive Call where
  | outer (before gap : List Action) (m : Mint)
  | inner (gap : List Action) (m : Mint)

@[coder_level 3] structure Session where
  world : World
  gate : RequestPin.State := {}
  ticket : Option (Nat × Nat) := none

@[coder_level 2] structure Cut where
  live : World
  selected : Option Nat
  demand : Demand
  outer : Bool

-- No ticket, no inner check. Neither proposal runs its attached schedule
-- on a closed request. Unrelated external actions can still change the world.
@[coder_level 3] def prepare (s : Session) (e : Call) : Option Cut :=
  if s.gate.closed then none else
  match e with
  | .outer before gap m =>
    let w := SplitLogin.run s.world before
    some ⟨SplitLogin.run w gap,select w.store,⟨m.now,none,m.reply⟩,true⟩
  | .inner gap m => do
    let (i,k) ← s.ticket
    some ⟨SplitLogin.run s.world gap,some i,⟨m.now,some k,m.reply⟩,false⟩

-- Selection mismatch must not even rotate or clear the newly selected account.
@[coder_level 3] def mint (pin : RequestPin.Pin) (q : Cut) : Store × Option Nat :=
  match q.selected with
  | none => (q.live.store,none)
  | some i => if pin = none ∨ pin = some (.plan i) then token q.live.store i q.demand
              else (q.live.store,none)

@[coder_level 3] def sample (pin : RequestPin.Pin) (q : Cut) : Sample :=
  ⟨q.selected.map Source.plan,(mint pin q).2⟩

@[coder_level 1] def issuedTicket (outer : Bool) : Effect → Option (Nat × Nat)
  | .dispatch (.plan i) (some k) => if outer then some (i,k) else none
  | _ => none

@[coder_level 3] def commit (s : Session) (q : Cut) (g : RequestPin.State) (e : Effect) : Session :=
  ⟨{q.live with store := (mint s.gate.pin q).1},g,issuedTicket q.outer e⟩

-- Thread the whole gate, including its closed bit, through every check.
@[coder_level 3] def step (s : Session) (e : Call) : Session × Option Effect :=
  match prepare s e with
  | none => (s,none)
  | some q => match RequestPin.step s.gate (sample s.gate.pin q) with
    | none => (s,none)
    | some (g,f) => (commit s q g f,some f)

@[coder_level 3] def walk (s : Session) : List Call → Session
  | [] => s
  | e :: es => walk (step s e).1 es

@[coder_level 3] def samples (s : Session) : List Call → List Sample
  | [] => []
  | e :: es => ((prepare s e).map (sample s.gate.pin)).toList ++ samples (step s e).1 es

variable {s : Session} {e : Call} {q : Cut} {f : Effect} {g : RequestPin.State}
  {i k : Nat} {m : Mint} {before gap : List Action}

@[coder_level 3] theorem prepared (h : prepare s e = some q) : s.gate.closed = false := by
  cases c : s.gate.closed <;> simp_all [prepare]

@[coder_level 3] theorem checked (h : prepare s e = some q)
    (check : RequestPin.step s.gate (sample s.gate.pin q) = some (g,f)) :
    step s e = (commit s q g f,some f) := by simp [step,h,check]

@[coder_level 3] theorem observed (hit : (step s e).2 = some f) :
    ∃ q, prepare s e = some q ∧ RequestPin.step s.gate (sample s.gate.pin q) =
      some ((step s e).1.gate,f) ∧ (step s e).1 = commit s q (step s e).1.gate f := by
  cases h : prepare s e with
  | none => simp [step,h] at hit
  | some q =>
    cases c : RequestPin.step s.gate (sample s.gate.pin q) with
    | none => simp [step,h,c] at hit
    | some p =>
      rcases p with ⟨u,r⟩
      rw [checked h c] at hit ⊢
      cases hit
      exact ⟨q,rfl,c,rfl⟩

-- The trace erases only stuttering proposals, not consumed refusals.
@[coder_level 3] theorem threaded (s : Session) (es : List Call) :
    RequestPin.run s.gate (samples s es) = some (walk s es).gate := by
  induction es generalizing s with
  | nil => rfl
  | cons e es ih =>
    rw [samples,walk]
    cases h : prepare s e with
    | none => simpa [step,h] using ih s
    | some q =>
      cases c : RequestPin.step s.gate (sample s.gate.pin q) with
      | none => simp [RequestPin.step,prepared h] at c
      | some p =>
        rcases p with ⟨u,f⟩
        rw [checked h c]
        simp only [Option.map_some,Option.toList_some,List.cons_append,List.nil_append,
          RequestPin.run,c,Option.bind_some]
        exact ih (commit s q u f)

@[coder_level 3] theorem closed (stop : s.gate.closed = true) (es : List Call) :
    walk s es = s ∧ samples s es = [] ∧ ∀ e, step s e = (s,none) := by
  have off (e : Call) : prepare s e = none := by simp [prepare,stop]
  have idle (e : Call) : step s e = (s,none) := by simp [step,off]
  induction es with
  | nil => exact ⟨rfl,rfl,idle⟩
  | cons e es ih => simpa [walk,samples,off,idle] using ih

@[coder_level 3] theorem refused {why : RequestPin.Reason} (hit : (step s e).2 = some (.refuse why))
    (es : List Call) :
    let t := (step s e).1
    t.gate.closed = true ∧ t.ticket = none ∧ walk t es = t ∧ samples t es = [] ∧
      ∀ a, step t a = (t,none) := by
  obtain ⟨q,_,check,post⟩ := observed hit
  have stop := (RequestPin.refusal check).1
  exact ⟨stop,by rw [post]; rfl,closed stop es⟩

@[coder_level 3] theorem same {c d : Source} {a b : Option Nat} {later : Call} (es : List Call)
    (first : (step s e).2 = some (.dispatch c a))
    (last : (step (walk (step s e).1 es) later).2 = some (.dispatch d b)) : c = d := by
  obtain ⟨_,_,one,_⟩ := observed first
  obtain ⟨_,_,two,_⟩ := observed last
  exact (RequestPin.same one (threaded _ es) two).1

-- Dispatch certifies eligibility at locked mint and the actual stored
-- grant afterwards. There is no claim about the intervening account path.
@[coder_level 3] theorem sent (hit : (step s e).2 = some (.dispatch (.plan i) (some k))) :
    let t := (step s e).1
    t.gate = ⟨some (.plan i),false⟩ ∧ select t.world.store = some i ∧
    ∃ q p, prepare s e = some q ∧ q.selected = some i ∧ select q.live.store = some i ∧
      t.world.store.saved i = some (p,true) ∧ k = p.access ∧
      t.world.slot = q.live.slot ∧ t.ticket = (if q.outer then some (i,k) else none) := by
  obtain ⟨q,ready,check,post⟩ := observed hit
  obtain ⟨_,src,pin,tok,gate⟩ := RequestPin.dispatch.mp check
  have sel : q.selected = some i := by simpa [sample] using src
  have eq : mint s.gate.pin q = token q.live.store i q.demand := by simp [mint,sel,pin]
  have ok : (token q.live.store i q.demand).2 = some k := by
    rw [← eq]; exact tok.1.symm
  obtain ⟨live,now,p,saved,access⟩ := issued _ _ _ _ ok
  intro t
  have auth : t.world.store = (token q.live.store i q.demand).1 := by
    unfold t; rw [post]; exact congrArg Prod.fst eq
  refine ⟨gate,by rw [auth]; exact now,q,p,ready,sel,live,?_,access,?_,?_⟩
  · rw [auth]; exact saved
  · unfold t; rw [post]; rfl
  · unfold t; rw [post]; rfl

@[coder_level 3] theorem outerCut
    (hit : (step s (.outer before gap m)).2 = some (.dispatch (.plan i) (some k))) :
    let t := (step s (.outer before gap m)).1
    let w := SplitLogin.run s.world before
    select w.store = some i ∧ select (SplitLogin.run w gap).store = some i ∧
    t.gate = ⟨some (.plan i),false⟩ ∧ t.ticket = some (i,k) ∧
    t.world.slot = (SplitLogin.run w gap).slot ∧
    token (SplitLogin.run w gap).store i ⟨m.now,none,m.reply⟩ = (t.world.store,some k) := by
  obtain ⟨gate,_,q,p,ready,sel,live,_,_,slot,ticket⟩ := sent hit
  obtain ⟨r,pre,check,post⟩ := observed hit
  have eq := Option.some.inj (pre.symm.trans ready)
  subst r
  have unlocked := prepared ready
  simp only [prepare,unlocked,Bool.false_eq_true,↓reduceIte,Option.some.injEq] at ready
  subst q
  change select (SplitLogin.run s.world before).store = some i at sel
  obtain ⟨_,_,pin,tok,_⟩ := RequestPin.dispatch.mp check
  intro t w
  refine ⟨sel,live,gate,ticket,slot,Prod.ext ?_ ?_⟩
  · unfold t; rw [post]; simp only [commit,mint,w,sel,ite_eq_left pin]
  · have minted := tok.1.symm
    simpa only [sample,mint,sel,ite_eq_left pin] using minted

-- No caller-supplied rejected value or subject. The post-outer world (not
-- the original one) is the starting point for every split-login gap.
@[coder_level 3] theorem rejected (xs : List Action) (n : Mint)
    (hit : (step s (.outer before gap m)).2 = some (.dispatch (.plan i) (some k))) :
    let t := (step s (.outer before gap m)).1
    let w := SplitLogin.run t.world xs
    let q : Cut := ⟨w,some i,⟨n.now,some k,n.reply⟩,false⟩
    prepare t (.inner xs n) = some q ∧
    mint t.gate.pin q = token w.store i ⟨n.now,some k,n.reply⟩ := by
  obtain ⟨_,_,gate,ticket,_⟩ := outerCut hit
  simp [prepare,gate,ticket,mint]

-- General one-401 budget, including failure. No new outer attempt is
-- inferred from this result.
@[coder_level 3] theorem spent (h : prepare s (.inner gap m) = some q) :
    let t := (step s (.inner gap m)).1
    t.ticket = none ∧ ∀ xs n, step t (.inner xs n) = (t,none) := by
  have op := prepared h
  have out : q.outer = false := by
    cases a : s.ticket with
    | none => simp [prepare,op,a] at h
    | some p => simp [prepare,op,a] at h; subst q; rfl
  intro t
  have no : t.ticket = none := by
    cases c : RequestPin.step s.gate (sample s.gate.pin q) with
    | none => simp [RequestPin.step,op] at c
    | some p =>
      rcases p with ⟨u,f⟩
      unfold t; rw [checked h c]
      simp only [commit,out]
      unfold issuedTicket; split <;> rfl
  exact ⟨no,fun xs n => by simp [step,prepare,no]⟩

-- Both checks share one pin. A 401 uses its original subject, feeding the
-- returned state back even on failures with durable side effects.
@[coder_level 3] theorem innerResult (xs : List Action) (n : Mint)
    (hit : (step s (.outer before gap m)).2 = some (.dispatch (.plan i) (some k))) :
    let t := (step s (.outer before gap m)).1
    let w := SplitLogin.run t.world xs
    let r := token w.store i ⟨n.now,some k,n.reply⟩
    step t (.inner xs n) =
      (⟨{w with store := r.1},⟨some (.plan i),r.2.isNone⟩,none⟩,
        some (RequestPin.resolve (.plan i) r.2)) := by
  obtain ⟨ready,issued⟩ := rejected xs n hit
  have gate := (outerCut hit).2.2.1
  intro t w r
  let q : Cut := ⟨w,some i,⟨n.now,some k,n.reply⟩,false⟩
  change prepare t (.inner xs n) = some q at ready
  change mint t.gate.pin q = r at issued
  change t.gate = _ at gate
  have obs : sample t.gate.pin q = ⟨some (.plan i),r.2⟩ := by
    unfold sample; rw [issued]; rfl
  simp only [step,ready,obs,commit,issued]
  rw [gate]
  cases h : r.2 <;> simp [RequestPin.step,RequestPin.check,RequestPin.resolve,issuedTicket,q]

-- Classify a changed account, logout or other loss of eligibility at the
-- very same cut. Outer reselection fails before mint; inner locked mint
-- fails for the old subject. No account is modified by either refusal.
@[coder_level 3] theorem stale (xs : List Action) (n : Mint)
    (hit : (step s (.outer before gap m)).2 = some (.dispatch (.plan i) (some k)))
    (off : select (SplitLogin.run (step s (.outer before gap m)).1.world xs).store ≠ some i) :
    let t := (step s (.outer before gap m)).1
    let w := SplitLogin.run t.world xs
    let stop : Session := ⟨w,⟨some (.plan i),true⟩,none⟩
    step t (.inner xs n) = (stop,some (.refuse .unavailable)) ∧
    step t (.outer xs [] n) = (stop,some (.refuse
      (if (select w.store).isNone then .missing else .changed))) := by
  intro t w stop
  change select w.store ≠ some i at off
  have gate : t.gate = _ := (outerCut hit).2.2.1
  constructor
  · have h := innerResult xs n hit
    have lost := locked w.store i ⟨n.now,some k,n.reply⟩ off
    dsimp only at h
    rw [lost] at h
    exact h
  · cases sel : select w.store with
    | none =>
      have eq : prepare t (.outer xs [] n) = some ⟨w,none,⟨n.now,none,n.reply⟩,true⟩ := by
        simp only [prepare,gate,Bool.false_eq_true,↓reduceIte]; rw [← sel]; rfl
      simp [step,eq,sample,mint,gate,RequestPin.step,RequestPin.check,commit,issuedTicket,stop]
    | some j =>
      have diff : i ≠ j := by intro eq; subst j; exact off sel
      have eq : prepare t (.outer xs [] n) = some ⟨w,some j,⟨n.now,none,n.reply⟩,true⟩ := by
        simp only [prepare,gate,Bool.false_eq_true,↓reduceIte]; rw [← sel]; rfl
      simp [step,eq,sample,mint,gate,RequestPin.step,RequestPin.check,commit,issuedTicket,stop,diff]

@[coder_level 3] theorem logout (xs : List Action) (n : Mint)
    (hit : (step s (.outer before gap m)).2 = some (.dispatch (.plan i) (some k))) :
    let t := (step s (.outer before gap m)).1
    let w := SplitLogin.run t.world xs
    let gone := SplitLogin.run t.world (xs ++ [.logout])
    gone.store.active = w.store.active ∧ select gone.store = none ∧
    step t (.inner (xs ++ [.logout]) n) =
      (⟨gone,⟨some (.plan i),true⟩,none⟩,some (.refuse .unavailable)) ∧
    step t (.outer (xs ++ [.logout]) [] n) =
      (⟨gone,⟨some (.plan i),true⟩,none⟩,some (.refuse .missing)) := by
  intro t w gone
  have eq : gone.store = update w.store .logout := by
    simp [gone,w,SplitLogin.run,List.foldl_append,SplitLogin.step]
  have off : select gone.store = none := eq ▸ (cleared w.store).2.1
  refine ⟨eq ▸ (cleared w.store).1,off,?_⟩
  have r := stale (xs ++ [.logout]) n hit (by rw [off]; simp)
  dsimp only at r
  rw [off] at r
  exact r

-- A ticket entails the corresponding open gate. In particular there is no
-- ignored proposal that could keep a live ticket on an initialized path.
@[coder_invariant, coder_level 3] def Valid (s : Session) : Prop :=
  ∀ i k, s.ticket = some (i,k) → s.gate = ⟨some (.plan i),false⟩ ∧
    select s.world.store = some i ∧ ∃ p, s.world.store.saved i = some (p,true) ∧ k = p.access

@[coder_level 3] theorem lastTicket (valid : Valid s) (ticket : (step s e).1.ticket = some (i,k)) :
    ∃ pre xs n, e = .outer pre xs n ∧ (step s e).2 = some (.dispatch (.plan i) (some k)) := by
  cases h : prepare s e with
  | none =>
    have prior : s.ticket = some (i,k) := by simpa [step,h] using ticket
    have gate := (valid i k prior).1
    cases e <;> simp [prepare,gate,prior] at h
  | some q =>
    cases c : RequestPin.step s.gate (sample s.gate.pin q) with
    | none => simp [RequestPin.step,prepared h] at c
    | some p =>
      rcases p with ⟨u,f⟩
      cases e with
      | inner xs n =>
        have off := (spent h).1
        rw [off] at ticket; contradiction
      | outer pre xs n =>
        refine ⟨pre,xs,n,rfl,?_⟩
        rw [checked h c] at ticket ⊢
        change issuedTicket q.outer f = some (i,k) at ticket
        unfold issuedTicket at ticket
        split at ticket
        · split at ticket
          · cases ticket; rfl
          · contradiction
        · contradiction

@[coder_level 3] theorem preserves (valid : Valid s) (e : Call) : Valid (step s e).1 := by
  intro i k ticket
  obtain ⟨_,_,_,_,hit⟩ := lastTicket valid ticket
  obtain ⟨gate,sel,_,p,_,_,_,saved,access,_⟩ := sent hit
  exact ⟨gate,sel,p,saved,access⟩

@[coder_level 3] theorem reachable (valid : Valid s) (es : List Call) : Valid (walk s es) := by
  induction es generalizing s with
  | nil => exact valid
  | cons e es ih => exact ih (preserves valid e)

-- No arbitrary rejection label or initial ticket on a fresh trace.
@[coder_level 3] theorem provenance (w : World) (es : List Call)
    (ticket : (walk {world := w} es).ticket = some (i,k)) :
    ∃ prefixCalls pre xs n, es = prefixCalls ++ [.outer pre xs n] ∧
      (step (walk {world := w} prefixCalls) (.outer pre xs n)).2 =
        some (.dispatch (.plan i) (some k)) := by
  rw [← List.reverse_reverse es] at ticket ⊢
  cases rev : es.reverse with
  | nil => rw [rev] at ticket; cases ticket
  | cons e xs =>
    rw [rev,List.reverse_cons] at ticket
    rw [List.reverse_cons]
    have append (s : Session) (ys : List Call) : walk s (ys ++ [e]) = (step (walk s ys) e).1 := by
      induction ys generalizing s with
      | nil => rfl
      | cons x ys ih => exact ih (step s x).1
    rw [append] at ticket
    have valid : Valid {world := w} := by simp [Valid]
    obtain ⟨a,b,c,rfl,hit⟩ := lastTicket (reachable valid xs.reverse) ticket
    exact ⟨xs.reverse,a,b,c,rfl,hit⟩

-- Projection to the earlier open-gate interface at the selection cut.
-- For an atomic edit list whose final store equals the split gap's store,
-- both produce the same credential post-store, full successor and effect.
@[coder_level 3] theorem projects (s : Session) (before gap : List Action) (m : Mint)
    (chat : Connection.State) (edits : List Edit) (route : chat.route.identity = plan.identity)
    (openGate : s.gate.closed = false)
    (eq : edits.foldl update (SplitLogin.run s.world before).store =
      (SplitLogin.run (SplitLogin.run s.world before) gap).store) :
    let w := SplitLogin.run s.world before
    let actual := step s (.outer before gap m)
    request ⟨w.store,chat⟩ s.gate.pin edits ⟨m.now,none,m.reply⟩ =
      (actual.1.world.store,actual.2.map (fun f => (actual.1.gate,f))) := by
  intro w actual
  let q : Cut := ⟨SplitLogin.run w gap,select w.store,⟨m.now,none,m.reply⟩,true⟩
  have ready : prepare s (.outer before gap m) = some q := by simp [prepare,openGate,q,w]
  have same : s.gate = ⟨s.gate.pin,false⟩ := by rw [← openGate]
  have prior : request ⟨w.store,chat⟩ s.gate.pin edits ⟨m.now,none,m.reply⟩ =
      ((mint s.gate.pin q).1,RequestPin.step s.gate (sample s.gate.pin q)) := by
    simp only [request,source,route,↓reduceIte,w,eq,sample,mint,q]
    rw [← same]; cases select (SplitLogin.run s.world before).store <;> rfl
  cases c : RequestPin.step s.gate (sample s.gate.pin q) with
  | none => simp [RequestPin.step,openGate] at c
  | some p =>
    rcases p with ⟨u,f⟩
    unfold actual
    rw [prior,c,checked ready c]; rfl

-- Arbitrary independent account edits can still run after refusal. They
-- do not reopen this invocation or authorize even a single further mint.
@[coder_level 3] theorem afterClose (stop : s.gate.closed = true) (xs : List Action) (es : List Call) :
    let t := {s with world := SplitLogin.run s.world xs}
    walk t es = t ∧ samples t es = [] ∧ ∀ e, step t e = (t,none) := by
  intro t; exact closed (s := t) stop es

-- Conversely, changes after reselection but before an OUTER mint also
-- yield unavailable (not changed). No eligibility is leased by selection.
@[coder_level 3] theorem lostAtMint (op : s.gate.closed = false)
    (pin : s.gate.pin = none ∨ s.gate.pin = some (.plan i))
    (selected : select (SplitLogin.run s.world before).store = some i)
    (off : select (SplitLogin.run (SplitLogin.run s.world before) gap).store ≠ some i) (m : Mint) :
    step s (.outer before gap m) =
      (⟨SplitLogin.run (SplitLogin.run s.world before) gap,⟨some (.plan i),true⟩,none⟩,
        some (.refuse .unavailable)) := by
  let w := SplitLogin.run (SplitLogin.run s.world before) gap
  let q : Cut := ⟨w,some i,⟨m.now,none,m.reply⟩,true⟩
  have ready : prepare s (.outer before gap m) = some q := by simp [prepare,op,selected,q,w]
  have no : mint s.gate.pin q = (w.store,none) := by
    simp only [mint,q,ite_eq_left pin]; exact locked _ _ _ off
  have check : RequestPin.step s.gate (sample s.gate.pin q) =
      some (⟨some (.plan i),true⟩,.refuse .unavailable) :=
    RequestPin.unavailable op pin rfl (by simp [sample,no]) (.inr (.inl ⟨i,rfl⟩))
  rw [checked ready check]
  simp only [commit,no]; rfl

-- If the old bearer is still current, even a long-lived cache hit is
-- disallowed. Scope loss persists a new pair while refusing a second send.
@[coder_level 3] theorem rotate (xs : List Action) (now : Nat) (p fresh : Pair) (scope : Option Bool)
    (hit : (step s (.outer before gap m)).2 = some (.dispatch (.plan i) (some k)))
    (active : (SplitLogin.run (step s (.outer before gap m)).1.world xs).store.active = some i)
    (saved : (SplitLogin.run (step s (.outer before gap m)).1.world xs).store.saved i = some (p,true))
    (current : k = p.access) :
    let t := (step s (.outer before gap m)).1
    let w := SplitLogin.run t.world xs
    let next := step t (.inner xs ⟨now,.rotated fresh scope⟩)
    next.1.world.store.saved i = some (fresh,scope.getD true) ∧
    (∀ j, j ≠ i → next.1.world.store.saved j = w.store.saved j) ∧
    next.1.world.store.active = w.store.active ∧ next.1.world.slot = w.slot ∧
    next.1.ticket = none ∧ next.1.gate = ⟨some (.plan i),decide (scope = some false)⟩ ∧
    next.2 = some (if scope = some false then .refuse .unavailable
      else .dispatch (.plan i) (some fresh.access)) := by
  intro t w next
  have eq := innerResult xs ⟨now,.rotated fresh scope⟩ hit
  obtain ⟨write,frame,act,out⟩ := rotation w.store i p fresh scope now (some k) active saved
    (.inl (congrArg some current))
  unfold next t; rw [eq]
  refine ⟨write,frame,act,rfl,rfl,?_⟩
  dsimp only at out ⊢
  rw [out]
  by_cases denied : scope = some false <;> simp [denied,RequestPin.resolve]

-- A different, still-fresh access for the same subject bypasses renewal,
-- even if the supplied fallback would have cleared the account.
@[coder_level 3] theorem newer (xs : List Action) (n : Mint) (p : Pair)
    (hit : (step s (.outer before gap m)).2 = some (.dispatch (.plan i) (some k)))
    (active : (SplitLogin.run (step s (.outer before gap m)).1.world xs).store.active = some i)
    (saved : (SplitLogin.run (step s (.outer before gap m)).1.world xs).store.saved i = some (p,true))
    (fresh : n.now + 300 < p.expires) (other : k ≠ p.access) :
    let t := (step s (.outer before gap m)).1
    let w := SplitLogin.run t.world xs
    step t (.inner xs n) = (⟨w,⟨some (.plan i),false⟩,none⟩,
      some (.dispatch (.plan i) (some p.access))) := by
  intro t w
  have ok := cached w.store i p ⟨n.now,some k,n.reply⟩ active saved fresh (by simpa using other)
  unfold t; rw [innerResult xs n hit,ok]; rfl

-- The inner proposal cannot inject a rejection into an initialized trace:
-- reconstruct both the actual preceding effect and the entire lock input.
@[coder_level 3] theorem innerOrigin (w : World) (es : List Call)
    (ready : prepare (walk {world := w} es) (.inner gap m) = some q) :
    ∃ pre a b n i k, es = pre ++ [.outer a b n] ∧
      (step (walk {world := w} pre) (.outer a b n)).2 = some (.dispatch (.plan i) (some k)) ∧
      let t := walk {world := w} es
      let live := SplitLogin.run t.world gap
      t.gate = ⟨some (.plan i),false⟩ ∧
      q = ⟨live,some i,⟨m.now,some k,m.reply⟩,false⟩ ∧
      mint t.gate.pin q = token live.store i ⟨m.now,some k,m.reply⟩ := by
  have op := prepared ready
  cases ticket : (walk {world := w} es).ticket with
  | none => simp [prepare,op,ticket] at ready
  | some p =>
    rcases p with ⟨i,k⟩
    obtain ⟨pre,a,b,n,eq,hit⟩ := provenance w es ticket
    have valid : Valid {world := w} := by simp [Valid]
    have gate := (reachable valid es i k ticket).1
    simp [prepare,op,ticket] at ready
    subst q
    exact ⟨pre,a,b,n,i,k,eq,hit,gate,rfl,by simp [mint,gate]⟩

-- Connect a real SplitLogin publication to the two transport cuts. Even
-- if the replacement lacks scope, the active pointer and pair are updated.
@[coder_level 3] theorem published (xs : List Action) (n : Mint) (id : Nat)
    (a : SplitLogin.Answer) (scope : Bool)
    (hit : (step s (.outer before gap m)).2 = some (.dispatch (.plan i) (some k)))
    (other : i ≠ a.subject)
    (write : (SplitLogin.step (SplitLogin.run (step s (.outer before gap m)).1.world xs)
      (.finish id a)).1 = .published scope) :
    let t := (step s (.outer before gap m)).1
    let w := SplitLogin.run t.world xs
    let path := xs ++ [.finish id a]
    let live := SplitLogin.run t.world path
    let stop : Session := ⟨live,⟨some (.plan i),true⟩,none⟩
    live.store.active = some a.subject ∧ live.store.saved a.subject = some (a.grant,scope) ∧
    live.store.saved i = w.store.saved i ∧
    step t (.inner path n) = (stop,some (.refuse .unavailable)) ∧
    step t (.outer path [] n) = (stop,some (.refuse (if scope then .changed else .missing))) := by
  intro t w path live stop
  have eq : live = (SplitLogin.step w (.finish id a)).2 := by
    simp [live,path,w,SplitLogin.run,List.foldl_append]
  obtain ⟨active,saved,frame,_,sel,_⟩ := SplitLogin.frame write
  have chosen : select live.store = (if scope then some a.subject else none) := by rw [eq]; exact sel
  have off : select live.store ≠ some i := by rw [chosen]; cases scope <;> simp [Ne.symm other]
  have lost := stale path n hit off
  dsimp only at lost
  rw [chosen] at lost
  refine ⟨by rw [eq]; exact active,by rw [eq]; exact saved,by rw [eq]; exact frame i other,lost.1,?_⟩
  cases scope <;> exact lost.2

namespace Controls
open SplitLogin.Controls (initial returning replacement)

-- An ordinary A login is already pending at first send. With 301 seconds
-- left the cached grant passes; a terminal exchange would have cleared it.
@[coder_level 3] def start : Session := {world := initial}
@[coder_level 2] def first : Call := .outer [.begin 7 false] [] ⟨100,.terminal⟩
@[coder_level 3] def sentA := (step start first).1
@[coder_level 1] def deny : Mint := ⟨100,.terminal⟩
@[coder_level 1] def refresh : Mint := ⟨100,.rotated ⟨12,13,900⟩ none⟩

-- Replacement alone: outer reselects B, inner still tries A. Replacing
-- after outer selection instead moves the refusal to the mint boundary.
@[coder_level 3] theorem changed :
    let w := SplitLogin.run sentA.world replacement
    let outer := step sentA (.outer replacement [] deny)
    let inner := step sentA (.inner replacement deny)
    (step start first).2 = some (.dispatch (.plan 1) (some 10)) ∧
    sentA.gate = ⟨some (.plan 1),false⟩ ∧ sentA.ticket = some (1,10) ∧
    select w.store = some 2 ∧ w.store.saved 1 = some (KeyHistory.Controls.first.grant,true) ∧
    outer = (⟨w,⟨some (.plan 1),true⟩,none⟩,some (.refuse .changed)) ∧
    inner = (outer.1,some (.refuse .unavailable)) ∧
    step sentA (.outer [] replacement deny) = inner ∧
    (step {world := w} (.outer [] [] deny)).2 = some (.dispatch (.plan 2) (some 20)) ∧
    (step sentA (.outer [.logout] [] deny)).2 = some (.refuse .missing) ∧
    (step sentA (.inner [.logout] deny)).2 = some (.refuse .unavailable) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- Same subject and fresh cache: omitting the rejected value would return
-- the original grant. A second inner proposal cannot consume another mint.
@[coder_level 3] theorem renewed :
    let again := step sentA (.outer [] [] refresh)
    let next := step sentA (.inner [] refresh)
    let peer : Action := .renew 1 ⟨100,some 10,refresh.reply⟩
    again.2 = some (.dispatch (.plan 1) (some 10)) ∧
    next.2 = some (.dispatch (.plan 1) (some 12)) ∧ next.1.gate = sentA.gate ∧
    next.1.world.store.saved 1 = some (⟨12,13,900⟩,true) ∧ next.1.ticket = none ∧
    step next.1 (.inner [] deny) = (next.1,none) ∧
    step sentA (.inner [peer] deny) = next ∧
    (step next.1 (.outer [] [] deny)).1.ticket = some (1,12) ∧
    (step start (.inner [] refresh)) = (start,none) := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- At the 300-second boundary the *outer* mint rotates. The inner failure
-- witnesses that the actual new bearer, not the old cached one, was rejected.
@[coder_level 3] theorem rotatedOuter :
    let firstDue := step start (.outer [] [] {refresh with now := 101})
    let failed := step firstDue.1 (.inner [] ⟨101,.terminal⟩)
    let dropped := step sentA (.inner [] ⟨100,.rotated ⟨14,15,750⟩ (some false)⟩)
    firstDue.2 = some (.dispatch (.plan 1) (some 12)) ∧ firstDue.1.ticket = some (1,12) ∧
    failed.2 = some (.refuse .unavailable) ∧ failed.1.world.store.saved 1 = none ∧
    dropped.2 = failed.2 ∧ dropped.1.world.store.saved 1 = some (⟨14,15,750⟩,false) ∧
    select dropped.1.world.store = none ∧ dropped.1.gate = ⟨some (.plan 1),true⟩ ∧
    (step sentA (.inner [] ⟨100,.transient⟩)).1.world.store = sentA.world.store := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- An older A attempt finishes after B replacement and B logout. Checking
-- only at the end admits the new A grant. Checking during the gap consumes
-- a refusal: restoring A afterwards cannot repair that same request.
@[coder_level 3] theorem notLease :
    let changes := replacement ++ [.logout]
    let finish : Action := .finish 7 returning
    let history := changes ++ [finish]
    let off := step sentA (.inner changes deny)
    let restored := {off.1 with world := SplitLogin.run off.1.world [finish]}
    let ok := step sentA (.inner history deny)
    let retry := Call.outer [] [] deny
    select (SplitLogin.run sentA.world replacement).store = some 2 ∧
    off.2 = some (.refuse .unavailable) ∧ select off.1.world.store = none ∧
    restored.world = ok.1.world ∧ restored.world.slot 7 = .spent ∧
    restored.world.store.saved 2 = none ∧ select restored.world.store = some 1 ∧
    ok.2 = some (.dispatch (.plan 1) (some 30)) ∧ ok.1.gate = sentA.gate ∧
    (step sentA (.outer history [] deny)).2 = ok.2 ∧
    restored.gate.pin = ok.1.gate.pin ∧ restored.gate.closed = true ∧
    step restored retry = (restored,none) ∧
    (step {restored with gate := ⟨restored.gate.pin,false⟩} retry).2 = ok.2 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end Controls
end Coder.System.PinRenew
