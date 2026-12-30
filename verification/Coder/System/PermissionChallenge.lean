import Coder.System.PermissionPath

/-! Two legal one-question histories. The same selected option atom can
mean opposite things in different requests. A packet is a proof object,
not just the response fields serialized by the adapter. -/
namespace Coder.System.PermissionChallenge
open PermissionJoin PermissionChoice
open PermissionLoop (Packet Question)
open PermissionReplay (route)

-- Keep even the prompt ordinal and occurrence in this weak view (not
-- serialized response fields). Omit the request and dialog provenance.
@[coder_level 0] def weak (p : Packet) :=
  (p.occurrence,p.prompt,p.echo,match p.decision with
    | .cancelled => none
    | .selected _ id => some id)

@[coder_level 1] def ask (allow reject : Nat) : Question :=
  ⟨4,.valid route.session,⟨.valid 31,some [⟨.once .allow,.valid allow⟩,⟨.once .reject,.valid reject⟩]⟩⟩

@[coder_level 1] def initial : State := ⟨PermissionLoop.initial route,{}⟩
@[coder_level 1] def live : State :=
  ⟨{initial.client with phase := .live,picker := AgentPicker.send initial.client.picker 1},{}⟩
@[coder_level 1] def dialog (q : Question) : State :=
  ⟨{live.client with pending := some q},{}⟩
@[coder_level 1] def answer (q : Question) (yes : Bool) :=
  PermissionLoop.make route (dialog q).client q yes
@[coder_level 0] def frame (p : Packet) : Frame := ⟨0,p⟩
@[coder_level 1] def sent (p : Packet) : State :=
  ⟨{live.client with queued := [p]},PermissionWire.push {} p⟩
@[coder_level 1] def ready (p : Packet) : State :=
  ⟨(sent p).client,{sent := [frame p],written := [frame p],pipe := [frame p]}⟩
@[coder_level 1] def done (p : Packet) : State :=
  ⟨{live.client with read := [p]},{sent := [frame p],written := [frame p],read := [frame p]}⟩

@[coder_level 2] abbrev Trace := Execution (system route) (fun e => [e])

-- These paths use full joint labels, not just PermissionJoin.observe.
@[coder_level 3] theorem actual (q : Question) (yes : Bool) :
    let p := answer q yes
    let f := frame p
    Reachable (system route) (dialog q) ∧
    Step route (dialog q) (.answer yes p true) (sent p) ∧
    Trace initial [.prompt 1,.issue q,.answer yes p true,.take f,.write f] (ready p) ∧
    Step route (ready p) (.read f) (done p) := by
  intro p f
  let busy : State := ⟨(sent p).client,{sent := [f],writer := some f}⟩
  have start : Step route initial (.prompt 1) live := ⟨trivial,rfl,rfl⟩
  have issue : Step route live (.issue q) (dialog q) := ⟨trivial,rfl,rfl⟩
  have send : Step route (dialog q) (.answer yes p true) (sent p) :=
    ⟨⟨q,rfl,rfl⟩,rfl,PermissionWire.Step.enqueue _ rfl (by change 0 < 8; decide)⟩
  have take : Step route (sent p) (.take f) busy :=
    ⟨trivial,rfl,PermissionWire.Step.take (fs := []) rfl rfl rfl⟩
  have write : Step route busy (.write f) (ready p) := ⟨trivial,rfl,PermissionWire.Step.write rfl rfl⟩
  exact ⟨.next (.next (.start rfl) start) issue,send,
    .cons start (.cons issue (.cons send (.cons take (.cons write .nil)))),
    trivial,rfl,PermissionWire.Step.read (fs := []) rfl⟩

-- The attempted wrong answer has valid children and passes the stated
-- local checks, yet fails the joint effect contract and has no target.
@[coder_level 3] theorem supply {q : Question} {yes : Bool} {p : Packet}
    (auth : PermissionLoop.Authorized route p) (other : p ≠ answer q yes) :
    let e := Event.answer yes p true
    let s := dialog q
    let t : State := ⟨(sent (answer q yes)).client,(sent p).wire⟩
    Reachable (system route) s ∧ LocalChecks route s e ∧ ¬Allowed route s e ∧
    PermissionLoop.next route s.client (.answer yes) = some t.client ∧
    PermissionWire.Step s.wire (.enqueue p) t.wire ∧
    ¬ Supply route s e ∧ (∀ u, ¬Step route s e u) ∧ ¬Linked t := by
  intro e s t
  obtain ⟨reach,hit,_⟩ := actual q yes
  have permit := (safe route).dispatch reach hit
  have no : ¬ Supply route s e := by
    rintro ⟨j,eq,same⟩
    have h : q = j := Option.some.inj eq
    subst j; exact other same
  refine ⟨reach,⟨permit.1.1,⟨rfl,by change 0 < 8; decide⟩,auth⟩,fun h => no h.2,rfl,PermissionWire.Step.enqueue _ rfl
    (by change 0 < 8; decide),no,fun _ step => no step.1,?_⟩
  intro join
  have bad : [p] = [answer q yes] := join.1
  exact other (List.cons.inj bad).1

-- A natural weaker join still matches occurrences, prompts, RPC ids,
-- selected option ids, and the exact earlier read list.
@[coder_level 3] def Weak (s : State) :=
  s.wire.sent.map (fun f => weak f.payload) = (PermissionLoop.accepted s.client).map weak ∧
  s.wire.read.map PermissionWire.Frame.payload = s.client.read

@[coder_level 3] theorem torn {p q : Packet}
    (left : Reachable (system route) (ready p)) (right : Reachable (system route) (ready q))
    (agree : weak p = weak q) (diff : p ≠ q) :
    let s : State := ⟨(ready p).client,(ready q).wire⟩
    let t : State := ⟨(done p).client,(done q).wire⟩
    Reachable (PermissionLoop.system route) s.client ∧
    Reachable (PermissionWire.system Packet) s.wire ∧ Weak s ∧ ¬Linked s ∧
    ¬ Reachable (system route) s ∧ Step route s (.read (frame q)) t ∧
    ¬Allowed route s (.read (frame q)) ∧ ¬Weak t := by
  intro s t
  have no : ¬Linked s := by
    intro h
    have eq : [q] = [p] := h.1
    exact diff (List.cons.inj eq.symm).1
  refine ⟨(loop route).reachable left,(wire route).reachable right,
    ⟨congrArg (fun x => [x]) agree.symm,rfl⟩,no,fun h => no ((safe route).reachable h).2.2,
    ⟨trivial,rfl,PermissionWire.Step.read (fs := []) rfl⟩,?_,?_⟩
  · intro ok
    obtain ⟨_,_,_,head⟩ := ok.1.2.2
    exact diff (List.cons.inj head).1
  · intro h
    have eq : [q] = [p] := h.2
    exact diff (List.cons.inj eq.symm).1

-- A denial and an approval share even the selected option id. Their
-- normalized offer assignments, not the selected field, distinguish them.
@[coder_level 4] theorem opposite :
    let no := answer (ask 8 7) false
    let yes := answer (ask 7 8) true
    let cut : State := ⟨(ready no).client,(ready yes).wire⟩
    let forged := Event.answer false yes true
    no.decision = .selected .reject 7 ∧ yes.decision = .selected .allow 7 ∧
    weak no = weak yes ∧ no.occurrence = 0 ∧ no.echo = 4 ∧
    Reachable (system route) (ready no) ∧ Reachable (system route) (ready yes) ∧
    Reachable (system route) (dialog (ask 8 7)) ∧ LocalChecks route (dialog (ask 8 7)) forged ∧
    ¬Allowed route (dialog (ask 8 7)) forged ∧
    (∀ u, ¬Step route (dialog (ask 8 7)) forged u) ∧
    Weak cut ∧ ¬Reachable (system route) cut ∧
    (∃ t, Step route cut (.read (frame yes)) t) ∧ ¬Allowed route cut (.read (frame yes)) := by
  intro no yes cut forged
  have left := (actual (ask 8 7) false).2.2.1.reachable (.start rfl)
  have right := (actual (ask 7 8) true).2.2.1.reachable (.start rfl)
  have diff : no ≠ yes := by
    intro eq
    have bad : false = true := congrArg Packet.yes eq
    contradiction
  have auth : PermissionLoop.Authorized route yes := PermissionLoop.authentic ..
  obtain ⟨reach,localOK,refused,_,_,_,blocked,_⟩ := supply (q := ask 8 7) (yes := false) auth (Ne.symm diff)
  obtain ⟨_,_,looks,_,denied,read,wrong,_⟩ := torn left right rfl diff
  exact ⟨rfl,rfl,rfl,rfl,rfl,left,right,reach,localOK,refused,blocked,looks,denied,⟨_,read⟩,wrong⟩

-- Replay records option position, not the selected atom. Use two complete
-- serial runs, not arbitrary packets passed to the row encoder.
@[coder_level 1] def turn (q : Question) : PermissionReplay.Turn :=
  ⟨1,[⟨q,true⟩],.early⟩

@[coder_level 3] theorem observed (q : Question) :
    let es := PermissionReplay.script (turn q)
    ∃ t, Execution (system route) observe initial es t ∧ t.client.phase = .offline ∧
      t.wire.read.map PermissionWire.Frame.payload = [answer q true] := by
  intro es
  let c := {(done (answer q true)).client with phase := .offline}
  have client : PermissionLoop.run route initial.client es = some c := rfl
  have order : serial es = true := rfl
  obtain ⟨w,path,_⟩ := lift order client {} ⟨rfl,rfl,rfl,rfl⟩
  have link := ((safe route).reachable (path.reachable (.start rfl))).2.2
  exact ⟨_,path,rfl,link.2⟩

@[coder_level 4] theorem collision :
    let a := ask 7 8
    let b := ask 17 8
    let rows := fun q => PermissionReplay.predict 1 [turn q]
    rows a = rows b ∧ (rows a).length = 1 ∧
    ∃ x y, Execution (system route) observe initial (PermissionReplay.script (turn a)) x ∧
      Execution (system route) observe initial (PermissionReplay.script (turn b)) y ∧
      (x.wire.read.map PermissionWire.Frame.payload).map Packet.decision = [.selected .allow 7] ∧
      (y.wire.read.map PermissionWire.Frame.payload).map Packet.decision = [.selected .allow 17] := by
  intro a b rows
  obtain ⟨x,left,_,l⟩ := observed a
  obtain ⟨y,right,_,r⟩ := observed b
  exact ⟨rfl,rfl,x,y,left,right,by rw [l]; rfl,by rw [r]; rfl⟩

-- The general machine is not restricted to the serial witness. A full
-- frame already emitted can be read after both interrupt and output loss.
@[coder_level 3] theorem offline :
    let q := ask 7 8
    let p := answer q true
    let f := frame p
    ∃ s t, Reachable (system route) s ∧ s.client.phase = .offline ∧ s.wire.failed = true ∧
      s.client.queued = [p] ∧ p.decision = .selected .allow 7 ∧
      Allowed route s (.read f) ∧ Step route s (.read f) t ∧ t.client.phase = .offline ∧
      t.client.read = [p] ∧ t.wire.read = [f] := by
  intro q p f
  let a := ready p
  let b := {a with client := {a.client with phase := .offline}}
  let s := {b with wire := {b.wire with failed := true}}
  let t : State := ⟨{(done p).client with phase := .offline},{(done p).wire with failed := true}⟩
  have reach : Reachable (system route) a := (actual q true).2.2.1.reachable (.start rfl)
  have stop : Step route a .interrupt b := ⟨trivial,rfl,rfl⟩
  have loss : Step route b .fail s := ⟨trivial,rfl,PermissionWire.Step.fail rfl⟩
  have late : Step route s (.read f) t := ⟨trivial,rfl,PermissionWire.Step.read (fs := []) rfl⟩
  have src := Reachable.next (.next reach stop) loss
  exact ⟨s,t,src,rfl,rfl,rfl,rfl,(safe route).dispatch src late,late,rfl,rfl,rfl⟩

-- No change even to the question here. Retain the affirmative packet
-- but flip the dialog bit on the joint event, testing only Supply.
@[coder_level 4] theorem flip :
    let q := ask 7 8
    let yes := answer q true
    let e := Event.answer false yes true
    Reachable (system route) (dialog q) ∧ yes.question = q ∧
    (answer q false).decision = .selected .reject 8 ∧ yes.decision = .selected .allow 7 ∧
    LocalChecks route (dialog q) e ∧ ¬Allowed route (dialog q) e ∧ ¬Supply route (dialog q) e ∧
    ∀ t, ¬Step route (dialog q) e t := by
  intro q yes e
  have diff : yes ≠ answer q false := fun eq => Bool.false_ne_true (congrArg Packet.yes eq.symm)
  obtain ⟨reach,ok,refused,_,_,no,off,_⟩ := supply (q := q) (yes := false)
    (PermissionLoop.authentic route (dialog q).client q true) diff
  exact ⟨reach,rfl,rfl,rfl,ok,refused,no,off⟩

@[coder_level 4] theorem nonempty :
    (PermissionReplay.predict 1 PermissionReplay.peer).length = 6 ∧
    (PermissionReplay.predict 2 PermissionReplay.interrupted).length = 1 ∧
    ∀ row ∈ Coder.permissionReceipt, row.length = 16 := by
  exact ⟨rfl,rfl,by decide⟩

end Coder.System.PermissionChallenge
