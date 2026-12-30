import Coder.System.PermissionJoin
import Coder.System.PermissionReplay

/-! Construct a synchronized execution, not just separate client and wire
runs. Here the cooperative peer reads an answer before the next callback.
This schedule is a witness, not an assumption of the general safety proof. -/
namespace Coder.System.PermissionJoin
open PermissionLoop (Route Packet)

@[coder_level 1] def localOnly : PermissionLoop.Event → Option Event
  | .prompt x => some (.prompt x)
  | .issue q => some (.issue q)
  | .report b => some (.report b)
  | .finish => some .finish
  | .interrupt => some .interrupt
  | .fault => some .fault
  | _ => none

@[coder_level 1] def serial : List PermissionLoop.Event → Bool
  | [] => true
  | .answer _ :: .receive :: es => serial es
  | e :: es => (localOnly e).isSome && serial es

@[coder_level 1] def idle (s : PermissionWire.State Packet) : Prop :=
  s.failed = false ∧ s.pending = [] ∧ s.writer = none ∧ s.pipe = []

@[coder_level 1] def observe (e : Event) := (clientEvent e).toList

@[coder_level 2] theorem silent {r : Route} {s t e a}
    (hit : PermissionLoop.next r s e = some t) (code : localOnly e = some a)
    (w : PermissionWire.State Packet) :
    Step r ⟨s,w⟩ a ⟨t,w⟩ ∧ observe a = [e] := by
  cases e <;> simp [localOnly] at code <;> subst a <;> exact ⟨⟨trivial,hit,rfl⟩,rfl⟩

@[coder_level 3] theorem lift {r : Route} {s t es} (ok : serial es = true)
    (run : PermissionLoop.run r s es = some t) (w : PermissionWire.State Packet) (ready : idle w) :
    ∃ w', Execution (system r) observe ⟨s,w⟩ es ⟨t,w'⟩ ∧ idle w' := by
  induction es using serial.induct generalizing s w with
  | case1 =>
    simp [PermissionLoop.run] at run; subst t
    exact ⟨w,.nil,ready⟩
  | case2 yes es ih =>
    cases h : s.pending with
    | none => simp [PermissionLoop.run,PermissionLoop.next,h] at run
    | some q =>
      let p := PermissionLoop.make r s q yes
      let f : Frame := ⟨w.sent.length,p⟩
      let u := {s with pending := none,queued := s.queued ++ [p]}
      have a : PermissionLoop.next r s (.answer yes) = some u := by simp [PermissionLoop.next,h,u,p]
      rw [PermissionLoop.run,a,Option.bind_some,PermissionLoop.run] at run
      cases b : PermissionLoop.next r u .receive with
      | none => simp [b] at run
      | some v =>
        rw [b,Option.bind_some] at run
        let x := PermissionWire.push w p
        let y := {x with pending := [],writer := some f}
        let z := {y with writer := none,written := y.written ++ [f],pipe := y.pipe ++ [f]}
        let last := {z with pipe := [],read := z.read ++ [f]}
        have aa : Step r ⟨s,w⟩ (.answer yes p true) ⟨u,x⟩ :=
          ⟨⟨q,h,rfl⟩,a,.enqueue _ ready.1 (by simp [ready.2.1])⟩
        have bb : Step r ⟨u,x⟩ (.take f) ⟨u,y⟩ :=
          ⟨trivial,rfl,.take ready.1 ready.2.2.1 (by simp [x,PermissionWire.push,ready.2.1,f])⟩
        have cc : Step r ⟨u,y⟩ (.write f) ⟨u,z⟩ := ⟨trivial,rfl,.write ready.1 rfl⟩
        have dd : Step r ⟨u,z⟩ (.read f) ⟨v,last⟩ :=
          ⟨trivial,b,.read (by change w.pipe ++ [f] = [f]; rw [ready.2.2.2]; rfl)⟩
        obtain ⟨w',tail,endOK⟩ := ih ok run last ⟨ready.1,rfl,rfl,rfl⟩
        have d := Execution.cons (m := system r) (observe := observe) (e := .read f) (s := ⟨u,z⟩) dd tail
        have c := Execution.cons (m := system r) (observe := observe) (e := .write f) (s := ⟨u,y⟩) cc d
        have b := Execution.cons (m := system r) (observe := observe) (e := .take f) (s := ⟨u,x⟩) bb c
        have a := Execution.cons (m := system r) (observe := observe) (e := .answer yes p true) (s := ⟨s,w⟩) aa b
        exact ⟨w',a,endOK⟩
  | case3 e es no ih =>
    rw [serial] at ok <;> try exact no
    obtain ⟨existsCode,suffixOK⟩ := Bool.and_eq_true _ _ |>.mp ok
    obtain ⟨a,code⟩ := Option.isSome_iff_exists.mp existsCode
    cases h : PermissionLoop.next r s e with
    | none => simp [PermissionLoop.run,h] at run
    | some u =>
      obtain ⟨w',tail,endOK⟩ := ih suffixOK (s := u) (by simpa [PermissionLoop.run,h] using run) w ready
      obtain ⟨edge,out⟩ := silent h code w
      have path := Execution.cons (m := system r) (observe := observe) (e := a) (s := ⟨s,w⟩) edge tail
      rw [out] at path
      exact ⟨w',path,endOK⟩

open PermissionReplay

@[coder_level 4] theorem witnessed (ts : List Turn) (schedule : ts = peer ∨ ts = interrupted) :
    let es := ts.flatMap script
    ∃ t, Execution (system route) observe ⟨PermissionLoop.initial route,{}⟩ es t ∧
      t.client.phase = .offline ∧ t.client.picker.native = route.native ∧
      t.wire.read.map PermissionWire.Frame.payload = t.client.read ∧
      t.client.read.length = (ts.map fun x => x.offers.length).sum ∧
      t.client.read ≠ [] ∧ (∀ x, PermissionLoop.next route t.client (.prompt x) = none) := by
  intro es
  have works : ∃ t, serial es = true ∧
      PermissionLoop.run route (PermissionLoop.initial route) es = some t ∧
      t.phase = .offline ∧ t.read.length = (ts.map fun x => x.offers.length).sum ∧ t.read ≠ [] := by
    rcases schedule with rfl|rfl <;> refine ⟨_,rfl,rfl,rfl,rfl,?_⟩ <;> intro no <;> contradiction
  obtain ⟨t,seq,h,off,n,nonempty⟩ := works
  obtain ⟨w,trace,_⟩ := lift seq h {} ⟨rfl,rfl,rfl,rfl⟩
  have valid := (safe route).reachable (trace.reachable (.start rfl))
  exact ⟨_,trace,off,valid.1.1,valid.2.2.2,n,nonempty,fun x => by simp [PermissionLoop.next,off]⟩

-- A late positive answer is possible before *consuming* a peer stop,
-- not after doing so. Under prepare the same callback cannot get a yes.
@[coder_level 4] theorem late :
    let q := (offer 6 true).question
    let live := PermissionLoop.initial route
    let dialog : List PermissionLoop.Event := [.prompt 4,.issue q,.report true]
    (∃ u, PermissionLoop.run route live dialog = some u ∧ u.phase = .reported true ∧
      PermissionLoop.next route u .finish = none ∧
      (PermissionLoop.make route u q true).decision = .selected .allow 61) ∧
    (∃ v, PermissionLoop.run route live [.issue q,.answer true,.receive] = some v ∧
      v.read.map Packet.decision = [.cancelled]) ∧
    PermissionLoop.run route live [.prompt 4,.report true,.finish,.issue q] = none := by
  exact ⟨⟨_,rfl,rfl,rfl,rfl⟩,⟨_,rfl,rfl⟩,rfl⟩

end Coder.System.PermissionJoin
