import Coder.System.ReceiptWriter

/-! A single, isolated, serialized recorder schedule. The directory has
one pre-existing file; the disabled observer has its own empty root. -/
namespace Coder.System.RecorderReplay
open ReceiptWriter

@[coder_level 0] def parent := "design::recorder_fidelity"
@[coder_level 0] def worker := "receipt-worker"
@[coder_level 1] def registry : Plan :=
  [line parent "sample", line worker "foreign",
    line parent "alias", line parent "prior", line parent "missingDir", line parent "bad1",
    line parent "", line "" "blank", "core " ++ parent ++ "  spaced"]

@[coder_level 0] def asciiPayload (s : String) : Bytes := s.toList.map (fun c => c.toNat.toUInt8)
@[coder_level 0] def a := asciiPayload "[[1,2],[34]]"
@[coder_level 0] def b := asciiPayload "[[9,8,7]]"
@[coder_level 0] def prior := asciiPayload "[[0]]\n"
@[coder_level 1] def initial : Dir := put empty "prior.json" ⟨⟨parent,prior,none⟩,true⟩

@[coder_level 1] structure Probe where
  thread : Nat
  name : String
  offered : Bytes := b
  missing : Bool := false

@[coder_level 1] def probes : List Probe :=
  [⟨0,"foreign.json",b,false⟩,⟨0,"unregistered.json",b,false⟩,⟨0,"sample",b,false⟩,
   ⟨0,"",b,false⟩,⟨0,".json",b,false⟩,⟨0,"bad1.json",b,false⟩,⟨0,"spaced.json",b,false⟩,
   ⟨2,"blank.json",b,false⟩,⟨0,"sample.json",a,false⟩,⟨0,"sample.json",b,false⟩,
   ⟨1,"sample.json",b,false⟩,⟨1,"foreign.json",b,false⟩,⟨3,"alias.json",b,false⟩,
   ⟨0,"prior.json",b,false⟩,⟨0,"missingDir.json",b,true⟩]

@[coder_level 1] def Probe.request (p : Probe) : Request :=
  {owner := match p.thread with | 1 => worker | 2 => "" | _ => parent,
   name := p.name, encoded := some p.offered, enabled := p.thread != 4,
   io := if p.missing then .createError else .ok}

@[coder_level 1] def targets := (probes.map Probe.name).eraseDups
@[coder_level 1] def present (d : Dir) := targets.filter fun n => (d n).isSome
@[coder_level 1] def content (d : Dir) (name : String) : Nat :=
  match d name with
  | none => 0
  | some s =>
    if !s.closed then 4 else
    let x := s.claim.payload
    if x == a then 1 else if x == b then 2 else if x == prior then 3 else 4

@[coder_level 1] def code : Verdict → Nat
  | .written => 0 | .invalid => 1 | .existsAlready => 2 | .createError => 3 | .disabled => 4
  | _ => 5

@[coder_level 2] def observe (i : Nat) (d : Dir) (p : Probe) : Dir × List Nat :=
  let r := p.request
  let out := write registry d r
  let t := out.dir
  let serialized := r.enabled && registered registry r.owner r.name
  let kept := (present d).all fun n => d n == t n
  let same := targets.all fun n => d n == t n
  (t,[i,p.thread,code out.verdict,serialized.toNat,(present d).length,(present t).length,
    content d p.name,content t p.name,content d "sample.json",content t "sample.json",
    kept.toNat,same.toNat])

@[coder_level 2] def replay (d : Dir) (i : Nat) : List Probe → List (List Nat)
  | [] => []
  | p :: ps => let result := observe i d p
               result.2 :: replay result.1 (i+1) ps

@[coder_level 2] def observations := replay initial 0 probes ++
  [(observe 15 empty ⟨4,"recorderFidelity.json",b,false⟩).2]

-- Caller identity is not an argument of the registration check. The
-- concrete different-thread, same-spelling control must remain admissible.
@[coder_level 2] theorem alias_name (d : Dir) (name : String) :
    write registry d (Probe.request ⟨3,name,b,false⟩) =
      write registry d (Probe.request ⟨0,name,b,false⟩) := rfl

@[coder_level 2] theorem witness :
    let sample := Probe.request ⟨0,"sample.json",a,false⟩
    let claimed := (step registry initial (.begin sample)).dir
    let retry := write registry claimed {sample with encoded := some b}
    let denied := write registry claimed {sample with owner := worker}
    let finished := finish retry.dir sample.name
    retry.verdict = .existsAlready ∧ denied.verdict = .invalid ∧
    finished.verdict = .written ∧ content finished.dir sample.name = 1 ∧
    content finished.dir "prior.json" = 3 ∧
    (write registry initial (Probe.request ⟨3,"alias.json",b,false⟩)).verdict = .written := by
  intro sample claimed retry denied finished
  repeat' apply And.intro
  all_goals decide

end Coder.System.RecorderReplay

@[coder_level 2] def Coder.recorderFidelity := Coder.System.RecorderReplay.observations
