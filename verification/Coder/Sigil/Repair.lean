import Coder.System.Levels
import Coder.Sigil.Loopback

/-! A transport rejection is not a completed provider reply. The fixture
starts with one completed tool turn. Count physical sends separately from
outer model-call journal entries and delivered usage receipts. -/
namespace Coder.SigilRepair

@[coder_level 0] inductive Fault | reasoning | image (status : Nat) | input | refusal | malformed
  deriving DecidableEq
@[coder_level 0] inductive Decision | resend | restore | strip | stop
  deriving DecidableEq

@[coder_level 1] structure World where
  encrypted : Bool := false
  retried : Bool := false
  edited : Bool := false
  image : Bool := false

@[coder_level 1] def choose (w : World) : Fault → Decision
  | .reasoning => if w.encrypted && !w.retried then .resend else .stop
  | .image status => if status == 400 && w.edited then .restore else if w.image then .strip else .stop
  | .input => if w.edited then .restore else .stop
  | .refusal | .malformed => .stop

@[coder_level 1] theorem once (w : World) : choose {w with retried := true} .reasoning = .stop := by
  simp [choose]

@[coder_level 1] theorem prefer_accepted (w : World) (edit : w.edited = true) :
    choose w (.image 400) = .restore := by simp [choose,edit]

@[coder_level 1] def delivered : Fault → Bool
  | .refusal | .malformed => true
  | _ => false

@[coder_level 1] theorem repair_unsettled (w : World) (f : Fault) (h : choose w f ≠ .stop) :
    delivered f = false := by cases f <;> simp_all [choose,delivered]

@[coder_level 1] def row (w : World) (f : Fault) (spare := true) (repeatFault := false) :=
  let action := choose w f
  let same := action == .resend
  let next := action == .restore || action == .strip
  let retry := same || (next && spare)
  let ok := retry && !repeatFault
  let exit := if ok then 0 else if next && !spare then 2 else if f == .refusal then 3 else 1
  [exit, 2 + retry.toNat, 1 + (delivered f).toNat + ok.toNat, 2 + (next && spare).toNat,
    same.toNat, (action == .restore).toNat, (action == .strip).toNat, (f == .refusal).toNat, 1]

@[coder_level 1] def cases :=
  let reasoning : World := {encrypted := true}
  let edited : World := {edited := true, image := true}
  [row reasoning .reasoning false, row reasoning .reasoning false true, row {} .reasoning,
   row edited (.image 400), row edited (.image 422), row edited .input,
   row edited (.image 400) false, row {} (.image 400), row {} .refusal, row {} .malformed]
end Coder.SigilRepair

@[coder_level 1] def Coder.sigilRepair := SigilRepair.cases
