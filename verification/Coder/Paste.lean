import Coder.System.Levels
import Coder.Manual

/- Counts refer to normalized text. Ignore trailing newlines only when
   measuring line breaks. Prefixes describe the start of the entire draft. -/
namespace Coder.Paste

def chars := 1500
def breaks := 20

def large (n b : Nat) := decide (n > chars ∨ b ≥ breaks)

theorem boundary (n b : Nat) :
    large n b = false ↔ n ≤ 1500 ∧ b + 1 ≤ 20 := by
  simp [large, chars, breaks]
  omega

inductive Prefix | bang | privateBang | slash | plain
  deriving BEq, DecidableEq

inductive Check | command | publicText | leading

def guardList := [Check.command, .publicText, .leading]

@[coder_level 1] def Check.test (p : Prefix) (leading : Bool) : Check → Bool
  | .command => p != .plain
  | .publicText => p != .privateBang
  | .leading => leading

def Check.rust : Check → String
  | .command => "text.starts_with(['!', '/'])"
  | .publicText => "!text.starts_with(\"!!\")"
  | .leading => "pastes.iter().any(|body| text.starts_with(body))"

@[coder_level 1] def literal (p : Prefix) (leading : Bool) := guardList.all (Check.test p leading)

def source :=
  "//! Distinguish a command prefix in a folded paste from an explicit command.\n\n" ++
  "// Rust guideline compliant 2026-08-12\n\n" ++
  "pub(super) fn large(text: &str) -> bool {\n" ++
  "    text.chars().count() > " ++ toString chars ++
  " || text.trim_end_matches('\\n').matches('\\n').count() >= " ++ toString breaks ++ "\n}\n\n" ++
  "pub(super) fn literal(text: &str, pastes: &[String]) -> bool {\n    " ++
  String.intercalate "\n        && " (guardList.map Check.rust) ++ "\n}\n"

@[coder_level 1] theorem literal_iff (p : Prefix) (leading : Bool) :
    literal p leading = true ↔ (p = .bang ∨ p = .slash) ∧ leading = true := by
  cases p <;> cases leading <;> decide

@[coder_level 1] structure Draft where
  kind : Prefix
  typed : Bool
  count : Nat
  lineBreaks : Nat

@[coder_level 1] def resolve (d : Draft) := literal d.kind (!d.typed && large d.count d.lineBreaks)

@[coder_level 1] def shell (d : Draft) := (d.kind == .bang || d.kind == .privateBang) && !resolve d

@[coder_level 1] def folded (d : Draft) (expanded : Bool) := resolve d && !expanded

@[coder_level 1] theorem explicit (p : Prefix) (n b : Nat) :
    resolve ⟨p,true,n,b⟩ = false := by cases p <;> rfl

@[coder_level 1] theorem folded_message (d : Draft) (expanded : Bool) (visible : folded d expanded = true) :
    resolve d = true ∧ shell d = false := by
  have h := (Bool.and_eq_true _ _ |>.mp visible).1
  simp [shell, h]

-- Journal recall restores a leading block for saved large messages. Live
-- history retains the original fold and any explicit command prefix.
@[coder_level 1] def replay (d : Draft) (saved : Bool) :=
  resolve { d with typed := d.typed && !saved }

@[coder_level 1] theorem replay_message (d : Draft) (saved : Bool) (h : resolve d = true) :
    replay d saved = true := by
  cases d with
  | mk p typed n b =>
    cases typed
    · exact h
    · rw [explicit] at h
      contradiction

@[coder_level 3] theorem private_local (n b : Nat) (typed : Bool) (a : Manual.Attempt)
    (mode : a.env .privateMode = true) :
    let d := Draft.mk .privateBang typed n b
    shell d = true ∧ resolve d = false ∧ Manual.deliver a = none := by
  refine ⟨rfl, rfl, ?_⟩
  cases h : Manual.deliver a with
  | none => rfl
  | some dest =>
    have bad := (Manual.delivered_only_if a dest h).2.2.2.1
    simp [mode] at bad

@[coder_level 1] def dispatch :=
  [Prefix.bang, .privateBang, .slash].zipIdx.flatMap fun (p,k) =>
    [(1500,0),(1501,0),(41,19),(43,20)].zipIdx.flatMap fun ((n,b),size) =>
      [false,true].flatMap fun typed =>
        [false,true].map fun expanded =>
          let d := Draft.mk p typed n b
          [k,size,typed.toNat,expanded.toNat,(folded d expanded).toNat,
           (shell d).toNat,(resolve d).toNat,(replay d false).toNat]

@[coder_level 3] def delivery :=
  let priv : Manual.Field → Bool := fun
    | .granted | .available | .privateMode => true
    | _ => false
  let secret := Draft.mk .privateBang false 1561 0
  let msg := Draft.mk .bang false 1526 0
  [false,true].map fun saved =>
    let shared := Manual.deliver ⟨priv,true,false⟩
    [saved.toNat,(replay msg saved).toNat,(shell msg).toNat,
     (shell secret && Manual.allows priv Manual.runGuard).toNat,shared.isSome.toNat]

-- With a single folded block, backward kill and forward delete at
-- opposite edges remove the entire block. Moving home changes only the cursor.
@[coder_level 1] structure Editor (α : Type) where
  draft : List α
  ring : List α

@[coder_level 1] def cut (e : Editor α) : Editor α := ⟨[],e.draft⟩
@[coder_level 1] def yank (e : Editor α) : Editor α := ⟨e.draft ++ e.ring,e.ring⟩

@[coder_level 1] theorem roundtrip (e : Editor α) :
    (cut e).draft = [] ∧ (yank (cut e)).draft = e.draft := by simp [cut,yank]

@[coder_level 1] def labels (ids : List Nat) : List Nat :=
  let rec loop (prev : Option Nat) (last : Nat) : List Nat → List Nat
    | [] => []
    | i :: rest =>
      let next := if prev == some i then last + 1 else 1
      next :: loop (some i) next rest
  loop none 0 ids

@[coder_level 1] theorem refresh (i j : Nat) (diff : i ≠ j) :
    labels [i,i,j] = [1,2,1] := by simp [labels,labels.loop,diff]

@[coder_level 1] def edits :=
  [1501,180].flatMap fun size =>
    let orig : Editor Nat := ⟨[size], []⟩
    let killed := cut orig
    let back := yank killed
    let deleted := cut back
    let done := yank deleted
    let sizes := [orig,killed,back,back,deleted,done,done].map (·.draft.sum)
    (labels [0,0,1]).map fun n => n :: sizes

end Coder.Paste
