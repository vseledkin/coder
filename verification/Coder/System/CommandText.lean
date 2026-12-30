import Coder.System.AuthorityStep
import Coder.Paste
import Coder.Sigil.TerminalAgent

/-! Input handling on an already admitted, unlocked full-screen terminal.
Only the user submits editor drafts. A short pasted slash command may open a
menu; that is not an affirmative pick. Other sources are data even with the
same command text. A structured model tool call is a separate boundary. -/
namespace Coder.System.CommandText
open Authority SigilTerminalAgent
open SigilHosts (Mode)

@[coder_level 1] inductive Destination where
  | data | prompt | picker
  | manual (hidden : Bool)
  deriving DecidableEq

-- A slash prefix here denotes the tools command unless folded as text.
@[coder_level 2] def route (o : Origin) (d : Paste.Draft) : Destination :=
  if o = .terminal ∨ o = .paste then
    if Paste.resolve d then .prompt
    else if Paste.shell d then .manual (d.kind == .privateBang)
    else if d.kind = .slash then .picker else .prompt
  else .data

@[coder_level 2] def handle (t : Trace) (c : BashGrants.Chat) (o : Origin) (d : Paste.Draft) (id : Nat) : Trace :=
  match route o d with
  | .manual hidden => t.shell c.active hidden id
  | _ => t

@[coder_level 1] inductive Event where
  | text (o : Origin) (draft : Paste.Draft) (id : Nat)
  | pick (o : Origin) (on : Bool)

@[coder_level 2] structure State where
  chat : BashGrants.Chat
  t : Trace
  menu : Bool := false

@[coder_level 3] def step (m : Mode) (s : State) : Event → State
  | .text o d id => {s with t := handle s.t s.chat o d id,menu := decide (route o d = .picker)}
  | .pick o on => if s.menu && o == .terminal then
      ⟨tools m s.t.key s.chat on,s.t,false⟩ else s

@[coder_level 2] theorem passive (o : Origin) (d : Paste.Draft) (t : Trace) (c : BashGrants.Chat)
    (id : Nat) (remote : o ≠ .terminal) (notDraft : o ≠ .paste) :
    route o d = .data ∧ handle t c o d id = t := by simp [route,remote,notDraft,handle]

@[coder_level 3] theorem activation (m : Mode) (s : State) (e : Event) (off : s.chat.active = false) :
    (step m s e).chat.active = true ↔ s.menu = true ∧ e = .pick .terminal true := by
  cases e with
  | text => simp [step,off]
  | pick o on =>
    cases b : s.menu <;> cases o <;> cases on <;> simp [step,b,off,(menu_change ..).1]

@[coder_level 3] theorem consent (m : Mode) (s : State) (es : List Event)
    (off : s.chat.active = false) (yes : (es.foldl (step m) s).chat.active = true) :
    ∃ pre post, es = pre ++ .pick .terminal true :: post ∧
      (pre.foldl (step m) s).menu = true ∧ (pre.foldl (step m) s).chat.active = false := by
  induction es generalizing s with
  | nil => simp [off] at yes
  | cons e es ih =>
    cases on : (step m s e).chat.active with
    | true =>
      obtain ⟨menu,rfl⟩ := (activation m s e off).mp on
      exact ⟨[],es,rfl,menu,off⟩
    | false =>
      obtain ⟨pre,post,rfl,openMenu,old⟩ := ih _ on yes
      exact ⟨e::pre,post,rfl,openMenu,old⟩

@[coder_level 3] theorem dispatch (m : Mode) (s : State) (o : Origin) (d : Paste.Draft) (id : Nat)
    (effect : (step m s (.text o d id)).t.effects ≠ s.t.effects) :
    (o = .terminal ∨ o = .paste) ∧ Paste.resolve d = false ∧
    Paste.shell d = true ∧ s.chat.active = true ∧
    (step m s (.text o d id)).chat = s.chat := by
  simp only [step,handle,route] at effect
  split at effect
  · rename_i hidden eq
    have guard : (o = .terminal ∨ o = .paste) ∧ Paste.resolve d = false ∧ Paste.shell d = true := by
      split at eq <;> try contradiction
      split at eq <;> try contradiction
      split at eq
      · exact ⟨by assumption,Bool.eq_false_iff.mpr (by assumption),by assumption⟩
      · split at eq <;> contradiction
    cases yes : s.chat.active with
    | true => exact ⟨guard.1,guard.2.1,guard.2.2,rfl,rfl⟩
    | false => rw [yes] at effect; exact (effect rfl).elim
  · exact (effect rfl).elim

end Coder.System.CommandText
