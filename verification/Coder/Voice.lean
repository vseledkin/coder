import Coder.System.Levels
/- Voice dictation in the composer (`/voice`, src/terminal/voice.rs).
   A double tap of Space starts a recording and the next double tap stops
   it. A third tap inside the next window toggles mute instead of resolving
   the pair. The draft in State includes provisional spaces on screen;
   these are not edits or part of undo history. Ordinary editing stays active
   through the final decode. The trigger model places the cursor at the end
   of a space-separated draft; Live models edits around a revisable span.
   Times are milliseconds. -/
namespace Coder.Voice

/-- The checksum-pinned Whisper model has an exact size even before the
    first progress event or if a mirror omits Content-Length. -/
@[coder_level 0] def modelBytes : Nat := 574041195

@[coder_level 0] def downloadSize (reported : Nat) : Nat := if reported = 0 then modelBytes else reported

@[coder_level 0] def percent (done reported : Nat) : Nat :=
  let total := downloadSize reported
  min done total * 100 / total

@[coder_level 0] theorem pinned_size_fallback (done : Nat) : percent done 0 = percent done modelBytes := by
  rfl

@[coder_level 0] theorem partial_below_complete (done reported : Nat) (h : done < downloadSize reported) :
    percent done reported < 100 := by
  have pos : 0 < downloadSize reported := by omega
  simp only [percent, Nat.min_eq_left (Nat.le_of_lt h)]
  exact (Nat.div_lt_iff_lt_mul pos).mpr (by omega)

@[coder_level 0] theorem complete_at_total (done reported : Nat) (h : downloadSize reported ≤ done) :
    percent done reported = 100 := by
  have pos : 0 < downloadSize reported := by
    unfold downloadSize modelBytes
    split <;> omega
  simp [percent, Nat.min_eq_right h, Nat.mul_div_cancel_left _ pos]

/-- Only a mismatch on the managed file warrants a repair offer. A read error
    or decoder failure does not establish a mismatch. -/
@[coder_level 1] def offerRepair (managed mismatch : Bool) : Bool := managed && mismatch

@[coder_level 1] def startRepair (managed mismatch consent : Bool) : Bool :=
  offerRepair managed mismatch && consent

@[coder_level 1] theorem repair_requires_consent (managed mismatch consent : Bool) :
    startRepair managed mismatch consent = true ↔
      managed = true ∧ mismatch = true ∧ consent = true := by
  simp [startRepair, offerRepair, and_assoc]

/-- A verified download discards the downloader queue. The terminal
    is enabled without opening a recognition connection. -/
@[coder_level 0] inductive HelperEvent | progress | downloaded | ready | exited

@[coder_level 0] inductive HelperPhase | downloading | loading | ready | off
  deriving DecidableEq

@[coder_level 1] def pollHelper (phase : HelperPhase) (queue : List HelperEvent) : HelperPhase :=
  match queue with
  | [] => phase
  | .exited :: _ => .off
  | .downloaded :: _ => .ready
  | .ready :: rest => pollHelper .ready rest
  | .progress :: rest => pollHelper phase rest

theorem downloader_exit_isolated (rest : List HelperEvent) :
    let nextPhase := pollHelper .downloading (.downloaded :: .exited :: rest)
    nextPhase = .ready ∧ pollHelper nextPhase [.ready] = .ready ∧
    pollHelper nextPhase [.ready, .exited] = .off := by
  exact ⟨rfl, rfl, rfl⟩

/-- The composer recognizes the complete stop command by words, before
    deciding whether to submit a message or queue it behind a busy turn. -/
@[coder_level 1] def routeOff (words : List String) (busy : Bool) : List Nat :=
  let stop := words == ["/voice", "off"]
  [busy, stop, !stop && !busy, !stop && busy].map Bool.toNat

@[coder_level 1] theorem off_never_sends_or_queues (busy : Bool) :
    routeOff ["/voice", "off"] busy = [busy.toNat, 1, 0, 0] := by
  cases busy <;> rfl

/-- A hint belongs to the display, not the draft or the cursor calculation. -/
@[coder_level 1] def optionHint (draft : String) (cursor : Nat) (eligible : Bool) : String :=
  if eligible && draft == "/voice " && cursor == draft.length then "[on, off, mute, unmute]" else ""

@[coder_level 1] theorem option_hint_only_after_space (draft : String) (cursor : Nat) (eligible : Bool) :
    optionHint draft cursor eligible ≠ "" ↔ eligible = true ∧ draft = "/voice " ∧ cursor = draft.length := by
  simp [optionHint, and_assoc]

namespace Control

/-- Opening the input requires both a live request and confirmation from the service. -/
@[coder_level 1] def capture (pending confirmed busy : Bool) := pending && confirmed && !busy

@[coder_level 1] theorem no_delayed_start (pending confirmed busy : Bool)
    (h : pending = false ∨ busy = true) : capture pending confirmed busy = false := by
  rcases h with h | h <;> simp [capture, h]

@[coder_level 0] inductive Mode | off | ready | muted | recording | finishing
  deriving DecidableEq

@[coder_level 0] inductive Command | disable | mute | unmute

@[coder_level 1] def applyCommand (mode : Mode) (cmd : Command) : Mode :=
  match cmd, mode with
  | .disable, _ | _, .off => .off
  | .mute, _ => .muted
  | .unmute, .muted => .ready
  | .unmute, other => other

@[coder_level 1] def trigger : Mode → Mode
  | .ready => .recording
  | other => other

/-- A live session label, independent of the saved preference and the optional
    key hint. Recording and finishing replace the normal footer. -/
@[coder_level 0] def status : Mode → String
  | .off => "off"
  | .ready => "on"
  | .muted => "muted"
  | .recording | .finishing => ""

@[coder_level 1] theorem status_follows_commands :
    status (applyCommand .ready .mute) = "muted" ∧
    status (applyCommand .muted .unmute) = "on" ∧
    status (applyCommand .muted .disable) = "off" := by decide

@[coder_level 1] theorem mute_preserves_helper (m : Mode) :
    (applyCommand m .mute = .off ↔ m = .off) ∧ applyCommand m .mute ≠ .recording := by
  cases m <;> decide

theorem muted_blocks_start : trigger (applyCommand .ready .mute) = .muted ∧
    trigger (applyCommand .muted .unmute) = .recording := by decide

/-- Only an open dictation owns a late final. -/
@[coder_level 1] def acceptsFinal (mode : Mode) := mode == .recording || mode == .finishing

@[coder_level 1] theorem stop_blocks_late_finals (m : Mode) :
    acceptsFinal (applyCommand m .disable) = false ∧ acceptsFinal (applyCommand m .mute) = false := by
  cases m <;> decide

end Control


/-- Given an installed Whisper model, no legacy setting can disable the
    isolation requirement or inject a spelling prompt into Start. -/
@[coder_level 0] def frontend (installed : Bool) (_legacy : Option Bool) : List Nat :=
  [installed, installed, false].map Bool.toNat

@[coder_level 0] theorem isolation_required (legacy : Option Bool) :
    frontend false legacy = [0, 0, 0] := rfl

@[coder_level 0] theorem isolation_never_bypassed (legacy : Option Bool) :
    frontend true legacy = [1, 1, 0] := rfl

/-- An auto-detection pass encodes window zero. Reuse only for that window,
    in this call, with unmodified context and no intervening callbacks. -/
@[coder_level 1] def encoderPasses (auto compatible : Bool) (windows : List Nat) : List Nat :=
  match auto, compatible, windows with
  | true, true, 0 :: tail => 0 :: tail
  | true, _, ws => 0 :: ws
  | false, _, ws => ws

@[coder_level 1] theorem one_encode_per_window (tail : List Nat) :
    encoderPasses true true (0 :: tail) = 0 :: tail := rfl

@[coder_level 1] theorem explicit_language_no_reuse (compatible : Bool) (windows : List Nat) :
    encoderPasses false compatible windows = windows := by cases compatible <;> rfl

@[coder_level 1] theorem incompatible_window_encodes_again (windows : List Nat) :
    encoderPasses true false windows = 0 :: windows := rfl

@[coder_level 1] theorem offset_never_reuses_detection (n : Nat) (tail : List Nat) :
    encoderPasses true true ((n + 1) :: tail) = 0 :: (n + 1) :: tail := rfl

@[coder_level 0] inductive Phase | ready | recording | finishing
  deriving DecidableEq

/-- Cursor frame code and hardware visibility, observed at the terminal.
    0 = native, 1 = microphone, 2 = reserved blank, 3 = monochrome, 4 = spinner. -/
@[coder_level 1] def cursorFrame (phase : Phase) (editing emoji : Bool) (ms : Nat) : List Nat :=
  let dark := ms / 500 % 2 = 1
  match phase with
  | .ready => [0, 1]
  | .recording | .finishing =>
    if editing then [0, if dark then 0 else 1]
    else if phase = .finishing then [4, 0]
    else [if dark then 2 else if emoji then 1 else 3, 0]

@[coder_level 1] theorem manual_cursor (phase : Phase) (emoji : Bool) :
    cursorFrame phase true emoji 0 = [0, 1] := by cases phase <;> rfl

@[coder_level 1] theorem manual_blink (phase : Phase) (active : phase ≠ .ready) (emoji : Bool) (ms : Nat) :
    cursorFrame phase true emoji (ms + 500) ≠ cursorFrame phase true emoji ms := by
  cases phase <;> simp_all [cursorFrame] <;> split <;> split <;> omega

/-- Each complete window contains exactly 2,000 isolated 16 kHz samples. -/
@[coder_level 0] def meterReports (samples : Nat) := samples / 2000

@[coder_level 0] theorem eight_levels_per_second (samples : Nat) :
    meterReports (samples + 16000) = meterReports samples + 8 := by
  unfold meterReports
  omega

@[coder_level 1] theorem blink_hides_native_cursor (emoji : Bool) (ms : Nat) :
    (cursorFrame .recording false emoji ms).getLast? = some 0 := by
  simp [cursorFrame]

@[coder_level 1] theorem half_second_blink (ms : Nat) :
    cursorFrame .recording false true (ms + 500) ≠ cursorFrame .recording false true ms := by
  simp [cursorFrame]
  split <;> split <;> omega

/-- Work on whole recognized words, not substrings or the typed draft. The
    tokenizer supplies word boundaries and Unicode normalization; also fold
    ASCII here for the mixed-case submit fixtures. -/
@[coder_level 0] def command (phrase words : List String) : Bool :=
  let fold := fun (w : String) => w.toList.map Char.toLower
  (words.take phrase.length).map fold == phrase.map fold

/-- Single nonempty binding for the submit-only workflow. -/
@[coder_level 1] def cut (phrase : List String) : List String → Option (List String)
  | [] => none
  | w :: ws => if command phrase (w :: ws) then some [] else (cut phrase ws).map (w :: ·)

@[coder_level 1] theorem first_command (phrase before after : List String) (valid : phrase ≠ [])
    (first : ∀ i < before.length, command phrase ((before ++ phrase).drop i) = false) :
    cut phrase ((before ++ phrase) ++ after) = some before := by
  induction before with
  | nil =>
    have hit : command phrase (phrase ++ after) = true := by simp [command]
    cases phrase with
    | nil => contradiction
    | cons w ws => simp only [List.nil_append, List.cons_append] at hit ⊢; rw [cut, hit]; rfl
  | cons w ws ih =>
    have miss := first 0 (by simp)
    rw [List.drop_zero] at miss
    have bound : phrase.length ≤ (w :: ws ++ phrase).length := by simp; omega
    have skip : command phrase ((w :: ws ++ phrase) ++ after) = false := by
      unfold command
      rw [List.take_append_of_le_length bound]
      exact miss
    have rest := ih fun i h => first (i+1) (by simpa using h)
    simp only [List.cons_append] at skip ⊢
    rw [cut, skip, rest]
    rfl

@[coder_level 1] theorem incomplete_not_command (phrase words : List String) (short : words.length < phrase.length) :
    cut phrase words = none := by
  induction words with
  | nil => rfl
  | cons w ws ih =>
    have miss : command phrase (w :: ws) = false := by
      simp only [command, beq_eq_false_iff_ne]
      intro h
      have lengths := congrArg List.length h
      simp only [List.length_map, List.length_take] at lengths
      omega
    rw [cut, miss, ih (by simp at short; omega)]
    rfl

/- Only configured values supply counts. Incomplete or unconfigured phrases
   remain ordinary speech on final decode. -/
namespace Edit

@[coder_level 1] inductive Op
  | words (text : List String)
  | delete (count : Nat)
  | off
  | review
  | cancel
  | send
  deriving DecidableEq

@[coder_level 0] inductive Status | recording | disabled | submitted | reviewing | cancelled
  deriving DecidableEq

@[coder_level 1] structure Snapshot where
  speech : List String := []
  status : Status := .recording
  deriving DecidableEq

/-- Replay from the last committed speech, never from the previous preview. -/
@[coder_level 1] def run (speech : List String) : List Op → Snapshot
  | [] => {speech}
  | .words ws :: rest => run (speech ++ ws) rest
  | .delete n :: rest => run (speech.take (speech.length - n)) rest
  | .review :: _ => ⟨speech, .reviewing⟩
  | .cancel :: _ => ⟨[], .cancelled⟩
  | .off :: _ => ⟨speech, .disabled⟩
  | .send :: _ => ⟨speech, .submitted⟩

/-- The editor adds the protected draft only after spoken operations. -/
@[coder_level 0] def draft (typed : List String) (s : Snapshot) := typed ++ s.speech

@[coder_level 1] def deliver (s : Snapshot) := s.status == .submitted && !s.speech.isEmpty

@[coder_level 1] theorem delete_exact (typed left right : List String) :
    let s := run (left ++ right) [.delete right.length]
    draft typed s = typed ++ left ∧ s.status = .recording ∧ deliver s = false := by
  simp [run, draft, deliver]

@[coder_level 1] theorem delete_saturates (typed spoken : List String) (n : Nat) (h : spoken.length ≤ n) :
    draft typed (run spoken [.delete n]) = typed := by
  simp [draft, run, Nat.sub_eq_zero_of_le h]

@[coder_level 1] theorem delete_chain (ws : List String) (m n : Nat) (rest : List Op) :
    run ws (.delete m :: .delete n :: rest) = run ws (.delete (m+n) :: rest) := by
  simp only [run, List.length_take, List.take_take]
  congr 2
  omega

@[coder_level 1] theorem off_keeps_draft (typed ws : List String) (rest : List Op) :
    let s := run ws (.off :: rest)
    s.status = .disabled ∧ draft typed s = typed ++ ws ∧ deliver s = false := by
  simp [run, draft, deliver]

@[coder_level 1] theorem submit_first (ws : List String) (rest : List Op) :
    run ws (.send :: rest) = ⟨ws, .submitted⟩ := rfl

theorem empty_after_deletion (ws : List String) (rest : List Op) :
    deliver (run ws (.delete ws.length :: .send :: rest)) = false := by
  simp [run, deliver]

@[coder_level 1] theorem review_keeps_draft (typed ws : List String) (rest : List Op) :
    let s := run ws (.review :: rest)
    s.status = .reviewing ∧ draft typed s = typed ++ ws ∧ deliver s = false := by
  simp [run, draft, deliver]

@[coder_level 1] theorem cancel_keeps_manual_only (typed ws : List String) (rest : List Op) :
    let s := run ws (.cancel :: rest)
    s.status = .cancelled ∧ draft typed s = typed ∧ deliver s = false := by
  simp [run, draft, deliver]

/-- Validated phrase/action pairs, with distinct nonempty normalized keys. -/
@[coder_level 0] abbrev Bindings := List (List String × Op)

/-- `none` denotes an absent file. An existing file with no map is `some []`. -/
@[coder_level 0] def seedFile (starter : Bindings) (file : Option Bindings) := file.getD starter

@[coder_level 0] theorem existing_never_reseeded (starter saved : Bindings) :
    seedFile starter (some saved) = saved := rfl

/-- Independent linear search for the longest full phrase at this position. -/
@[coder_level 1] def select (bindings : Bindings) (ws : List String) : Option (Nat × Op) :=
  bindings.foldl (fun best entry =>
    let n := entry.1.length
    if n > (best.map Prod.fst).getD 0 && entry.1 == ws.take n then some (n, entry.2)
    else best) none

@[coder_level 1] theorem removed_is_literal (starter : Bindings) (ws : List String) :
    select (seedFile starter (some [])) ws = none := rfl

@[coder_level 1] theorem configured_alias (phrase tail : List String) (action : Op) (valid : phrase ≠ []) :
    select [(phrase, action)] (phrase ++ tail) = some (phrase.length, action) := by
  have pos : 0 < phrase.length := List.length_pos_iff.mpr valid
  simp [select, pos]

@[coder_level 1] theorem longest_phrase (a b : Op) :
    select [(["send"], a), (["send", "later"], b)] ["send", "later"] = some (2,b) ∧
    select [(["send", "later"], b), (["send"], a)] ["send", "later"] = some (2,b) := by
  exact ⟨rfl, rfl⟩

/-- Decode only the raw word stream. Consuming a binding never scans rendered text. -/
@[coder_level 1] def decode (bindings : Bindings) : Nat → List String → List Op
  | 0, _ | _, [] => []
  | fuel+1, w :: ws => match select bindings (w :: ws) with
    | none => .words [w] :: decode bindings fuel ws
    | some (n, op) => op :: decode bindings fuel (ws.drop (n-1))

end Edit

@[coder_level 1] structure State where
  phase : Phase := .ready
  draft : List Char := []
  /-- Time of the first tap and the draft length right after it. -/
  tap : Option (Nat × Nat) := none
  pair : Option Nat := none
  muted : Bool := false
  sent : List (List Char) := []
  submit : Bool := true
  window : Nat := 300

@[coder_level 1] inductive Event
  | space (t : Nat)
  | tick (t : Nat)
  /-- Any other key that types a character in the composer. -/
  | key (c : Char)
  | escape
  /-- The helper's final text for the open dictation. -/
  | final (text : List Char)
  /-- The speech prefix before a recognized submit command. -/
  | spoken (text : List Char)

/-- A second tap pairs with the first only where the first left the cursor. -/
@[coder_level 1] def paired (s : State) (t : Nat) : Bool :=
  match s.tap with
  | some (first, len) => first ≤ t && t ≤ first + s.window && len == s.draft.length &&
      s.draft.getLast? == some ' '
  | none => false

/-- The draft with dictated text appended, separated by one space. -/
@[coder_level 0] def join (draft text : List Char) : List Char :=
  match draft.getLast? with
  | some c => if c == ' ' then draft ++ text else draft ++ ' ' :: text
  | none => text

@[coder_level 1] def finish (s : State) (text : List Char) (explicitSend := false) : State :=
  if text = [] then {s with phase := .ready, tap := none, pair := none}
  else if explicitSend || s.submit then
    {s with phase := .ready, tap := none, pair := none, draft := [], sent := s.sent ++ [join s.draft text]}
  else {s with phase := .ready, tap := none, pair := none, draft := join s.draft text}

/-- Only a resolved double tap changes recording state. -/
@[coder_level 1] def resolvePair (s : State) : State :=
  if s.pair.isSome && !s.muted then
    {s with pair := none, phase := match s.phase with
      | .ready => .recording
      | _ => .finishing}
  else {s with pair := none}

@[coder_level 1] def expire (s : State) (t : Nat) : State :=
  match s.pair with
  | some second => if second + s.window < t then resolvePair s else s
  | none => s

@[coder_level 0] def literalPair (s : State) := s.muted || s.phase == .finishing

@[coder_level 1] def space (s : State) (t : Nat) : State :=
  let s := expire s t
  if s.pair.isSome then
    {s with phase := .ready, muted := !s.muted, pair := none,
            draft := if literalPair s then s.draft.dropLast.dropLast else s.draft}
  else if paired s t then
    {s with tap := none, pair := some t,
            draft := if literalPair s then s.draft ++ [' '] else s.draft.dropLast}
  else {s with draft := s.draft ++ [' '], tap := some (t, s.draft.length + 1)}

/-- Final events here are delivered by the renderer after the gesture resolves. -/
@[coder_level 1] def step (s : State) : Event → State
  | .space t => space s t
  | .tick t => expire s t
  | .key c => {resolvePair s with draft := s.draft ++ [c], tap := none}
  | .escape => {s with phase := .ready, tap := none, pair := none}
  | .final text =>
    match s.phase with
    | .ready => s
    | _ => finish s text
  | .spoken text =>
    match s.phase with
    | .ready => s
    | _ => finish s text true

/-- A spoken submit bypasses insert-only mode once, never persistently. -/
theorem spoken_sends_once (s : State) (text : List Char) (active : s.phase ≠ .ready)
    (nonempty : text ≠ []) :
    let next := step s (.spoken text)
    next.sent = s.sent ++ [join s.draft text] ∧ next.draft = [] ∧ next.submit = s.submit ∧
      next.phase = .ready ∧ step next (.spoken text) = next := by
  cases hp : s.phase <;> simp_all [step, finish]

@[coder_level 1] theorem empty_spoken_keeps_draft (s : State) :
    (step s (.spoken [])).sent = s.sent ∧ (step s (.spoken [])).draft = s.draft := by
  cases hp : s.phase <;> simp [step, finish, hp]

@[coder_level 1] theorem cancel_blocks_spoken (s : State) (text : List Char) :
    step (step s .escape) (.spoken text) = step s .escape := by
  rfl

@[coder_level 1] theorem single_space_types (s : State) (t : Nat) (h : s.phase = .ready)
    (idle : s.tap = none) (noPair : s.pair = none) :
    (step s (.space t)).draft = s.draft ++ [' '] ∧ (step s (.space t)).phase = .ready := by
  simp [step, space, expire, noPair, paired, idle, h]

theorem double_tap_starts_and_keeps_draft (d : List Char) (t₁ t₂ : Nat)
    (h₁ : t₁ ≤ t₂) (h₂ : t₂ ≤ t₁ + 300) :
    let s := step (step {draft := d} (.space t₁)) (.space t₂)
    s.phase = .ready ∧ (expire s (t₂ + 301)).phase = .recording ∧ s.draft = d := by
  simp [step, space, expire, paired, literalPair, resolvePair, h₁, h₂]

theorem slow_taps_type_two_spaces (d : List Char) (t₁ t₂ : Nat) (slow : t₁ + 300 < t₂) :
    let s := step (step {draft := d} (.space t₁)) (.space t₂)
    s.phase = .ready ∧ s.draft = d ++ [' ', ' '] := by
  have : ¬ t₂ ≤ t₁ + 300 := Nat.not_le.mpr slow
  simp [step, space, expire, paired, this]

@[coder_level 1] theorem editing_keeps_phase (s : State) (c : Char) :
    (step s (.key c)).draft = s.draft ++ [c] ∧ (step s (.key c)).phase = (resolvePair s).phase ∧
      (step s (.key c)).sent = s.sent ∧ (step s (.key c)).tap = none := by
  simp [step, resolvePair]; split <;> rfl

@[coder_level 1] theorem open_single_space_types (s : State) (t : Nat) (idle : s.tap = none) (noPair : s.pair = none) :
    (step s (.space t)).draft = s.draft ++ [' '] ∧ (step s (.space t)).phase = s.phase := by
  simp [step, space, expire, paired, noPair, idle]

theorem double_tap_finishes_and_keeps_edits (d : List Char) (t₁ t₂ : Nat)
    (h₁ : t₁ ≤ t₂) (h₂ : t₂ ≤ t₁ + 300) :
    let s := step (step {draft := d, phase := .recording} (.space t₁)) (.space t₂)
    s.phase = .recording ∧ (expire s (t₂ + 301)).phase = .finishing ∧ s.draft = d ∧ s.sent = [] := by
  simp [step, space, expire, paired, literalPair, resolvePair, h₁, h₂]

theorem triple_tap_preserves_draft (d : List Char) (p : Phase) (m : Bool) (t₁ t₂ t₃ w : Nat)
    (h₁ : t₁ ≤ t₂) (h₂ : t₂ ≤ t₁ + w) (h₃ : t₃ ≤ t₂ + w) :
    let s := space (space (space {draft := d, phase := p, muted := m, window := w} t₁) t₂) t₃
    s.phase = .ready ∧ s.muted = !m ∧ s.draft = d ∧ s.sent = [] := by
  cases m <;> cases p <;> simp [space, expire, paired, literalPair, h₁, h₂, Nat.not_lt.mpr h₃]

/-- Pending spaces belong to the visible suffix only. A transcription can
    update the text under them without saving them in an undo snapshot. -/
@[coder_level 1] def editedDraft (s : State) : List Char :=
  if s.tap.isSome then s.draft.dropLast
  else if s.pair.isSome && literalPair s then s.draft.dropLast.dropLast
  else s.draft

theorem gesture_prefix_is_not_an_edit (d : List Char) (p : Phase) (m : Bool)
    (t₁ t₂ : Nat) (h₁ : t₁ ≤ t₂) (h₂ : t₂ ≤ t₁ + 300) :
    let a := space {draft := d, phase := p, muted := m} t₁
    let b := space a t₂
    editedDraft a = d ∧ editedDraft b = d := by
  cases p <;> cases m <;> simp [editedDraft, space, expire, paired, literalPair, h₁, h₂]

/-- Only the live span may change. Both sides belong to the editor. -/
@[coder_level 1] structure Live where
  left : List Char
  speech : List Char
  right : List Char := []

@[coder_level 0] def Live.render (v : Live) := v.left ++ v.speech ++ v.right

@[coder_level 0] def Live.revise (v : Live) (speech : List Char) := {v with speech}

@[coder_level 0] theorem revision_preserves_edits (v : Live) (first last : List Char) :
    ((v.revise first).revise last).render = v.left ++ last ++ v.right := rfl

@[coder_level 1] theorem cancel_keeps_draft (s : State) (h : s.phase ≠ .ready) :
    (step s .escape).draft = s.draft ∧ (step s .escape).phase = .ready ∧
      (step s .escape).sent = s.sent := by
  cases hp : s.phase <;> simp_all [step]

@[coder_level 1] theorem stale_final_ignored (s : State) (text : List Char) (h : s.phase = .ready) :
    step s (.final text) = s := by
  simp [step, h]

@[coder_level 1] theorem final_sends_once (s : State) (text : List Char)
    (h : s.phase ≠ .ready) (some : text ≠ []) (send : s.submit = true) :
    (step s (.final text)).sent = s.sent ++ [join s.draft text] ∧
      (step s (.final text)).draft = [] ∧ (step s (.final text)).phase = .ready := by
  cases hp : s.phase <;> simp_all [step, finish]

@[coder_level 1] theorem insert_only_keeps_text (s : State) (text : List Char)
    (h : s.phase ≠ .ready) (send : s.submit = false) :
    (step s (.final text)).sent = s.sent ∧
      (step s (.final text)).draft = (if text = [] then s.draft else join s.draft text) := by
  cases hp : s.phase <;> by_cases e : text = [] <;> simp_all [step, finish]

@[coder_level 0] theorem join_separates (d text : List Char) (c : Char) (h : c ≠ ' ') :
    join (d ++ [c]) text = d ++ [c, ' '] ++ text := by
  simp [join, h]

-- The cases exercised by src/terminal/voice.rs tests, as receipts.
def typed (es : List Event) (s : State := {}) : String × List String :=
  let r := es.foldl step s
  (String.ofList r.draft, r.sent.map String.ofList)

def runs : List (String × List String) :=
  [ typed ("fix".toList.map .key ++ [.space 0, .space 50, .key 'x', .space 900, .space 950,
      .final "привет мир".toList])
  , typed [.key 'a', .space 0, .space 350]
  , typed [.key 'q', .space 0, .space 10, .escape]
  , typed [.space 0, .space 10, .tick 311, .final "привет мир".toList] {submit := false} ]

theorem composer_runs : runs =
    [("", ["fixx привет мир"]), ("a  ", []), ("q", []), ("привет мир", [])] := by
  decide +kernel

end Coder.Voice

/-- Compare with the displayed text in the Rust terminal, not the raw helper events. -/
@[coder_level 0] def Coder.voiceProgress : List (List Nat) :=
  let maxCount := 18446744073709551615
  let size := Voice.modelBytes
  [(0, 0), (8000000, 0), (287020598, 0), (size - 1, 0), (size, 0), (287020598, size),
   (2, 3), (101, 100), (maxCount, maxCount)].map fun (done, reported) =>
    [done, reported, Voice.percent done reported]

/-- Observe the repair button and the actual downloader start independently. -/
@[coder_level 1] def Coder.voiceRepair : List (List Nat) :=
  [false, true].flatMap fun managed => [false, true].flatMap fun mismatch =>
    [false, true].map fun consent =>
      [managed, mismatch, consent, Voice.offerRepair managed mismatch,
       Voice.startRepair managed mismatch consent].map Bool.toNat

/-- Replay typed, space-prefixed and pasted controls, a literal command and prose. -/
@[coder_level 1] def Coder.voiceOff : List (List Nat) :=
  [false, true].flatMap fun busy =>
    ["/voice off", " /voice off", "\t/voice   off \n", " /quit", "explain /voice off"].map fun text =>
      let words := (text.toList.splitOnP Char.isWhitespace).filter (· != [])
      Voice.routeOff (words.map String.ofList) busy

/-- Compare helper argv and the actual first JSON command on its stdin. -/
@[coder_level 0] def Coder.voiceFrontend : List (List Nat) :=
  [false, true].flatMap fun installed =>
    [none, some false, some true].map (Voice.frontend installed)

/-- Keystrokes before the first partial, correction of a word, editing either
    side while decoding, and the draft and send buffers after the final. -/
def Coder.voiceEdits : List (List Nat) :=
  [false, true].flatMap fun submit =>
    let started := ("fix".toList.map Voice.Event.key ++ [Voice.Event.space 0, Voice.Event.space 50, Voice.Event.key 'x']).foldl
      Voice.step {}
    let corrected := Voice.join started.draft.dropLast ("café".toList.dropLast ++ ['é'])
    let v : Voice.Live := {left := corrected, speech := " test".toList}
    let edited := {v with left := 'F' :: v.left.drop 1, right := " متن".toList}
    let result := (edited.revise " tests".toList).render
    let final := Voice.finish {phase := .finishing, submit := submit} result
    [started.draft, v.render, final.draft, final.sent.flatten].map (·.map Char.toNat)

/-- Ready, five blink boundaries, fallback, typing, cancellation, stopping,
    paste during final decoding and return to the editor. -/
@[coder_level 1] def Coder.voiceCursor : List (List Nat) :=
  let frame := Voice.cursorFrame
  [frame .ready false true 0] ++
  [0, 499, 500, 999, 1000].map (frame .recording false true) ++
  [frame .recording false false 0] ++
  [0, 499, 500, 999, 1000].map (frame .recording true false) ++
  [frame .ready false false 0, frame .finishing false false 0, frame .finishing true false 0,
   frame .finishing true false 500, frame .ready false false 0]

/-- Independent tokenization of the replay cases: single spaces, punctuation
    on command words, and literal spelling on retained words. The Rust scanner
    handles Unicode segmentation; the proof above begins at word boundaries. -/
def Coder.voiceSubmit : List (List Nat) :=
  [("Fix GO, go! Go. ignore go go go", "", Voice.Phase.recording, false),
   ("Проверь код. Go go GO!", "note", .finishing, true),
   ("go go go ignore", "private", .recording, true),
   ("Keep Go go go", "", .ready, true),
   ("go go", "", .recording, false),
   ("cargo go go", "", .recording, false),
   ("test go go going", "go go go", .recording, false)].flatMap fun (speech, draft, phase, submit) =>
    let raw := speech.toList.splitOnP Char.isWhitespace
    let words := raw.map fun w => String.ofList (w.filter (fun c => ![',', '!', '.'].contains c))
    let kept := Voice.cut ["go", "go", "go"] words
    let text := List.intercalate [' '] (raw.take (kept.getD words).length)
    let event := if kept.isSome then Voice.Event.spoken text else .final text
    let s := Voice.step (Voice.step {phase, submit, draft := draft.toList} event) event
    [kept.isSome.toNat, s.sent.length] :: [text, s.draft, s.sent.flatten].map (·.map Char.toNat)

/-- Compare actual edited drafts, recording state and outbound messages. The
    count cases enter the model at the command boundary; aliases enter as words. -/
def Coder.voiceCommands : List (List Nat) :=
  open Voice.Edit in
  let aliases := [["turn", "off", "voice", "mode"], ["switch", "voice", "mode", "off"],
    ["switch", "off", "voice", "mode"], ["disable", "voice", "mode"], ["voice", "mode", "off"],
    ["turn", "voice", "off"], ["turn", "off", "voice"], ["turn", "voice", "mode", "on"]]
  let bindings := (aliases.take 7).map fun phrase => (phrase, Op.off)
  let cases : List (List Op) :=
    [[.words ["red", "blue", "green"], .delete 2], [.words ["old"], .delete 8],
     [.words ["red", "blue"], .delete 1, .words ["green"], .send, .off],
     [.words ["red", "blue"], .delete 1, .words ["green"], .off, .send]] ++
    aliases.map (fun ws => .words ["red"] :: decode bindings ws.length ws) ++
    [[.words ["red", "delete", "last", "0", "words"]]]
  cases.flatMap fun ops =>
    let s := run [] ops
    let text := (List.intercalate [' '] ((draft ["typed"] s).map String.toList)).map Char.toNat
    [[(s.status == .disabled).toNat, (s.status == .recording).toNat, (deliver s).toNat],
      if deliver s then [] else text, if deliver s then text else []]

/-- A first write, existing empty files, deletion of the starter key, two
    rebindings, and a replacement alias, each followed by a preference save. -/
def Coder.voiceBindings : List (List Nat) :=
  open Voice.Edit in
  let trigger := ["go", "go", "go"]
  let alias := ["отправляй"]
  let files : List (Option Bindings) := [none, some [], some [], some [],
    some [(trigger, .review)], some [(trigger, .cancel)], some [(alias, .send)]]
  files.flatMap fun file =>
    let starter := [(trigger, Op.send)]
    let saved := seedFile starter (some (seedFile starter file))
    [trigger, alias].flatMap fun ws =>
      let s := run ["red"] (decode saved ws.length ws)
      let text := (List.intercalate [' '] ((draft ["typed"] s).map String.toList)).map Char.toNat
      [[(s.status == .recording).toNat, (deliver s).toNat],
        if deliver s then [] else text, if deliver s then text else []]

/-- Visible cursor column, uniform dim style and the displayed suffix. -/
@[coder_level 1] def Coder.voiceOptions : List (List Nat) :=
  ["/voice", "/voice ", "/voice m"].flatMap fun draft =>
    [[2 + draft.length, 1], (Voice.optionHint draft draft.length true).toList.map Char.toNat]

/-- Rendered state word and matching theme ink, in dark and light themes. -/
@[coder_level 1] def Coder.voiceStatus : List (List Nat) :=
  open Voice.Control in
  let afterMute := applyCommand .ready .mute
  let states := [Mode.off, .ready, afterMute, applyCommand afterMute .unmute]
  (states ++ states).map fun m => 1 :: (status m).toList.map Char.toNat

def Coder.voiceMute : List (List Nat) :=
  open Voice.Control in
  [false, true].flatMap fun ctrl =>
    [applyCommand .ready .mute, applyCommand .muted .unmute].map fun mode =>
      let next := trigger mode
      [(next == .muted).toNat, (next == .recording).toNat,
        if !ctrl && next == .muted then 2 else 0]

@[coder_level 1] def Coder.voiceControls : List (List Nat) :=
  open Voice.Control in
  [Mode.recording, Mode.finishing].flatMap fun phase =>
    [Command.disable, Command.mute].map fun cmd =>
      let next := applyCommand phase cmd
      let send := acceptsFinal next
      [next == .off, next == .muted, next != .off, !send, send].map Bool.toNat

/-- Observe the ambiguous prefix, then either a timeout or a third space
    followed by a stale submit. A muted double tap remains literal. -/
def Coder.voiceSpaces : List (List Nat) :=
  open Voice in
  let row := fun (s : State) =>
    [(s.phase == .recording).toNat, (s.phase == .finishing).toNat, s.muted.toNat,
      s.pair.isSome.toNat, s.draft.length, s.sent.length]
  let modes : List (Phase × Bool) := [(.ready,false), (.recording,false), (.finishing,false), (.ready,true)]
  modes.flatMap fun (phase, muted) =>
    let a := space {phase, muted, draft := ['x']} 0
    let b := space a 100
    [row a, row b, row (expire b 401), row a, row b,
     row (step (space b 400) (.spoken "late".toList))]

/-- First tap, first partial at the cursor, double-stop or triple-mute,
    then Undo. Both original spaces belong to the user. -/
def Coder.voiceSpaceDraft : List (List Nat) :=
  open Voice in
  let left := "лево ".toList
  let right := " право".toList
  let a := space {phase := .recording, draft := left} 0
  let prior := editedDraft a
  let revised := prior ++ "текст".toList
  let b := space {a with draft := revised ++ [' '], tap := some (0, revised.length + 1)} 100
  [expire b 401, space b 200].flatMap fun s =>
    [editedDraft s ++ right, prior ++ right].map (·.map Char.toNat)
