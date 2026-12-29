import Coder.System.Levels
/- Separate requests for conversation turns from commands before opening
   the home directory. A standalone runner has two spellings for JSON. -/
namespace Coder.Invocation

@[coder_level 0] inductive Entry | chat | command | runner (localJson : Bool)
  deriving DecidableEq

@[coder_level 0] inductive Flag | continueHere | resume | fork | worktree | base | noBash | switchProvider
  deriving DecidableEq

@[coder_level 0] def selectors := [Flag.continueHere, .resume, .fork, .worktree, .base, .noBash, .switchProvider]

structure Input where
  entry : Entry
  print : Bool
  globalJson : Bool
  flags : List Flag := []

def conflict (i : Input) : Bool :=
  i.entry != .chat && (i.print || selectors.any i.flags.contains)

def resultLine (i : Input) : Bool :=
  match i.entry with
  | .runner localJson => i.globalJson || localJson
  | _ => i.globalJson && i.print

def dispatch (i : Input) (home : α) (apply : α → α) :=
  if conflict i then (home, 2, resultLine i) else (apply home, 0, false)

@[coder_level 0] theorem selectors_complete (f : Flag) : f ∈ selectors := by cases f <;> decide

theorem session_conflict (i : Input) (cmd : i.entry ≠ .chat)
    (flag : Flag) (h : flag ∈ i.flags) : conflict i = true := by
  have included : selectors.any i.flags.contains = true :=
    List.any_eq_true.mpr ⟨flag, selectors_complete flag, by simpa using h⟩
  simp [conflict, cmd, included]

theorem no_interference (i : Input) (cmd : i.entry ≠ .chat)
    (task : i.print = true ∨ ∃ f, f ∈ i.flags) (home : α) (act : α → α) :
    dispatch i home act = (home, 2, resultLine i) := by
  rcases task with h | ⟨f, h⟩
  · simp [dispatch, conflict, cmd, h]
  · simp [dispatch, session_conflict i cmd f h]

theorem chat_unblocked (print json : Bool) (flags : List Flag) :
    conflict ⟨.chat, print, json, flags⟩ = false := by simp [conflict]

theorem runner_order (a b print : Bool) (flags : List Flag) :
    resultLine ⟨.runner a, print, b, flags⟩ =
    resultLine ⟨.runner b, print, a, flags⟩ := by simp [resultLine, Bool.or_comm]

@[coder_level 0] def attempts : List Input := [
  ⟨.command, true, true, []⟩, ⟨.command, true, false, []⟩, ⟨.command, true, true, []⟩,
  ⟨.command, false, false, [.resume]⟩, ⟨.command, false, false, [.continueHere]⟩,
  ⟨.command, false, false, [.fork]⟩, ⟨.command, false, false, [.worktree]⟩,
  ⟨.runner false, true, true, []⟩, ⟨.runner true, false, false, [.continueHere]⟩,
  ⟨.command, false, false, [.base]⟩, ⟨.command, false, false, [.noBash]⟩,
  ⟨.command, false, false, [.switchProvider]⟩]

def runs : List (List Nat) := attempts.zipIdx.map fun (i, n) =>
  let (unchanged, status, line) := dispatch i true (fun _ => false)
  [n, status, unchanged.toNat, line.toNat]

@[coder_level 0] def Flag.rust : Flag → String
  | .continueHere => "cli.cont"
  | .resume => "cli.resume.is_some()"
  | .fork => "cli.fork"
  | .worktree => "cli.worktree.is_some()"
  | .base => "cli.base.is_some()"
  | .noBash => "cli.no_bash"
  | .switchProvider => "cli.switch_provider"

@[coder_level 0] def source := r#"//! Keep task selection separate from subcommands before opening the user's home.

// Rust guideline compliant 2026-08-12

use super::{Action, Cli};

pub(super) struct Decision {
    pub conflict: bool,
    pub json_task: bool,
}

pub(super) fn decide(cli: &Cli) -> Decision {
    let print = cli.prompt.is_some();
    let session = "# ++ String.intercalate "\n        || " (selectors.map Flag.rust) ++ r#";
    let command = cli.command.is_some();
    let task = match &cli.command {
        Some(Action::RunSession { json, .. }) => Some(*json),
        _ => None,
    };
    Decision {
        conflict: command && (print || session),
        json_task: (cli.json && (print || task.is_some())) || task == Some(true),
    }
}
"#

end Coder.Invocation
