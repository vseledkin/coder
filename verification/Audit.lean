import Coder
import Lean

open Lean in
def audit (names : List Name) : CoreM Unit := do
  for n in names do
    let axioms ← collectAxioms n
    IO.println s!"{n} depends on {axioms}"
    for a in axioms do
      unless [``propext, ``Quot.sound, ``Classical.choice].contains a do
        throwError "{n} depends on unexpected axiom {a}"

open Coder in
run_cmd Lean.Elab.Command.liftCoreM <| audit [
  ``Paste.boundary, ``Paste.literal_iff, ``Paste.explicit, ``Paste.folded_message,
  ``Paste.replay_message, ``Paste.private_local, ``Paste.roundtrip, ``Paste.refresh,
  ``Summary.preview_size, ``Summary.stable, ``Summary.full_preserves_suffix,
  ``Pricing.partition, ``Pricing.invalid, ``Pricing.valid_split, ``Pricing.conserves,
  ``Pricing.no_discount, ``Pricing.bad_counts, ``Pricing.flat_rate,
  ``Pricing.quote_survives, ``Pricing.capped_stop,
  ``Accounting.confirmed_iff, ``Accounting.rejected_field, ``Accounting.required_field,
  ``Accounting.roundtrip, ``Accounting.history_counts, ``Accounting.history_price,
  ``Accounting.quote_floor, ``Accounting.complete_iff, ``Accounting.priced_iff,
  ``Accounting.unknown_persists, ``Accounting.zero_visible, ``Accounting.independent,
  ``Accounting.unpriced_counts, ``Accounting.encoding_exact,
  ``ImageBoundary.continuation, ``ImageBoundary.whitespace, ``ImageBoundary.no_break,
  ``ImageBoundary.punctuation_inert, ``ImageBoundary.embedded, ``ImageBoundary.escaped_space,
  ``ImageBoundary.split, ``ImageBoundary.typed,
  ``Terminal.wait_valid, ``Terminal.bounded, ``Terminal.no_loss, ``Terminal.control_boundary,
  ``Terminal.report_isolation, ``Terminal.paste_isolation, ``Terminal.split, ``Terminal.original,
  ``Terminal.restore_only_owned,
  ``Playback.compatible, ``Playback.closes, ``Playback.rejected, ``Playback.latest,
  ``Playback.fold_equiv, ``Playback.fold_common, ``Playback.conflict_sticks,
  ``Playback.consumed, ``Playback.bounded, ``Playback.sound, ``Playback.conflict, ``Playback.missing,
  ``Framing.assemble, ``Framing.split, ``Framing.expiry,
  ``Framing.queued, ``Framing.invalid_reply, ``Framing.race, ``Framing.once,
  ``Pairs.slot_count, ``Pairs.conservation, ``Pairs.separated, ``Pairs.matched,
  ``Pairs.repeated, ``Pairs.idempotent, ``Pairs.no_launch, ``Pairs.reject_duplicate,
  ``Pairs.eligible_iff, ``Pairs.latest, ``Pairs.closed,
  ``Compaction.protected_fields, ``Compaction.tools_fixed, ``Compaction.summary_fields, ``Compaction.accumulation,
  ``Compaction.main_turn, ``Compaction.split_crossing,
  ``Compaction.counts, ``Compaction.batch_counts, ``Compaction.failed_stable,
  ``Compaction.blocked_tail, ``Compaction.preserve, ``Compaction.rejected_charge,
  ``Spending.priced, ``Spending.allowed_iff, ``Spending.stopped, ``Spending.safe_history,
  ``Spending.unpriced_stops, ``Spending.crossing,
  ``Followup.order, ``Followup.fresh_iff, ``Followup.group, ``Followup.stopped, ``Followup.cost_stop,
  ``Followup.fresh_budget, ``Followup.unfinished_budget, ``Followup.bounded,
  ``Transcript.ahead, ``Transcript.sorted, ``Transcript.shift_offset, ``Transcript.trim,
  ``Transcript.rollback, ``Transcript.commit, ``Transcript.partition, ``Transcript.reindex,
  ``Steering.frozen, ``Steering.can_withdraw, ``Steering.protected_output, ``Steering.batch_intact,
  ``Steering.preserves, ``Steering.history_valid, ``Steering.once,
  ``Steering.partition, ``Steering.no_loss, ``Steering.rollback,
  ``Steering.returned_in_order, ``Steering.latest, ``Steering.shell_preserved, ``Steering.other_drafts_preserved,
  ``Manual.authorization, ``Manual.sharing, ``Manual.delivered_only_if, ``Manual.private_history,
  ``Draft.no_clipboard, ``Draft.recall_stable, ``Draft.paths_in_order,
  ``Draft.first_free, ``Draft.nearest, ``Draft.bytes_exact, ``Draft.kilobytes,
  ``Draft.no_output, ``Draft.output_inert, ``Draft.restored_selection,
  ``Draft.queue_text_only, ``Draft.restore_exact, ``Draft.retries,
  ``Draft.row_isolated, ``Draft.navigation_preserves, ``Draft.return_to_draft,
  ``Switch.empty_stays, ``Switch.fork_inherits, ``Switch.branch_history, ``Switch.clean_start,
  ``Switch.selected_bound,
  ``Preferences.projection, ``Preferences.reopen, ``Preferences.override_survives_refresh,
  ``Preferences.choices_independent,
  ``Launch.newest, ``Launch.fresh_iff, ``Launch.terminal_scope, ``Launch.print_equivalent,
  ``Launch.picker_first,
  ``Binding.private_name, ``Binding.invalid_needs_reconnect, ``Binding.ownership_survives,
  ``Startup.preserves, ``Startup.valid_history, ``Startup.released,
  ``Startup.refresh, ``Startup.only_confirmed,
  ``Startup.busy_untouched, ``Startup.diagnostic_only, ``Startup.failed_attempts_preserve,
  ``Discovery.switch_invariant, ``Discovery.no_implicit_key, ``Discovery.native_header_scope,
  ``Design.preserves, ``Design.valid_history,
  ``Design.returns_ready, ``Design.failure_preserves_calls, ``Design.projection, ``Design.executions_agree,
  ``Effort.optimal, ``Effort.offered, ``Effort.preserved, ``Effort.positive, ``Effort.tie_up, ``Effort.nearest,
  ``Transport.step_safe, ``Transport.history_safe, ``Transport.no_reupgrade,
  ``Transport.recover, ``Agent.preserves, ``Agent.valid_history,
  ``Agent.incomplete_never_executes, ``Agent.terminal_stable,
  ``Journal.preserves, ``Journal.at_most_once, ``Journal.no_replay,
  ``Journal.permission_on_resume, ``Journal.completed_prefix, ``Journal.stale_ignored,
  ``Journal.legacy_counts, ``Journal.recovered_prefix, ``Journal.once, ``Journal.repeated_resume]
