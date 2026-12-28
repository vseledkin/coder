import Coder
import Lean

open Lean in
private def checkTrust (n : Name) (report : Bool) : CoreM Unit := do
  let axioms ← collectAxioms n
  if report then IO.println s!"{n} depends on {axioms}"
  for a in axioms do
    unless [``propext, ``Quot.sound, ``Classical.choice].contains a do
      throwError "{n} depends on unexpected axiom {a}"

open Lean in
def audit (names : List Name) : CoreM Unit := do
  for n in names do checkTrust n true

-- A curated list pins the names we depend on. Independently audit every
-- imported model theorem, including private helpers and generated lemmas.
-- Both gates run from verification/, including replay from an evidence dir.
open Lean in
set_option maxHeartbeats 5000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  for file in ← ("Coder" : System.FilePath).walkDir do
    if file.extension == some "lean" then
      let name := (file.withExtension "").components.foldl Name.str Name.anonymous
      unless (env.getModuleIdx? name).isSome do
        throwError "Model not imported by Coder: {name}"
  let mut count := 0
  let mut modules := 0
  for name in env.header.moduleNames, data in env.header.moduleData do
    if (`Coder).isPrefixOf name then
      modules := modules + 1
      for info in data.constants do
        if let .thmInfo t := info then
          count := count + 1
          checkTrust t.name false
        if let .axiomInfo ax := info then
          throwError "Unexpected model axiom {ax.name} in {name}"
  IO.println s!"Audited {count} theorem declarations in {modules} imported model modules."

-- Every imported model and inventoried Rust module has exactly one primary
-- domain. This is ownership, not a claim of functional refinement.
open Lean Coder.System.Hierarchy in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let actual := env.header.moduleNames.toList.filter fun n => (`Coder).isPrefixOf n && n != `Coder
  let inventory ← readInventory
  let expected := modelOwners.map Prod.fst
  let roots := rustOwners.map Prod.fst
  for keys in [expected,roots,domains.map (·.name),inventory.map Prod.fst] do
    unless keys.eraseDups.length == keys.length do
      throwError "Duplicate ownership in the system hierarchy"
  for n in actual do
    unless expected.contains n.toString do throwError "Model without system domain: {n}"
  for n in expected do
    unless actual.any (·.toString == n) do throwError "Stale model in system hierarchy: {n}"
  for (file,_) in inventory do
    unless roots.contains (root file) do throwError "Rust file without system domain: {file}"
  for r in roots do
    unless inventory.any (fun (file,_) => root file == r) do throwError "Stale Rust root: {r}"
  let declarations := inventory.foldl (fun n row => n + row.2.length) 0
  IO.println s!"System inventory: {domains.length} domains, {inventory.length} Rust files, {declarations} declarations."

namespace SourceCheck
open Lean Elab Tactic Meta

private theorem combine (a b : String) (xs ys : List Char)
    (ha : String.ofList xs = a) (hb : String.ofList ys = b) :
    String.ofList (xs ++ ys) = a ++ b := by
  rw [String.ofList_append, ha, hb]

-- Return a character list xs and a proof of String.ofList xs = e. Stop
-- before each append encodes the entire prefix as a UTF-8 byte array.
private partial def build (e : Expr) : MetaM (Expr × Expr) := do
  let v ← withCanUnfoldPred (fun _ ci =>
    pure (ci.name != ``String.append && ci.name != ``String.ofList)) (whnf e)
  if v.isAppOfArity ``String.append 2 then
    let a := v.appFn!.appArg!
    let b := v.appArg!
    let (xs, ha) ← build a
    let (ys, hb) ← build b
    let cs := mkApp3 (mkConst ``List.append [.zero]) (mkConst ``Char) xs ys
    return (cs, mkApp6 (mkConst ``combine) a b xs ys ha hb)
  if let some s := getStringValue? v then
    return (toExpr s.toList, ← mkEqRefl v)
  if v.isAppOfArity ``String.ofList 1 then
    return (v.appArg!, ← mkEqRefl v)
  throwError "unsupported source expression: {v.getAppFn}"

elab "check_source" : tactic => withMainContext do
  let goal ← getMainGoal
  let some (_, lhs, rhs) := (← goal.getType).eq? | throwError "expected source equality"
  let some s := getStringValue? lhs | throwError "expected source literal"
  let (cs, pf) ← build rhs
  -- Fail early on a mismatch. The kernel still checks pf against the
  -- original equality: a string literal reduces to String.ofList.
  unless ← isDefEq (toExpr s.toList) cs do throwError "source mismatch for {rhs}"
  goal.assign pf
  replaceMainGoal []

end SourceCheck

open Coder in
run_cmd Lean.Elab.Command.liftCoreM <| audit [
  ``System.Levels.whole_requires_explicit, ``System.Documentation.human_required,
  ``System.Documentation.screen_required, ``System.Documentation.every_feature,
  ``System.Safe.reachable, ``System.Safe.dispatch, ``System.Projection.reachable,
  ``System.Refinement.reachable, ``System.Refinement.dispatch, ``System.Refinement.visible,
  ``System.Refinement.trace, ``System.Refinement.compose,
  ``System.Delivery.past, ``System.Delivery.available, ``System.Delivery.from_post,
  ``System.Delivery.authorized_of_signal, ``System.Delivery.protocol_safe, ``System.Delivery.refines,
  ``System.Delivery.bounds, ``System.Delivery.ordered, ``System.Delivery.send_authorized,
  ``System.Turns.callback, ``System.Turns.admitted, ``System.Turns.history,
  ``System.Turns.denied, ``System.Turns.enabled, ``System.Turns.replay,
  ``System.Turns.split, ``System.Turns.fresh_finish, ``System.Turns.witnesses, ``System.Turns.reminder,
  ``System.Delivery.exact_suffix, ``System.Delivery.ordered_send, ``System.Delivery.witnesses,
  ``System.combine, ``System.interleave_safe, ``System.commute,
  ``System.Session.goal_safe, ``System.Session.ticket_safe, ``System.Session.ticket_spec,
  ``System.Session.sent, ``System.Session.bridge, ``System.Session.safe,
  ``System.Session.native_agrees, ``System.Session.blocked, ``System.Session.no_duplicate_post,
  ``System.Session.settle_after_cancel, ``System.Session.advance_reachable, ``System.Session.engines_agree,
  ``System.Session.foreign_post, ``System.Session.spending_preserved, ``System.Session.witnesses,
  ``System.Session.protected_floor, ``System.Session.quote_blocks,
  ``System.RestartIsolation.component_safe, ``System.RestartIsolation.safe,
  ``System.RestartIsolation.step_iff, ``System.RestartIsolation.reachable_iff,
  ``System.RestartIsolation.project, ``System.RestartIsolation.noninterference,
  ``System.RestartIsolation.suffix, ``System.RestartIsolation.preserved,
  ``System.RestartIsolation.two_owners, ``System.RestartIsolation.capped_denial,
  ``System.RestartIsolation.witnesses,
  ``System.GoalResume.unpriced_history, ``System.GoalResume.handoff,
  ``System.GoalResume.capped_after_recovery, ``System.Handoff.witnesses,
  ``System.GoalResume.retained, ``System.GoalResume.valid, ``System.GoalResume.denied,
  ``System.GoalResume.stale, ``System.GoalResume.model_independent, ``System.GoalResume.submit_eq,
  ``System.GoalResume.preserve, ``System.GoalResume.history, ``System.GoalResume.reachable,
  ``System.GoalResume.paused_consistent, ``System.GoalResume.witnesses,
  ``System.GoalQuote.reachable, ``System.GoalQuote.witnesses,
  ``System.Session.Receipt.sample_valid, ``System.Session.Receipt.balance,
  ``System.Session.Receipt.rejected, ``System.Session.Receipt.unknown_reads,
  ``System.Session.Receipt.missing_output, ``System.Session.estimate_sticky,
  ``System.Session.balanced_post, ``System.Session.balanced, ``System.foreground_balanced,
  ``System.Recovery.balanced, ``System.GoalMeter.reachable, ``System.GoalMeter.witnesses,
  ``System.GoalBatch.dispatch_iff, ``System.GoalBatch.stop_closes, ``System.GoalBatch.closed_suffix,
  ``System.GoalBatch.ordered_cut, ``System.GoalBatch.no_launch, ``System.GoalBatch.limit_cut,
  ``System.GoalBatch.post_cut, ``System.GoalBatch.witnesses,
  ``System.Recovery.normalize, ``System.Recovery.idempotent, ``System.Recovery.repeated,
  ``System.Recovery.repair_cut, ``System.Recovery.post_authorized, ``System.Recovery.park_valid,
  ``System.Recovery.durable, ``System.Recovery.completion_boundary, ``System.Recovery.usage_once,
  ``System.Recovery.witnesses,
  ``System.SummaryAttempts.ordered, ``System.SummaryAttempts.stop, ``System.SummaryAttempts.after_retries,
  ``System.SummaryAttempts.closed, ``System.SummaryAttempts.repeated, ``System.SummaryAttempts.normalize,
  ``System.SummaryAttempts.accounted, ``System.SummaryAttempts.once, ``System.SummaryAttempts.first_billable,
  ``System.SummaryAttempts.suppress, ``System.SummaryAttempts.overshoot, ``System.SummaryAttempts.witnesses,
  ``System.SummaryGoal.stable, ``System.SummaryGoal.repeated_open,
  ``System.SummaryGoal.reconcile, ``System.SummaryGoal.witnesses,
  ``System.foreground_safe, ``System.requests_bounded, ``System.dispatch_authorized,
  ``System.objective_preserved,
  ``EvidencePool.bounded, ``EvidencePool.five_workers, ``EvidencePool.serial_equivalent,
  ``ControlPool.coverage, ``ControlPool.serial_equivalent, ``ControlPool.failed,
  ``TraceDelta.same_prefix, ``TraceDelta.bounded, ``TraceDelta.retry, ``TraceDelta.exact_replay,
  ``TraceDelta.unmatched_count, ``TraceDelta.edit_balance,
  ``Trajectory.replayable, ``Trajectory.unknown, ``Trajectory.paired, ``Trajectory.failures_retained,
  ``Trajectory.no_unregistered, ``Trajectory.pass_requires_grading, ``Trajectory.cleanup_safe,
  ``Trajectory.codex_requires_link, ``Trajectory.guard_required,
  ``TaskRegistry.validated_only, ``TaskRegistry.all_members,
  ``BuildReuse.local_hits, ``BuildReuse.no_hit, ``Install.complete,
  ``UsageRepair.missing, ``UsageRepair.exactly_once,
  ``SchedulerRepair.stale, ``SchedulerRepair.once, ``SchedulerRepair.retired,
  ``ConfigMigration.stable, ``ConfigMigration.idempotent, ``ConfigMigration.modern,
  ``ConfigMigration.override, ``ConfigMigration.reject_invalid_base, ``ConfigMigration.bounded,
  ``ConfigMigration.checkpoints,
  ``Pareto.sound, ``Pareto.tie,
  ``WorkPlanner.admitted, ``WorkPlanner.parallel_billed, ``WorkPlanner.empty,
  ``WorkPlanner.minimum, ``WorkPlanner.optimal, ``WorkPlanner.pareto,
  ``WorkPlanner.pass_requires_check, ``WorkPlanner.settlement, ``WorkPlanner.stopped,
  ``WorkPlanner.unavailable, ``WorkPlanner.progress, ``WorkPlanner.finite,
  ``WorkPlanner.team_slots, ``WorkPlanner.merge_paid, ``WorkPlanner.missing_worker,
  ``TraceDelta.no_duplicates_on_retry, ``TraceDelta.valid_iff, ``TraceDelta.accepted, ``TraceDelta.verified_size,
  ``Attachments.monotone, ``Attachments.disjoint, ``Attachments.missing, ``Attachments.no_shift,
  ``Attachments.rewind_keeps_numbers, ``Attachments.never_reuse,
  ``Vim.digit_bound, ``Vim.product_bound, ``Vim.swap, ``Vim.exact_count,
  ``Invocation.selectors_complete, ``Invocation.session_conflict, ``Invocation.no_interference,
  ``Invocation.chat_unblocked, ``Invocation.runner_order,
  ``Choice.after_one, ``Choice.unique, ``Choice.no_alternative,
  ``Choice.implicit_singleton, ``Choice.missing_among_others,
  ``PromptReload.fresh, ``PromptReload.history, ``PromptReload.no_stack, ``PromptReload.substitutions,
  ``Terminal.stdout_priority, ``Terminal.window_fallback, ``Terminal.follows_resize,
  ``Progress.due_iff, ``Progress.bounded, ``Progress.no_stack,
  ``Progress.visible_resets, ``Progress.saturating,
  ``Vim.machine_bounds, ``Vim.retains_suffix,
  ``Imports.duplicate_iff, ``Imports.latest, ``Imports.last_complete,
  ``Imports.idempotent, ``Imports.conserved,
  ``Worktree.truncated, ``Worktree.stale, ``Worktree.symmetric,
  ``Worktree.protects, ``Worktree.protects_subtree, ``Worktree.retain,
  ``Product.bounded, ``Product.locked, ``Product.denied, ``Product.history, ``Product.complete,
  ``Product.Interactive.capture, ``Product.Interactive.recover, ``Product.Interactive.resume,
  ``Product.Interactive.history, ``Product.Interactive.resumed_history,
  ``Faults.unique_codes, ``Faults.all_recognized, ``Faults.terminal_wins,
  ``Faults.capacity_needs_advice, ``Faults.within_budget, ``Faults.body_first,
  ``Retry.Heartbeat.stall, ``Retry.Heartbeat.reset,
  ``Retry.local_bound, ``Retry.no_unadvised_batch, ``Retry.only_lost_network,
  ``Retry.fallback_exhausted, ``Retry.accumulated_bound,
  ``Trust.explicit_only, ``Trust.unknown, ``Trust.remembered, ``Trust.preserve_other, ``Trust.unaffected,
  ``Selection.seen_one, ``Selection.unique, ``Selection.select_iff, ``Selection.ambiguous,
  ``Selection.remove_iff, ``Selection.override_extension, ``Selection.preserve, ``Selection.failed_render, ``Selection.retry,
  ``Retention.exact_path, ``Retention.missing_only, ``Retention.preserve_live,
  ``Retention.preview, ``Retention.protected_data, ``Retention.release,
  ``Retention.protected_trace, ``Retention.busy_trash,
  ``Paste.boundary, ``Paste.literal_iff, ``Paste.explicit, ``Paste.folded_message,
  ``Paste.replay_message, ``Paste.private_local, ``Paste.roundtrip, ``Paste.refresh,
  ``Summary.preview_size, ``Summary.stable, ``Summary.full_preserves_suffix, ``Summary.steady_title,
  ``Billing.sdk_uncertain, ``Billing.server_unknown, ``Billing.no_debit_before_submission, ``Billing.invalid_preserves_charge,
  ``Billing.ambiguous_stops, ``Billing.block_batch, ``Billing.blocked_across_restarts, ``Billing.debit_once, ``Billing.settled, ``Billing.pending_once,
  ``Billing.seen_stays, ``Billing.fork_once, ``Billing.old_expense,
  ``Compaction.interrupted_blocks, ``SessionEconomics.installation_preserves_billing,
  ``SessionEconomics.legacy_billing, ``SessionEconomics.upgrade_history,
  ``SessionEconomics.bash_visible, ``SessionEconomics.bash_state_visible, ``SessionEconomics.recovery_idempotent, ``SessionEconomics.lost_reply, ``SessionEconomics.replay_once,
  ``SessionEconomics.destination_only, ``SessionEconomics.commutes, ``SessionEconomics.associates, ``SessionEconomics.preserves,
  ``SessionEconomics.measured, ``SessionEconomics.separate, ``SessionEconomics.bounded,
  ``SessionEconomics.lower_bound, ``SessionEconomics.nearest, ``SessionEconomics.no_overhead_credit,
  ``SessionEconomics.duplicate_ignored, ``SessionEconomics.old_attempt_ignored,
  ``SessionEconomics.charge_without_reads, ``SessionEconomics.unknown_blocks,
  ``SessionEconomics.roundtrip,
  ``SessionEconomics.changed_model, ``SessionEconomics.corrupt_snapshot,
  ``SessionEconomics.unknown_persists, ``SessionEconomics.history_resume,
  ``SessionEconomics.unpriced, ``SessionEconomics.fits_footer, ``SessionEconomics.price_priority,
  ``Pricing.partition, ``Pricing.invalid, ``Pricing.valid_split, ``Pricing.conserves,
  ``Pricing.no_discount, ``Pricing.bad_counts, ``Pricing.flat_rate,
  ``Pricing.quote_survives, ``Pricing.capped_stop,
  ``Accounting.cost_stop, ``Accounting.turn_stop,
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
  ``Terminal.restore_only_owned, ``Terminal.click_only, ``Terminal.status_anchored,
  ``Terminal.short_hidden, ``Terminal.reveal_only_live, ``Terminal.skip_iff_unchanged,
  ``Terminal.counts_bounded, ``Terminal.skipped_cost,
  ``Rendering.notice_gutter, ``Rendering.copy_notice, ``Rendering.fixed_margin,
  ``Rendering.single_interrupt, ``Rendering.keep_detail, ``Rendering.no_empty_open, ``Rendering.renew, ``Rendering.release_iff, ``Rendering.no_bounce,
  ``Rendering.Scroll.retained, ``Rendering.Scroll.eviction,
  ``Rendering.Scroll.pinned, ``Rendering.Scroll.up, ``Rendering.Scroll.follow,
  ``Rendering.same_as_fresh, ``Rendering.discard_on_change, ``Rendering.unchanged_free, ``Rendering.reset_cost,
  ``Playback.compatible, ``Playback.closes, ``Playback.rejected, ``Playback.latest,
  ``Playback.fold_equiv, ``Playback.fold_common, ``Playback.conflict_sticks,
  ``Playback.consumed, ``Playback.bounded, ``Playback.sound, ``Playback.conflict, ``Playback.missing,
  ``ToolResult.success_iff, ``ToolResult.reject, ``ToolResult.no_partial,
  ``ToolResult.raw_preserves_errors, ``ToolResult.no_raw_writes,
  ``Pagination.bounded, ``Pagination.malformed, ``Pagination.cycle, ``Pagination.complete,
  ``Pagination.last_allowed, ``Pagination.no_overrun,
  ``Framing.assemble, ``Framing.split, ``Framing.expiry,
  ``Framing.queued, ``Framing.invalid_reply, ``Framing.race, ``Framing.once,
  ``MarkedContext.accepted, ``MarkedContext.fallback, ``MarkedContext.bounded,
  ``MarkedContext.pending_untouched, ``MarkedContext.prompt_bound, ``MarkedContext.break_even,
  ``MarkedContext.last_note_costs, ``MarkedContext.examples, ``MarkedContext.rejected_examples,
  ``ContextPolicies.fallback, ``ContextPolicies.selective_budget,
  ``ContextPolicies.hybrid_pins, ``ContextPolicies.replace_once,
  ``CoreContext.evidence, ``CoreContext.fresh, ``CoreContext.changed, ``CoreContext.invalidation,
  ``CoreContext.failures, ``CoreContext.pinned, ``CoreContext.fallback, ``CoreContext.pairing,
  ``CoreContext.bounded, ``CoreContext.edge_cases,
  ``ProviderCache.prepend, ``ProviderCache.append_only, ``ProviderCache.first_change,
  ``ProviderCache.eligibility_bound, ``ProviderCache.cold, ``ProviderCache.pricing_agrees,
  ``ProviderCache.balance, ``ProviderCache.break_even, ``ProviderCache.worst_case,
  ``ProviderCache.strict, ``ProviderCache.shorter_costs_more, ``ProviderCache.decisions,
  ``CacheReplay.read_bound, ``CacheReplay.valid_split, ``CacheReplay.expired,
  ``CacheReplay.composition, ``CacheReplay.first_cold, ``CacheReplay.break_even, ``CacheReplay.amortized,
  ``CacheReplay.margins_total, ``CacheReplay.net_gain, ``CacheReplay.tie_then_win,
  ``Adaptive.pinned_growth, ``Adaptive.voluntary, ``Adaptive.no_tie, ``Adaptive.unknown,
  ``Adaptive.capacity, ``Adaptive.safe_step, ``Adaptive.evidence, ``Adaptive.immutable,
  ``Adaptive.causal, ``Adaptive.lower_bound,
  ``Adaptive.safe_guard, ``Continuation.excludes_current, ``Continuation.censored,
  ``Continuation.increment, ``Continuation.tail_sum, ``Continuation.bounded,
  ``Continuation.expected, ``Continuation.no_future, ``Continuation.strict_reset,
  ``Continuation.safe, ``Continuation.causal, ``Continuation.break_even,
  ``CheckpointRisk.neutral, ``CheckpointRisk.monotone, ``CheckpointRisk.fewer,
  ``CheckpointRisk.voluntary, ``CheckpointRisk.capacity, ``CheckpointRisk.safe,
  ``CheckpointRisk.preserve_prefix, ``CheckpointRisk.no_writes, ``CheckpointRisk.unmeasured,
  ``CheckpointRisk.risk_tie,
  ``ProviderCache.total_append, ``ProviderCache.missing_reads, ``ProviderCache.cheaper_iff,
  ``ProviderCache.unknown_not_cold, ``ProviderCache.warm_guard, ``ProviderCache.output_delta,
  ``ProviderCache.flat_agrees, ``MarkedContext.token_break_even, ``MarkedContext.last_note_tokens,
  ``MarkedContext.cache_reversal, ``SemanticMemory.batching_reversal,
  ``SemanticMemory.listed, ``SemanticMemory.idempotent, ``SemanticMemory.superseded, ``SemanticMemory.invalidated,
  ``SemanticMemory.covered, ``SemanticMemory.gc_equivalent, ``SemanticMemory.close_safe,
  ``SemanticMemory.collector_consistent, ``SemanticMemory.pinned, ``SemanticMemory.preserved,
  ``SemanticMemory.query_consistent, ``SemanticMemory.replay_append, ``SemanticMemory.future_consistent,
  ``SemanticMemory.no_free_last_note, ``SemanticMemory.batching,
  ``MemoryTrial.trial_agreement, ``MemoryTrial.missing, ``MemoryTrial.answers,
  ``ContextState.natural, ``ContextState.sufficient, ``ContextState.Gate.minimal,
  ``ContextState.Gate.red_is_insufficient, ``ContextState.Gate.note_collision,
  ``Pairs.slot_count, ``Pairs.conservation, ``Pairs.separated, ``Pairs.matched,
  ``Pairs.repeated, ``Pairs.idempotent, ``Pairs.no_launch, ``Pairs.reject_duplicate,
  ``Pairs.eligible_iff, ``Pairs.latest, ``Pairs.closed,
  ``Compaction.before_surcharge, ``Compaction.explicit_priority,
  ``Compaction.feasible_budget, ``Compaction.default_fits,
  ``ContextUI.default_divider, ``ContextUI.reserve_before_divider, ``ContextUI.custom_divider,
  ``ContextUI.custom_reserve, ``ContextUI.countdown_fits, ``ContextUI.labels_disjoint,
  ``ContextUI.goal_visible, ``ContextUI.goal_state_shown, ``ContextUI.objective_needs_state,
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
  ``Hooks.invalid_never_starts, ``Hooks.first_refusal, ``Hooks.permitted_iff, ``Hooks.observations_continue,
  ``Manual.doctor_agrees, ``Manual.prefer_bash, ``Manual.fallback_iff, ``Manual.filtered_login,
  ``Manual.draft_ready, ``Manual.shell_owns_input,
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
  ``SharedVoice.balance, ``SharedVoice.count_bounds, ``SharedVoice.singleton,
  ``SharedVoice.exclusive, ``SharedVoice.cold_race, ``SharedVoice.stale_ignored,
  ``SharedVoice.private_delivery, ``SharedVoice.active_survives, ``SharedVoice.timeout_iff,
  ``SharedVoice.warm_reuse, ``SharedVoice.wake_after_timeout, ``SharedVoice.old_ticket_ignored,
  ``SharedVoice.draining_drops_final, ``SharedVoice.handoff, ``SharedVoice.restart,
  ``Voice.pinned_size_fallback, ``Voice.partial_below_complete, ``Voice.complete_at_total,
  ``Voice.repair_requires_consent, ``Voice.downloader_exit_isolated,
  ``Voice.option_hint_only_after_space, ``Voice.Control.mute_preserves_helper,
  ``Voice.Control.status_follows_commands,
  ``Voice.Control.muted_blocks_start, ``Voice.Control.stop_blocks_late_finals,
  ``Voice.off_never_sends_or_queues, ``Voice.isolation_required, ``Voice.isolation_never_bypassed,
  ``Voice.one_encode_per_window, ``Voice.explicit_language_no_reuse,
  ``Voice.incompatible_window_encodes_again, ``Voice.offset_never_reuses_detection,
  ``Voice.manual_cursor, ``Voice.manual_blink, ``Voice.eight_levels_per_second,
  ``Voice.blink_hides_native_cursor, ``Voice.half_second_blink,
  ``Voice.Edit.delete_exact, ``Voice.Edit.delete_saturates, ``Voice.Edit.delete_chain,
  ``Voice.Edit.off_keeps_draft, ``Voice.Edit.submit_first, ``Voice.Edit.empty_after_deletion,
  ``Voice.Edit.review_keeps_draft, ``Voice.Edit.cancel_keeps_manual_only,
  ``Voice.Edit.existing_never_reseeded, ``Voice.Edit.removed_is_literal,
  ``Voice.Edit.configured_alias, ``Voice.Edit.longest_phrase,
  ``Voice.first_command, ``Voice.incomplete_not_command, ``Voice.spoken_sends_once,
  ``Voice.empty_spoken_keeps_draft, ``Voice.cancel_blocks_spoken,
  ``Voice.triple_tap_preserves_draft, ``Voice.gesture_prefix_is_not_an_edit,
  ``Voice.single_space_types, ``Voice.double_tap_starts_and_keeps_draft,
  ``Voice.slow_taps_type_two_spaces, ``Voice.editing_keeps_phase, ``Voice.open_single_space_types,
  ``Voice.double_tap_finishes_and_keeps_edits, ``Voice.revision_preserves_edits,
  ``Voice.cancel_keeps_draft, ``Voice.stale_final_ignored, ``Voice.final_sends_once,
  ``Voice.insert_only_keeps_text, ``Voice.join_separates, ``Voice.composer_runs,
  ``Launch.newest, ``Launch.fresh_iff, ``Launch.terminal_scope, ``Launch.print_equivalent,
  ``Launch.picker_first,
  ``Binding.private_name, ``Binding.invalid_needs_reconnect, ``Binding.ownership_survives,
  ``Connection.portable, ``Connection.no_opaque, ``Connection.slots, ``Connection.same_recovery,
  ``Connection.stays, ``Connection.requires_consent, ``Connection.replace,
  ``Connection.history, ``Connection.no_grant_transfer, ``Connection.current_key, ``Connection.missing, ``Connection.fails_closed,
  ``Login.Codex.adopt_iff, ``Login.Codex.no_fallback, ``Login.Codex.stays_disconnected,
  ``Login.Codex.unlink_all, ``Login.Codex.forget_owned_only,
  ``Login.Codex.reuse, ``Login.Codex.reject_key, ``Login.Codex.cancelled,
  ``Login.ignores_foreign, ``Login.final, ``Login.requires_registration, ``Login.requires_nonce,
  ``SessionFiles.reject, ``SessionFiles.reject_redirects, ``SessionFiles.append_private,
  ``SessionFiles.refusal, ``SessionFiles.parent_unchanged,
  ``Startup.only_loaded_failures, ``Startup.retry_keeps_input, ``Startup.busy_no_effect,
  ``Startup.preserves, ``Startup.valid_history, ``Startup.released,
  ``Startup.refresh, ``Startup.only_confirmed,
  ``Startup.busy_untouched, ``Startup.diagnostic_only, ``Startup.failed_attempts_preserve,
  ``Catalog.entries_valid, ``Catalog.ids_unique, ``Catalog.documented_only,
  ``Catalog.valid_override, ``Catalog.trigger_safe,
  ``Catalog.fresh_iff, ``Catalog.authoritative_first, ``Catalog.rejected_skipped, ``Catalog.never_stale_when_fresh,
  ``Discovery.switch_invariant, ``Discovery.no_implicit_key, ``Discovery.native_header_scope,
  ``Connection.Continuity.keeps_context, ``Connection.Continuity.no_missing_summary,
  ``AgentPicker.distinct, ``AgentPicker.stale, ``AgentPicker.consent_required,
  ``AgentPicker.reuse, ``AgentPicker.isolated, ``AgentPicker.requires_approval,
  ``Discovery.row_origin, ``Connection.Picker.stale, ``Connection.Picker.unchanged, ``Connection.Picker.exact_pair,
  ``Discovery.offered_by_active_login, ``Discovery.no_fallback,
  ``Design.preserves, ``Design.valid_history,
  ``Design.returns_ready, ``Design.failure_preserves_calls, ``Design.projection, ``Design.executions_agree,
  ``Effort.provider_exact, ``Effort.isolated, ``Effort.synced_next,
  ``Effort.invalid_time, ``Effort.explicit_empty,
  ``Effort.optimal, ``Effort.offered, ``Effort.preserved, ``Effort.positive, ``Effort.tie_up, ``Effort.nearest,
  ``Transport.step_safe, ``Transport.history_safe, ``Transport.no_reupgrade,
  ``SigilCheckpoint.stale, ``SigilCheckpoint.zero_unknown, ``SigilCheckpoint.decision,
  ``SigilQueue.first_turn_guard, ``SigilQueue.position_identity, ``SigilQueue.deferred_delivery,
  ``SigilQueue.cap, ``SigilQueue.outer_bound, ``SigilQueue.no_stale_delivery,
  ``SigilPublication.reopen_keeps_commit, ``SigilPublication.missing_result, ``SigilTools.writeFailure_prefix,
  ``SigilPersistence.recover_clean, ``SigilPersistence.recover_idempotent, ``SigilPersistence.billing_cuts,
  ``SigilPersistence.replacement_cut, ``SigilPersistence.recover_once, ``SigilPersistence.resume_preserves,
  ``SigilPersistence.successful_resumes,
  ``SigilSession.grant_isolation, ``SigilSession.restricted,
  ``SigilSession.full_allowance, ``SigilSession.allowance_tight, ``SigilSession.no_fallback, ``SigilSession.denied, ``SigilSession.print_agrees,
  ``SigilManualSession.no_work, ``SigilManualSession.admission, ``SigilManualSession.capped,
  ``SigilManualSession.no_extra_prompt,
  ``SigilProvider.retry_bounds, ``SigilProvider.wait_limit, ``SigilProvider.advised_exhaustion,
  ``SigilProvider.unadvised_stops, ``SigilProvider.throttle_budget, ``SigilProvider.permanent,
  ``SigilProvider.denied_retry, ``SigilProvider.native_agreement, ``SigilProvider.settlement_counts,
  ``SigilProvider.refusal_private, ``SigilProvider.terminal_failure, ``SigilProvider.cutoff_continues,
  ``SigilProvider.fixture_integrity,
  ``SigilToolCut.exactly_once, ``SigilToolCut.idempotent, ``SigilToolCut.never_relaunch,
  ``SigilToolCut.unconfirmed, ``SigilToolCut.boundaries,
  ``SigilHistory.prompt_once, ``SigilHistory.exhausted, ``SigilHistory.restore_or_strip,
  ``Goal.cache_partition, ``Goal.unknown_reads_bound, ``Goal.budget_first, ``Goal.missing_stops,
  ``Goal.stopped, ``Goal.model_cannot_rewrite, ``Goal.no_unattended_restart, ``Goal.fresh_audit,
  ``SigilGoal.routes, ``SigilGoal.no_budget_reset, ``SigilGoal.fresh_visit,
  ``SigilGoal.recovery, ``SigilGoal.terminal_batch_cut,
  ``SigilGoal.native_agreement, ``SigilGoal.no_shell_escalation, ``SigilGoal.denied_batch,
  ``SigilSpending.blocked_across_restart, ``SigilSpending.retry_requires_room,
  ``SigilSpending.unpriced_no_retry, ``SigilSpending.restore_exactly,
  ``SigilHosts.tool_free, ``SigilHosts.cancellation_isolated, ``SigilHosts.no_fabrication,
  ``SigilHosts.durable_partial, ``SigilHosts.bounded_effects, ``SigilHosts.native_agreement,
  ``SigilHosts.session_ownership, ``SigilHosts.draft_not_sent,
  ``SigilPublishCut.resumed_transaction, ``SigilPublishCut.no_fabricated_publications,
  ``SigilLease.busy_unchanged, ``SigilLease.contenders_unchanged,
  ``SigilLease.settle_once, ``SigilLease.resume_no_replay,
  ``SigilOverhead.visit_accounting, ``SigilOverhead.native_agreement,
  ``SigilOverhead.exhausted_not_request, ``SigilOverhead.bounded_scripts,
  ``SigilEditorGuard.consent, ``SigilEditorGuard.denied_all, ``SigilEditorGuard.same_owner,
  ``SigilEditorGuard.no_launch, ``SigilEditorGuard.refused, ``SigilEditorGuard.no_replay,
  ``SigilEditorGuard.predictions,
  ``SigilEditor.busy_unchanged, ``SigilEditor.server_owned, ``SigilEditor.native_agreement,
  ``SigilEditor.chat_isolation, ``SigilEditor.private_config, ``SigilEditor.cancel_once,
  ``SigilEditor.resume, ``SigilEditor.accounting, ``SigilEditor.usage_totals,
  ``SigilEditor.owner_only, ``SigilEditor.broker_prompt, ``SigilEditor.refresh,
  ``SigilEditor.before_cancel, ``SigilEditor.shell_order, ``SigilEditor.broker_order,
  ``SigilEditor.predictions, ``SigilEditor.renew_after_cancel, ``SigilEditor.reset_prediction,
  ``SigilProtocol.exact_route, ``SigilProtocol.denied, ``SigilProtocol.no_socket,
  ``SigilProtocol.restore, ``SigilProtocol.no_loss, ``SigilProtocol.agreement, ``SigilProtocol.continued,
  ``ScopeStream.snapshot_consistent, ``ScopeStream.missed, ``ScopeStream.foreign,
  ``ScopeStream.partial_batch, ``ScopeStream.interrupted, ``ScopeStream.expiry,
  ``ScopeStream.noninterference,
  ``ScopeProducer.evict_oldest, ``ScopeProducer.retention, ``ScopeProducer.snapshot_cursor,
  ``ScopeProducer.history_lost_iff, ``ScopeProducer.gap_iff, ``ScopeProducer.read_contiguous,
  ``ScopeProducer.batch_bounds, ``ScopeProducer.snapshot_read, ``ScopeProducer.fanout_independent,
  ``ScopeProducer.noninterference,
  ``ScopeInspector.latest, ``ScopeInspector.independent, ``ScopeInspector.boundary, ``ScopeInspector.distinct,
  ``ScopeWorkspace.clears_buttons, ``ScopeWorkspace.dock_grid,
  ``ScopeWorkspace.no_demo, ``ScopeWorkspace.graph_iff,
  ``ScopeWorkspace.layout_roundtrip, ``ScopeWorkspace.choose_independent,
  ``ScopeWorkspace.toggle_preserves, ``ScopeWorkspace.saved_offline, ``ScopeWorkspace.repair_iff,
  ``ScopeWorkspace.explicit, ``ScopeWorkspace.follow, ``ScopeWorkspace.inspect_keeps_graph,
  ``ScopeWorkspace.select_closes_details, ``ScopeWorkspace.refresh_identity,
  ``ScopeHub.active_reserved, ``ScopeHub.recover, ``ScopeHub.full, ``ScopeHub.fresh,
  ``ScopeTelemetry.consistent_iff, ``ScopeTelemetry.checked_sum, ``ScopeTelemetry.measured_zero_ne_unknown,
  ``ScopeTelemetry.enter_iff, ``ScopeTelemetry.exit_iff, ``ScopeTelemetry.totals_iff, ``ScopeTelemetry.end_iff,
  ``ScopeTelemetry.rejected, ``ScopeTelemetry.after_end, ``ScopeTelemetry.preserves,
  ``ScopeTelemetry.stream_invariant, ``ScopeTelemetry.monotone, ``ScopeTelemetry.trace_checked,
  ``ScopeAttach.sessions_only, ``ScopeAttach.guidance_only_in_chat,
  ``ScopeAttach.workspace_iff, ``ScopeAttach.fixture_never, ``ScopeAttach.toggle_preserves,
  ``ScopeAttach.admit_iff, ``ScopeAttach.rejected, ``ScopeAttach.after_end, ``ScopeAttach.end_iff,
  ``ScopeAttach.running_iff, ``ScopeAttach.terminal_iff, ``ScopeAttach.StackOK.weaken,
  ``ScopeAttach.StackOK.pop, ``ScopeAttach.StackOK.depth, ``ScopeAttach.preserves,
  ``ScopeAttach.stream_invariant,
  ``ScopeActivity.manual, ``ScopeActivity.scale, ``ScopeActivity.replay_once,
  ``ScopeActivity.duplicate, ``ScopeActivity.nested,
  ``ScopeNavigation.limits, ``ScopeNavigation.position_only, ``ScopeNavigation.reset,
  ``ScopeCatalog.singleton, ``ScopeCatalog.readTarget_iff, ``ScopeCatalog.inspect_iff,
  ``ScopeCatalog.on_demand, ``ScopeCatalog.privacy, ``ScopeCatalog.provenance,
  ``ScopeCatalog.ordered, ``ScopeCatalog.bound, ``ScopeCatalog.top,
  ``ScopeDispatch.boundaries, ``ScopeDispatch.balanced,
  ``ScopeDispatch.child_preserves_caller, ``ScopeDispatch.terminal_no_edge,
  ``ScopeDispatch.always_forward,
  ``Scope.demo_valid, ``Scope.visible_iff, ``Scope.cursor_prefix, ``Scope.visible_parent,
  ``Scope.linked_selection, ``Scope.two_visits, ``Scope.reverse_finish, ``Scope.join_input_order,
  ``Scope.returned_not_verified, ``Scope.validation_outcome, ``Scope.pause_view_only,
  ``Scope.retry_separate, ``Scope.denied_retry, ``Scope.no_join,
  ``SigilWire.anthropic_split, ``SigilWire.normalization, ``SigilWire.native_agreement,
  ``SigilWire.histories, ``SigilWire.role_order, ``SigilWire.rejection, ``SigilWire.settlement,
  ``SigilWire.predictions, ``SigilTtyCap.interruption, ``SigilTtyCap.limits, ``SigilTtyCap.schedule,
  ``SigilTtyCap.no_relaunch, ``SigilTtyCap.cap_denial, ``SigilTtyCap.raised_cap_recovery,
  ``SigilTtyCap.native_agreement, ``SigilTtyCap.predictions,
  ``SigilStandalone.lease_isolation, ``SigilStandalone.result_persistence, ``SigilStandalone.trace_replay,
  ``SigilStandalone.lifecycle_order, ``SigilStandalone.restart, ``SigilStandalone.native_agreement,
  ``SigilStandalone.predictions, ``SigilStandaloneGuard.valid, ``SigilStandaloneGuard.denied,
  ``SigilStandaloneGuard.no_dispatch, ``SigilStandaloneGuard.denied_once,
  ``SigilStandaloneGuard.no_input, ``SigilStandaloneGuard.headless_preserved,
  ``SigilTerminalGuard.summary_denied, ``SigilTerminalGuard.compacted,
  ``SigilTerminalGuard.explicit, ``SigilTerminalGuard.denied, ``SigilTerminalGuard.attenuated,
  ``SigilTerminalGuard.no_transfer, ``SigilTerminalGuard.stale, ``SigilTerminalGuard.observed,
  ``SigilTerminalAgent.menu_change, ``SigilTerminalAgent.grant_isolation, ``SigilTerminalAgent.private_shell,
  ``SigilTerminalAgent.cancel_once, ``SigilTerminalAgent.shell_order, ``SigilTerminalAgent.resume_history,
  ``SigilTerminalAgent.native_agreement, ``SigilTerminalAgent.usage_totals, ``SigilTerminalAgent.predictions,
  ``SigilWorkspace.workspace_iff, ``SigilWorkspace.fixture_iff, ``SigilWorkspace.no_escalation,
  ``SigilWorkspace.recheck, ``SigilWorkspace.ordered_exits, ``SigilWorkspace.journal_counts,
  ``SigilWorkspace.written_iff, ``SigilWorkspace.read_after_write, ``SigilWorkspace.usage_totals,
  ``SigilWorkspace.retained, ``SigilWorkspace.resume_usage, ``SigilWorkspace.native_agreement,
  ``SigilWorkspace.turn_limit, ``SigilWorkspace.predictions,
  ``SigilWorkspaceGuard.duplicate_denied, ``SigilWorkspaceGuard.denied, ``SigilWorkspaceGuard.changed, ``SigilWorkspaceGuard.reopen,
  ``SigilWorkspaceGuard.clip_conserves, ``SigilWorkspaceGuard.cancel_no_launch,
  ``SigilToolCut.recovery_independent, ``SigilAuthority.no_inheritance,
  ``SigilJoint.delivery, ``SigilJoint.drain_reset, ``SigilJoint.accounting,
  ``SigilJoint.schedule, ``SigilJoint.boundaries, ``SigilAuthority.locked, ``SigilAuthority.no_leak,
  ``SigilProgress.queued_reset, ``SigilProgress.resend, ``SigilProgress.outer_counts,
  ``SigilProgress.disabled, ``SigilProgress.bounded, ``SigilProgress.native_agreement, ``SigilProgress.cap,
  ``SigilIntent.unsaved, ``SigilIntent.sent_once,
  ``SigilStorage.preserve_history, ``SigilStorage.prior_receipt, ``SigilStorage.automatic_original,
  ``SigilStorage.forced_no_retry, ``SigilStorage.saved_replaces,
  ``SigilDisconnect.provisional, ``SigilDisconnect.ordered_once,
  ``SigilSteered.all_once, ``SigilSteered.no_rollback_on_refusal, ``SigilManual.only_caller,
  ``SigilRepair.once, ``SigilRepair.prefer_accepted, ``SigilRepair.repair_unsettled,
  ``SigilProjection.not_twice, ``SigilProjection.pinned_no_send,
  ``SigilTools.cancelled_suffix, ``SigilTools.no_grant, ``SigilTools.duplicate_blocks, ``SigilTools.incomplete_blocked, ``SigilTools.prefix_once,
  ``SigilRecovery.fixture_cap, ``SigilRecovery.failed_no_retry, ``SigilRecovery.retry_needs_turn, ``SigilRecovery.blocked_never_sends_main,
  ``SigilLoopback.admit, ``SigilLoopback.close_once, ``SigilLoopback.history_count,
  ``SigilFull.finalize_once, ``SigilFull.legacy_iff, ``SigilFull.text_agrees,
  ``SigilFrames.enter_spec, ``SigilFrames.no_resume, ``SigilFrames.returns,
  ``SigilFrames.bounded, ``SigilFrames.pending_blocks, ``SigilFrames.commit_iff,
  ``SigilReplay.retry_projection, ``SigilReplay.pure_terminates, ``SigilReplay.witnesses,
  ``Sigil.route_iff, ``Sigil.deterministic, ``Sigil.conflict, ``Sigil.missing,
  ``Sigil.sample_spec, ``Sigil.same_routes, ``Sigil.covered_iff,
  ``Sigil.ready_iff, ``Sigil.no_control, ``Sigil.bad_binding, ``Sigil.stale_write,
  ``Sigil.claim_iff, ``Sigil.no_replay, ``Sigil.preserves, ``Sigil.bounded_history, ``Sigil.enter_iff,
  ``SigilCompaction.pinned, ``SigilCompaction.avoid_summary, ``SigilCompaction.no_automatic_rebill,
  ``SigilCompaction.once_before_decode, ``SigilCompaction.decode_rearms,
  ``SigilCompaction.overflow_agrees, ``SigilCompaction.preserve_history,
  ``SigilCoder.normalized_retry, ``SigilCoder.coverage_examples,
  ``SigilCoder.retry_signal_iff, ``SigilCoder.retry_claim_iff,
  ``SigilCoder.third_empty_stops, ``SigilCoder.fresh_context,
  ``SigilCoder.empty_route, ``SigilCoder.step_agrees, ``SigilCoder.history_agrees,
  ``SigilCoder.valid_history, ``SigilCoder.transport_agrees,
  ``Transport.recover, ``Agent.preserves, ``Agent.valid_history,
  ``Agent.incomplete_never_executes, ``Agent.terminal_stable,
  ``Release.failClosed, ``Release.stale, ``Release.soloOnly,
  ``BashGrants.restore_iff, ``BashGrants.remember, ``BashGrants.revoked, ``BashGrants.headless,
  ``BashGrants.no_consent, ``BashGrants.repair, ``BashGrants.failed_change, ``BashGrants.change_persists, ``BashGrants.other_chats,
  ``BashGrants.isolation, ``BashGrants.shell_agrees, ``BashGrants.no_replay,
  ``Journal.preserves, ``Journal.at_most_once, ``Journal.no_replay,
  ``Journal.permission_on_resume, ``Journal.completed_prefix, ``Journal.stale_ignored,
  ``Journal.legacy_counts, ``Journal.recovered_prefix, ``Journal.once, ``Journal.repeated_resume]

-- A mere import is not evidence. Check the dependency graph of each registered
-- provider price calculation and economic comparison, including theorem types.
-- Post-billing journal/cap invariants consume arbitrary already-settled amounts.
namespace CacheAudit
open Lean Coder

private partial def reachesPricing (env : Environment) (n : Name) : StateM NameSet Bool := do
  if n == ``Pricing.estimate || n == ``ProviderCache.bill then return true
  if !(Name.isPrefixOf `Coder n) || (← get).contains n then return false
  modify (·.insert n)
  let some decl := env.find? n | return false
  for dep in decl.getUsedConstantsAsSet do
    if ← reachesPricing env dep then return true
  return false

run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let economic := [``Accounting.pricedCall, ``Pricing.call, ``Pricing.flat_rate,
    ``System.GoalQuote.receipt, ``System.GoalQuote.first, ``System.GoalQuote.witnesses,
    ``System.GoalQuote.row, ``goalQuoteBoundary,
    ``SigilRecovery.expense, ``SigilRecovery.fixture_cap, ``SigilRecovery.priced, ``sigilRecovery,
    ``UsageRepair.price, ``UsageRepair.missing, ``UsageRepair.observations, ``usageRepair,
    ``Pareto.examplePoint, ``Pareto.observations, ``paretoFront,
    ``WorkPlanner.quotePlan, ``WorkPlanner.admitted, ``WorkPlanner.parallel_billed,
    ``WorkPlanner.choose, ``WorkPlanner.optimal, ``WorkPlanner.pareto,
    ``WorkPlanner.step, ``WorkPlanner.settlement,
    ``WorkPlanner.unavailable, ``WorkPlanner.observations, ``workPlanner,
    ``WorkPlanner.team_slots, ``WorkPlanner.merge_paid, ``WorkPlanner.missing_worker,
    ``CacheReplay.break_even, ``CacheReplay.amortized, ``CacheReplay.receipt,
    ``CacheReplay.margins, ``CacheReplay.margins_total, ``CacheReplay.net_gain,
    ``CacheReplay.boundary, ``CacheReplay.tie_then_win,
    ``Adaptive.wins, ``Adaptive.choose, ``Adaptive.voluntary, ``Adaptive.no_tie,
    ``Adaptive.unknown, ``Adaptive.score, ``Adaptive.best, ``Adaptive.lower_bound,
    ``Adaptive.comparison, ``Adaptive.boundaries, ``Adaptive.receipt,
    ``Continuation.weighted, ``Continuation.expected, ``Continuation.no_future,
    ``Continuation.price, ``Continuation.pick, ``Continuation.strict_reset, ``Continuation.break_even,
    ``Continuation.witness, ``Continuation.receipt,
    ``CheckpointRisk.decision, ``CheckpointRisk.neutral, ``CheckpointRisk.fewer,
    ``CheckpointRisk.voluntary, ``CheckpointRisk.costs, ``CheckpointRisk.native,
    ``CheckpointRisk.receipt, ``CheckpointRisk.risk_tie, ``CheckpointRisk.wire,
    ``SessionEconomics.price, ``SessionEconomics.chargeInput, ``SessionEconomics.destination_only,
    ``ProviderCache.break_even, ``ProviderCache.forecast, ``ProviderCache.total,
    ``ProviderCache.cheaper_iff, ``ProviderCache.output_delta, ``ProviderCache.worst_case,
    ``MarkedContext.break_even, ``MarkedContext.last_note_costs, ``MarkedContext.cache_reversal,
    ``SemanticMemory.cheaperTrace, ``SemanticMemory.no_free_last_note, ``SemanticMemory.batching,
    ``SemanticMemory.batching_reversal]
  for n in economic do
    unless ((reachesPricing env n).run {}).1 do
      throwError "Cost declaration bypasses cache pricing: {n}"
  -- Negative control: raw token arithmetic must not pass as a monetary proof.
  if ((reachesPricing env ``MarkedContext.token_break_even).run {}).1 then
    throwError "Token-only negative control unexpectedly reached cache pricing"
  IO.println s!"Verified cache dependency of {economic.length} economic declarations."
end CacheAudit

-- The conformance runner appends a 250-case source selection matrix.
set_option maxRecDepth 8192
set_option maxHeartbeats 2500000
