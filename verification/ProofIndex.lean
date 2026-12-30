import Coder
import Lean

/-! Export directly from the elaborated environment. Do not infer levels by
counting imports, reading theorem names, or looking at proof length. -/
open Lean Coder.System.Levels Coder.System.Hierarchy

private def invariant (info : ConstantInfo) : Bool :=
  info.type.getForallBody == mkSort .zero

private def role (env : Environment) (info : ConstantInfo) : CoreM String := do
  if invariantAttr.hasTag env info.name then
    unless invariant info do throwError "{info.name}: coder_invariant must define a proposition"
    return "invariant"
  match info with
  | .thmInfo _ => return "theorem"
  | .defnInfo _ => return if invariant info then "predicate" else "definition"
  | .inductInfo _ => return if invariant info then "relation" else "type"
  | _ => return ""

private def requiredBindings : List (String × String × String × String) := [
  ("src/agent.rs::run", "-", "System.Session.engines_agree", "systemGoalHistory"),
  ("src/agent.rs::continue_goal", "-", "System.Session.engines_agree", "systemGoalHistory"),
  ("src/goal.rs::Goal::continuation", "-", "System.Session.engines_agree", "systemGoalHistory"),
  ("src/agent/loopback.rs::run_session", "-", "System.Session.engines_agree", "systemGoalHistory"),
  ("src/agent.rs::perform", "-", "System.GoalBatch.ordered_cut", "goalBatch"),
  ("src/goal.rs::Goal::tool", "-", "System.GoalBatch.stop_closes", "goalBatch"),
  ("src/goal.rs::Goal::stopping", "-", "System.GoalBatch.limit_cut", "goalBatch"),
  ("src/agent/loopback.rs::Local < \\'a >::apply", "-", "System.GoalBatch.post_cut", "goalBatch"),
  ("src/agent.rs::reserve", "-", "System.Recovery.normalize", "goalRecovery"),
  ("src/session.rs::Session::pending", "-", "System.Recovery.completion_boundary", "goalRecovery"),
  ("src/session.rs::Session::account", "-", "System.Recovery.usage_once", "goalRecovery"),
  ("src/goal.rs::Goal::account", "-", "System.Recovery.usage_once", "goalRecovery"),
  ("src/session/billing.rs::Session::commit_charge", "-", "System.Recovery.completion_boundary", "goalRecovery"),
  ("src/session/billing.rs::Session::recover_receipt", "-", "System.Recovery.repair_cut", "goalRecovery"),
  ("src/session.rs::Session::merge_turn", "-", "System.Recovery.normalize", "goalRecovery"),
  ("src/session.rs::Session::open", "-", "System.Recovery.durable", "goalRecovery"),
  ("crates/sigil-runtime/src/lib.rs::Host < \\'_ >::primitive", "-", "System.Delivery.ordered_send", "deliveryWindow"),
  ("crates/sigil-runtime/src/full.rs::Host < \\'_ >::full_step", "-", "System.Delivery.ordered", "deliveryWindow"),
  ("crates/sigil-runtime/src/lib.rs::Run < \\'a , \\'_ >::invoke", "-", "System.Delivery.ordered_send", "deliveryWindow"),
  ("crates/sigil-runtime/src/text.rs::execute_observed", "-", "System.Delivery.witnesses", "deliveryWindow"),
  ("src/agent.rs::SummaryAttempt::send", "-", "System.SummaryAttempts.ordered", "summaryAttempts"),
  ("src/agent.rs::SummaryAttempt::settle", "-", "System.SummaryAttempts.once", "summaryAttempts"),
  ("src/transport.rs::Transport < \\'a >::with_retries", "-", "System.SummaryAttempts.first_billable", "summaryAttempts"),
  ("src/session/billing.rs::Session::submit_summary", "-", "System.SummaryAttempts.normalize", "summaryAttempts"),
  ("src/session/billing.rs::Session::uncertain_summary", "-", "System.SummaryAttempts.suppress", "summaryAttempts"),
  ("src/session/billing.rs::Session::recover_billing", "-", "System.SummaryAttempts.repeated", "summaryAttempts"),
  ("src/usage.rs::Meter::limit_cost", "-", "System.Session.quote_blocks", "goalQuoteBoundary"),
  ("src/usage.rs::Meter::reported_cost", "-", "System.Session.protected_floor", "goalQuoteBoundary"),
  ("src/goal.rs::Goal::account", "-", "System.Session.balanced", "goalCacheEvidence"),
  ("src/usage.rs::Meter::record", "-", "System.Session.Receipt.balance", "goalCacheEvidence"),
  ("src/usage/pricing.rs::Input::read", "-", "System.Session.Receipt.rejected", "goalCacheEvidence"),
  ("src/goal.rs::Goal::start", "-", "System.GoalResume.valid", "goalResumeModel"),
  ("src/usage.rs::Meter::resume", "-", "System.GoalResume.retained", "goalResumeModel"),
  ("src/agent.rs::check_cost", "-", "System.GoalResume.denied", "goalResumeModel"),
  ("src/session.rs::Session::select_model", "-", "System.GoalResume.model_independent", "goalResumeModel"),
  ("src/session.rs::Session::open", "-", "System.GoalResume.handoff", "goalHandoff"),
  ("src/usage.rs::Meter::resume", "-", "System.GoalResume.unpriced_history", "goalHandoff"),
  ("src/usage.rs::Meter::known_cost", "-", "System.GoalResume.capped_after_recovery", "goalHandoff"),
  ("src/agent/admission.rs::decide", "-", "System.GoalResume.capped_after_recovery", "goalHandoff"),
  ("src/goal.rs::Goal::budget", "-", "System.Turns.reminder", "systemTurns"),
  ("src/goal.rs::Goal::continuation", "-", "System.Turns.reminder", "systemTurns"),
  ("src/agent.rs::continue_goal", "-", "System.Turns.admitted", "systemTurns"),
  ("src/session.rs::Session::reminder", "-", "System.Turns.replay", "systemTurns"),
  ("src/session.rs::Session::account", "-", "System.Turns.history", "systemTurns"),
  ("src/session.rs::Session::open", "-", "System.RestartIsolation.two_owners", "restartIsolation"),
  ("src/usage.rs::Meter::resume", "-", "System.RestartIsolation.preserved", "restartIsolation"),
  ("src/agent.rs::check_cost", "-", "System.RestartIsolation.capped_denial", "restartIsolation"),
  ("src/control.rs::Control::goal_waiting", "-", "System.PendingInputs.no_reminder", "goalPending"),
  ("src/agent.rs::continue_goal", "-", "System.PendingInputs.inhibited", "goalPending"),
  ("src/session.rs::Session::stopped", "-", "System.PendingInputs.interrupted", "goalPending"),
  ("src/goal.rs::Goal::stop", "-", "System.PendingInputs.interrupted", "goalPending"),
  ("src/terminal/draft.rs::Screen::restore_queue", "-", "System.PendingInputs.retainedDraft", "goalPending"),
  ("src/session.rs::Session::account", "-", "System.PendingInputs.settlement", "goalPending"),
  ("src/session.rs::Session::pending", "-", "System.Image.sufficient", "pendingImage"),
  ("src/session.rs::Session::open_locked", "-", "System.Image.recover", "pendingImage"),
  ("src/session/billing.rs::Session::recover_receipt", "-", "System.Image.closed", "pendingImage"),
  ("src/session/shared.rs::Session::reclaim", "-", "System.Lease.busy", "leaseHandoff"),
  ("src/session/shared.rs::Session::idle", "-", "System.Lease.linearize", "leaseHandoff"),
  ("src/session/shared.rs::Session::refresh", "-", "System.Lease.serial", "leaseHandoff"),
  ("src/session/shared.rs::Session::reclaim", "-", "System.LockIdentity.replaced", "lockIdentity"),
  ("src/session/shared.rs::Session::idle", "-", "System.LockIdentity.after_idle", "lockIdentity"),
  ("src/session.rs::Session::select_model", "-", "System.Refresh.rotation", "refreshIdentity"),
  ("src/config.rs::Route::permits_refresh", "-", "System.Refresh.redirected", "refreshIdentity"),
  ("src/session/shared.rs::Session::refresh", "-", "System.Refresh.retained_route", "refreshIdentity"),
  ("src/coderscope/terminal/link.rs::forward", "-", "System.Revoke.revoked", "scopeRevoke"),
  ("src/coderscope/terminal/link.rs::Link::close", "-", "System.Revoke.permits", "scopeRevoke"),
  ("src/coderscope/terminal.rs::Tap::observe", "-", "System.Observe.equivalent", "scopeReadOnly"),
  ("src/coderscope/terminal.rs::Tap::totals", "-", "System.ReadOnly.settled", "scopeReadOnly"),
  ("src/console/goal.rs::Console < \\'_ >::goal", "-", "System.AccountedGoal.capped", "goalLifecycle"),
  ("src/console/goal.rs::replace", "-", "System.Lifecycle.confirm", "goalLifecycle"),
  ("src/goal.rs::Goal::edit", "-", "System.Lifecycle.edits", "goalLifecycle"),
  ("src/goal.rs::Goal::start", "-", "System.Lifecycle.start_authority", "goalLifecycle"),
  ("src/goal.rs::Goal::account", "-", "System.AccountedGoal.history", "goalLifecycle"),
  ("src/goal.rs::Goal::tool", "-", "System.BlockAudit.arbitrary_batch", "goalBlocker"),
  ("src/goal.rs::Goal::start", "-", "System.BlockAudit.fresh_window", "goalBlocker"),
  ("src/goal.rs::Goal::continuation", "-", "System.ExchangeAudit.blocked", "goalBlocker"),
  ("src/terminal/dialog.rs::Dialog::event", "-", "System.Confirmation.requires_both", "goalConfirmation"),
  ("src/console/goal.rs::replace", "-", "System.Confirmation.denied", "goalConfirmation"),
  ("src/goal.rs::Goal::account", "-", "System.Posting.missing", "goalWindowUnknown"),
  ("src/session.rs::Session::account", "-", "System.Physical.conserved", "goalWindowUnknown"),
  ("src/session.rs::Session::finish_turn", "-", "System.Posting.settle", "goalWindowUnknown"),
  ("src/compaction.rs::admit", "-", "System.SummarySequence.authorized", "goalSummaryActive"),
  ("src/compaction.rs::compact", "-", "System.SummaryBatch.splice", "goalSummaryActive"),
  ("src/agent.rs::SummaryAttempt::settle", "-", "System.SummaryCut.live_goal", "goalSummaryActive"),
  ("src/agent/loopback.rs::Local < \\'a >::apply", "-", "System.SummaryGuard.after_budget", "goalSummaryActive"),
  ("src/session/billing.rs::Session::submit_summary", "-", "System.SummaryIntent.reserve_iff", "goalSummaryInterrupted"),
  ("src/session/billing.rs::Session::recover_billing", "-", "System.SummaryIntent.recovery_cut", "goalSummaryInterrupted"),
  ("src/session/billing.rs::Session::uncertain_summary", "-", "System.SummaryIntent.crash_sticky", "goalSummaryInterrupted"),
  ("src/agent.rs::check_cost", "-", "System.IntentReplay.capped_resume", "goalSummaryInterrupted"),
  ("crates/sigil-runtime/src/lib.rs::Run < \\'a , \\'_ >::invoke", "-", "System.VisitLink.observed_return", "foregroundDelivery"),
  ("crates/sigil-runtime/src/lib.rs::Host < \\'_ >::primitive", "-", "System.VisitBridge.binding", "foregroundDelivery"),
  ("crates/sigil-runtime/src/full.rs::Host < \\'_ >::full_step", "-", "System.VisitBridge.no_bypass", "foregroundDelivery"),
  ("src/agent/loopback.rs::run_session", "-", "System.VisitLink.measured_calls", "foregroundDelivery"),
  ("src/agent.rs::continue_goal", "-", "System.VisitBridge.ledger", "foregroundDelivery"),
  ("src/agent.rs::run", "-", "System.VisitBridge.foreground", "foregroundDelivery"),
  ("src/agent.rs::reserve", "-", "System.Selective.capture_exact", "mixedRecovery"),
  ("src/session.rs::Session::pending", "-", "System.Selective.frozen", "mixedRecovery"),
  ("src/session.rs::Session::finish_turn", "-", "System.Selective.direct_debit", "mixedRecovery"),
  ("src/session/billing.rs::Session::commit_charge", "-", "System.Lineage.interrupted", "mixedRecovery"),
  ("src/session/billing.rs::Session::recover_receipt", "-", "System.Lineage.repaired", "mixedRecovery"),
  ("src/session.rs::Session::merge_turn", "-", "System.Lineage.restored", "mixedRecovery"),
  ("src/session.rs::Session::open_locked", "-", "System.Mixed.witness", "mixedRecovery"),
  ("src/agent/loopback.rs::Local < \\'a >::apply", "-", "System.VisitSettlement.joined", "foregroundDelivery"),
  ("crates/sigil-runtime/src/lib.rs::Run < \\'a , \\'_ >::invoke", "-", "System.Activation.unwind", "fullActivationLimit"),
  ("crates/sigil-runtime/src/lib.rs::execute_observed", "-", "System.Activation.callbacks_exact", "fullActivationLimit"),
  ("crates/sigil-runtime/src/lib.rs::Host < \\'_ >::ask", "-", "System.Activation.witnesses", "fullActivationLimit"),
  ("crates/sigil-runtime/src/summary.rs::Host < \\'_ >::summary_step", "-", "System.Activation.accounting", "fullActivationLimit"),
  ("crates/sigil-runtime/src/full.rs::Host < \\'_ >::full_step", "-", "System.FailureSites.superseded", "deliveryFailureSites"),
  ("crates/sigil-runtime/src/lib.rs::Host < \\'_ >::primitive", "-", "System.FailureSites.refusal", "deliveryFailureSites"),
  ("crates/sigil-runtime/src/text.rs::execute_observed", "-", "System.FailureSites.witnesses", "deliveryFailureSites"),
  ("crates/sigil-runtime/src/lib.rs::Run < \\'a , \\'_ >::invoke", "-", "System.FailureSites.stop", "deliveryFailureSites"),
  ("crates/sigil-runtime/src/text.rs::turn_script", "-", "System.LiveBudget.witness", "foregroundDelivery"),
  ("src/session.rs::Session::pending", "-", "System.Basis.compatible", "pendingBillingBasis"),
  ("src/usage.rs::Meter::billing_basis", "-", "System.Basis.independent", "pendingBillingBasis"),
  ("src/usage.rs::Meter::apply_basis", "-", "System.Basis.restored", "pendingBillingBasis"),
  ("src/session.rs::Session::open_locked", "-", "System.Basis.legacy", "pendingBillingBasis"),
  ("src/usage/pricing.rs::Input::read", "-", "System.Basis.partition", "pendingBillingBasis"),
  ("src/usage/pricing.rs::Input::bill", "-", "System.Basis.exact_charge", "pendingBillingBasis"),
  ("src/usage.rs::Meter::record", "-", "System.Basis.priced_pair", "pendingBillingBasis"),
  ("src/session.rs::Session::account", "-", "System.Basis.handoff", "pendingBillingBasis"),
  ("src/snapshots.rs::Checkpoints::end", "-", "System.RewindReplay.held_prefix", "snapshotRewindJoint"),
  ("src/snapshots.rs::finish", "-", "System.RewindLedger.produce", "snapshotRewindJoint"),
  ("src/session/rewind.rs::Session::rewind_target", "-", "System.RewindLedger.linked", "snapshotRewindJoint"),
  ("src/snapshots/restore.rs::rewind", "-", "System.RewindLedger.checked", "snapshotRewindJoint"),
  ("src/snapshots/restore.rs::Plan::commit", "-", "System.RewindLedger.roundtrip", "snapshotRewindJoint"),
  ("src/console/rewind.rs::Console < \\'_ >::rewind", "-", "System.RewindReplay.branches", "snapshotRewindJoint"),
  ("src/session/rewind.rs::Session::rewind", "-", "System.RewindReplay.survive", "snapshotRewindJoint"),
  ("src/usage.rs::Meter::resume", "-", "System.RewindReplay.same_gate", "snapshotRewindJoint"),
  ("src/usage.rs::Meter::record", "-", "System.RewindReplay.follow", "snapshotRewindJoint"),
  ("src/coderscope.rs::open", "-", "System.Focus.separate", "windowFocus"),
  ("crates/scope-window/src/lib.rs::focus", "-", "System.Focus.route", "windowFocus"),
  ("crates/scope-window/src/lib.rs::Lease::open", "-", "System.Focus.window", "windowFocus"),
  ("crates/scope-window/src/lib.rs::Lease::requested", "-", "System.Focus.coalesced", "windowFocus"),
  ("crates/scope-window/src/lib.rs::Lease::acquire", "-", "System.Focus.resample", "windowFocus"),
  ("src/session/shared.rs::Session::refresh", "-", "System.Stale.fast_path", "staleGoalSession"),
  ("src/console/goal.rs::Console < \\'_ >::goal", "-", "System.Stale.resume", "staleGoalSession"),
  ("src/session.rs::Session::record_input", "-", "System.Stale.guard", "staleGoalSession"),
  ("src/session.rs::Session::reminder", "-", "System.Turns.reminder", "staleGoalSession"),
  ("src/control.rs::Control::goal_waiting", "-", "System.Sample.stable", "channelSample"),
  ("src/control.rs::Control::line_with", "-", "System.Sample.ordered", "channelSample"),
  ("src/control.rs::Control::line", "-", "System.Sample.retained", "channelSample"),
  ("src/session.rs::Session::stopped", "-", "System.ForegroundInput.abandoned", "foregroundInput"),
  ("src/session.rs::Session::account", "-", "System.ForegroundInput.separate", "foregroundInput"),
  ("src/agent.rs::continue_goal", "-", "System.Sample.after_reply", "foregroundInput"),
  ("src/control.rs::Control::goal_waiting", "-", "System.Sample.decision", "foregroundInput"),
  ("src/session.rs::Session::record_input", "-", "System.Continuation.keep_text", "foregroundInput"),
  ("crates/sigil-runtime/src/lib.rs::Run < \\'a , \\'_ >::invoke", "-", "System.RuntimeCut.safe_cut", "mixedRuntime"),
  ("crates/sigil-runtime/src/lib.rs::with_host", "-", "System.RuntimeCut.boundary", "mixedRuntime"),
  ("crates/sigil-runtime/src/lib.rs::Host < \\'_ >::primitive", "-", "System.RuntimeCut.posted", "mixedRuntime"),
  ("crates/sigil-runtime/src/lib.rs::Run < \\'a , \\'_ >::invoke", "-", "System.Handles.occurrence", "privateHandles"),
  ("crates/sigil-runtime/src/lib.rs::Host < \\'_ >::primitive", "-", "System.Handles.no_second", "privateHandles"),
  ("crates/sigil-runtime/src/full.rs::Host < \\'_ >::full_step", "-", "System.Handles.Completion.joint", "privateHandles"),
  ("src/console/goal.rs::Console < \\'_ >::goal", "-", "System.Chronology.joined", "foregroundAdmission"),
  ("src/console.rs::Console < \\'_ >::turn", "-", "System.Chronology.joined", "foregroundAdmission"),
  ("src/agent.rs::check_cost", "-", "System.Admission.agreement", "foregroundAdmission"),
  ("src/agent.rs::run", "-", "System.Admission.preserve", "foregroundAdmission"),
  ("src/agent.rs::continue_goal", "-", "System.Chronology.joined", "foregroundAdmission"),
  ("src/agent/loopback.rs::run_session", "-", "System.Common.certified", "foregroundAdmission"),
  ("src/agent/loopback.rs::Local < \\'a >::apply", "-", "System.Chronology.joined", "foregroundAdmission"),
  ("src/transport.rs::Transport < \\'a >::with_retries", "-", "System.Admission.preserve", "foregroundAdmission"),
  ("src/control.rs::Control::goal_waiting", "-", "System.Decision.intact", "foregroundDecision"),
  ("src/control.rs::Control::check", "-", "System.Decision.sampled_cost", "foregroundDecision"),
  ("src/agent.rs::check_cost", "-", "System.Decision.sampled_cost", "foregroundDecision"),
  ("src/agent.rs::continue_goal", "-", "System.Decision.exact_callback", "foregroundDecision"),
  ("src/session.rs::Session::fork", "-", "System.Fork.Custody.installed_book", "forkCustody"),
  ("src/usage.rs::Meter::resume", "-", "System.Fork.inherits", "forkCustody"),
  ("src/control.rs::Control::configure", "-", "System.Fork.Custody.boundary", "forkCustody"),
  ("src/console/bash.rs::grant", "-", "System.Fork.independent", "forkCustody"),
  ("src/session.rs::Session::open_locked", "-", "System.Fork.Custody.cases_checked", "forkCustody"),
  ("src/stats.rs::Report < \\'_ >::coder", "-", "System.Fork.Custody.child_only", "forkCustody"),
  ("src/stats.rs::Report < \\'_ >::add", "-", "System.Fork.statistics", "forkCustody"),
  ("src/session/shared.rs::Session::refresh", "-", "System.WriterStop.checked", "writerDispatch"),
  ("src/session/shared.rs::Session::reclaim", "-", "System.WriterStop.contend", "writerDispatch"),
  ("src/agent.rs::reserve", "-", "System.WriterStop.frozen", "writerDispatch"),
  ("src/session.rs::Session::account", "-", "System.WriterStop.stop", "writerDispatch"),
  ("src/session/shared.rs::Session::idle", "-", "System.WriterStop.histories", "writerDispatch"),
  ("crates/sigil-runtime/src/lib.rs::Run < \\'a , \\'_ >::invoke", "-", "System.PartFuel.size", "foregroundFuel"),
  ("crates/sigil-runtime/src/text.rs::execute_observed", "-", "System.PartFuel.limits", "foregroundFuel"),
  ("src/agent/loopback.rs::run_session", "-", "System.PartFuel.witnesses", "foregroundFuel"),
  ("src/agent/loopback.rs::Local < \\'a >::apply", "-", "System.PartFuel.charged", "foregroundFuel"),
  ("src/session/shared.rs::Session::reclaim", "-", "System.RetryPair.contend", "writerPair"),
  ("src/session/shared.rs::Session::refresh", "-", "System.RetryPair.retry", "writerPair"),
  ("src/goal.rs::Goal::start", "-", "System.RetryPair.no_send", "writerPair"),
  ("src/goal.rs::Goal::account", "-", "System.FreshPair.joined", "writerPair"),
  ("src/agent.rs::continue_goal", "-", "System.PairReplay.example_run", "writerPair"),
  ("src/session.rs::Session::open_locked", "-", "System.AfterCut.gate_after", "mixedRestart"),
  ("src/session/billing.rs::Session::recover_receipt", "-", "System.PairRecovery.exact_saved", "mixedRestart"),
  ("src/session.rs::Session::merge_turn", "-", "System.PairRecovery.scope_counts", "mixedRestart"),
  ("src/goal.rs::Goal::start", "-", "System.CutReplay.history", "mixedRestart"),
  ("src/session/billing.rs::Session::commit_charge", "-", "System.AfterCut.commit", "mixedRestart"),
  ("src/session.rs::Session::user", "-", "System.Producer.captured", "foregroundProducer"),
  ("src/agent.rs::request", "-", "System.Producer.captured", "foregroundProducer"),
  ("src/agent.rs::continue_goal", "-", "System.WriterGate.send", "foregroundProducer"),
  ("src/agent/loopback.rs::run_session", "-", "System.WriterVisits.flow", "foregroundProducer"),
  ("src/agent.rs::reserve", "-", "System.WriterVisits.producers", "foregroundProducer"),
  ("src/session.rs::Session::pending", "-", "System.Producer.captured", "foregroundProducer"),
  ("src/session/billing.rs::Session::commit_charge", "-", "System.Producer.captured", "foregroundProducer"),
  ("src/agent.rs::check_cost", "-", "System.Veto.late", "foregroundVeto"),
  ("src/agent.rs::continue_goal", "-", "System.Veto.witness", "foregroundVeto"),
  ("src/agent/loopback.rs::run_session", "-", "System.Veto.witness", "foregroundVeto"),
  ("src/session/billing.rs::Session::commit_charge", "-", "System.Veto.witness", "foregroundVeto"),
  ("src/session.rs::Session::finish_turn", "-", "System.SaveReturn.returned", "saveReturn"),
  ("src/session/billing.rs::Session::commit_charge", "-", "System.SaveReturn.normalize_return", "saveReturn"),
  ("src/session.rs::Session::checkpoint", "-", "System.SaveReturn.normalize_return", "saveReturn"),
  ("src/session.rs::Session::merge_turn", "-", "System.SaveReturn.normalize_return", "saveReturn"),
  ("src/session.rs::Session::open", "-", "System.SaveReturn.returned", "saveReturn"),
  ("src/antigravity.rs::permission", "-", "PermissionChoice.affirmative_iff", "permissionReceipt"),
  ("src/antigravity.rs::Agent::event", "-", "System.PermissionLoop.provenance", "permissionReceipt"),
  ("src/antigravity.rs::Agent::call", "-", "System.PermissionJoin.late", "permissionReceipt"),
  ("src/antigravity.rs::Agent::prompt", "-", "System.PermissionJoin.witnessed", "permissionReceipt"),
  ("src/antigravity/wire.rs::Wire::send", "-", "System.PermissionJoin.align", "permissionReceipt"),
  ("src/console/antigravity.rs::Console < \\'_ >::external", "-", "System.PermissionLoop.detached", "permissionReceipt"),
  ("src/antigravity.rs::Agent::prepare", "-", "System.PermissionPhase.contrast", "permissionPhase"),
  ("src/antigravity.rs::Agent::event", "-", "System.PermissionPhase.contrast", "permissionPhase"),
  ("src/antigravity.rs::permission", "-", "System.PermissionJoin.late", "permissionPhase"),
  ("src/transport.rs::Transport < \\'a >::chat_request", "-", "System.ChatAttempts.bridge", "retryIdentity"),
  ("src/transport.rs::Transport < \\'a >::request_pinned", "-", "System.ChatAttempts.no_mix", "retryIdentity"),
  ("src/transport.rs::select", "-", "System.RequestPin.changed", "retryIdentity"),
  ("src/transport.rs::Transport < \\'a >::with_retries", "-", "System.ChatAttempts.preserve", "retryIdentity"),
  ("src/transport.rs::Transport < \\'a >::attempt", "-", "System.ChatAttempts.matches_owner", "retryIdentity"),
  ("src/transport.rs::Transport < \\'a >::provider_failure", "-", "System.ChatAttempts.direction", "retryIdentity"),
  ("src/transport.rs::failure_status", "-", "System.ChatReplay.status", "retryIdentity"),
  ("src/trace/shared.rs::Trace::record", "-", "System.ChatAttempts.balance", "retryIdentity"),
  ("src/agent.rs::continue_goal", "-", "System.ForegroundSpine.competing", "foregroundScreen"),
  ("src/control.rs::Control::goal_waiting", "-", "System.ScreenReplay.witness", "foregroundScreen"),
  ("src/terminal.rs::Queue::withdraw", "-", "System.InputSource.Controls.distinguish", "foregroundScreen"),
  ("src/transport.rs::Transport < \\'a >::with_retries", "-", "System.ResponsesPort.exhausted", "goalRequestRetry"),
  ("src/transport/retry.rs::Recovery::retry", "-", "System.ResponsesPort.budget", "goalRequestRetry"),
  ("src/trace/shared.rs::Trace::record", "-", "System.ResponsesReplay.agreement", "goalRequestRetry"),
  ("src/trace/shared.rs::Trace::account", "-", "System.ResponsesBook.at_post", "goalRequestRetry"),
  ("src/session.rs::Session::account", "-", "System.ResponsesBook.history", "goalRequestRetry"),
  ("src/agent.rs::continue_goal", "-", "System.ResponsesReplay.cap", "goalRequestRetry"),
  ("crates/coder-scope/src/lib.rs::Desktop::slot", "-", "System.DrawOrder.policy", "scopeAttachOrder"),
  ("crates/coder-scope/src/lib.rs::Desktop::connect", "-", "System.DrawOrder.Fresh.history", "scopeAttachOrder"),
  ("crates/coder-scope/src/lib.rs::Desktop::draw", "-", "System.DrawOrder.Demo.orders", "scopeAttachOrder"),
  ("crates/coder-scope/src/live.rs::Feed::poll", "-", "System.DrawOrder.race", "scopeAttachOrder"),
  ("crates/coder-scope/src/live/terminal.rs::Incoming::resume", "-", "System.DrawOrder.history", "scopeAttachOrder"),
  ("src/control.rs::Control::wait", "-", "System.RetryScreen.histories", "goalRetryScreen"),
  ("src/control.rs::Control::goal_waiting", "-", "System.ResponseSeries.blocked", "goalRetryScreen"),
  ("src/transport.rs::Transport < \\'a >::with_retries", "-", "System.ResponseSeries.at_launch", "goalRetryScreen"),
  ("src/agent.rs::continue_goal", "-", "System.SeriesExit.draft", "goalRetryScreen"),
  ("src/session.rs::Session::account", "-", "System.ResponseSeries.at_post", "goalRetryScreen"),
  ("src/transport.rs::Transport < \\'a >::with_retries", "-", "System.WriterPort.witness", "writerRetry"),
  ("src/trace/shared.rs::Trace::account", "-", "System.WriterPort.paid", "writerRetry"),
  ("src/session.rs::Session::account", "-", "System.WriterPort.debt", "writerRetry"),
  ("src/session/shared.rs::Session::idle", "-", "System.WriterRetryReplay.path", "writerRetry"),
  ("src/session/shared.rs::Session::reclaim", "-", "System.RetryPair.contend", "writerRetry"),
  ("crates/sigil-runtime/src/lib.rs::Run < \\'a , \\'_ >::invoke", "-", "System.LastSlot.cut", "foregroundLastSlot"),
  ("crates/sigil-runtime/src/text.rs::execute_observed", "-", "System.LastSlot.layout", "foregroundLastSlot"),
  ("src/agent/loopback.rs::run_session", "-", "System.LastSlot.witnesses", "foregroundLastSlot"),
  ("src/agent/loopback.rs::Local < \\'a >::apply", "-", "System.LastSlot.preserved", "foregroundLastSlot"),
  ("src/session.rs::Session::fork", "-", "System.Ownership.square", "pendingFork"),
  ("src/session.rs::Session::open_locked", "-", "System.PendingRekey.accounting", "pendingFork"),
  ("src/session/recovery.rs::select", "-", "System.PendingRekey.checkpoint", "pendingFork"),
  ("src/session/billing.rs::Session::recover_receipt", "-", "System.PendingRekey.resume", "pendingFork"),
  ("src/session.rs::Session::fork", "-", "System.ForkOrdinal.forked", "forkOrdinal"),
  ("src/trace/shared.rs::Writer::request", "-", "System.ForkOrdinal.collision", "forkOrdinal"),
  ("src/trace/shared.rs::Writer::finish", "-", "System.ForkOrdinal.collision", "forkOrdinal"),
  ("src/stats.rs::Report < \\'_ >::coder", "-", "System.ArchiveFork.archives", "forkOrdinal"),
  ("src/acp.rs::Server::receive", "-", "System.EditorConnection.uniqueVerdict", "acpPriority"),
  ("src/acp.rs::Server::prompt", "-", "System.EditorConnection.before_cost", "acpPriority"),
  ("src/agent.rs::check_cost", "-", "System.EditorConnection.stopped", "acpPriority"),
  ("src/acp.rs::Turn::run", "-", "System.EditorSlot.posted", "acpPriority"),
  ("src/acp.rs::serve", "-", "System.EditorReplay.windows", "acpPriority"),
  ("src/acp.rs::Server::prompt", "-", "System.EditorPayment.before_renewal", "editorRenewal"),
  ("src/mcp/editor.rs::Broker::start", "-", "System.EditorPayment.ownership", "editorRenewal"),
  ("src/acp.rs::Turn::run", "-", "System.EditorPaidReplay.strict_failure", "editorRenewal"),
  ("src/session.rs::Session::submit", "-", "System.EditorPaidReplay.contrast", "editorRenewal"),
  ("src/acp.rs::serve", "-", "System.EditorPayment.interrupted", "editorRenewal"),
  ("src/agent.rs::check_cost", "-", "System.EditorPaidReplay.refused", "editorRenewal"),
  ("src/control.rs::Control::goal_waiting", "-", "System.PaidVeto.cut", "foregroundPaid"),
  ("src/control.rs::Control::check", "-", "System.PaidVeto.cut", "foregroundPaid"),
  ("src/agent.rs::continue_goal", "-", "System.PaidVeto.cut", "foregroundPaid"),
  ("src/agent/loopback.rs::run_session", "-", "System.LateSignal.after_post", "foregroundPaid"),
  ("src/session/billing.rs::Session::commit_charge", "-", "System.LateSignal.after_post", "foregroundPaid"),
  ("src/goal.rs::Goal::account", "-", "System.MissingWindow.stopped", "foregroundEvidence"),
  ("src/usage.rs::Meter::record", "-", "System.MissingWindow.absent", "foregroundEvidence"),
  ("src/usage.rs::Meter::limit_cost", "-", "System.PriceWindow.capped", "foregroundEvidence"),
  ("src/agent.rs::check_cost", "-", "System.EvidenceReplay.witness", "foregroundEvidence"),
  ("src/agent.rs::continue_goal", "-", "System.EvidenceReplay.witness", "foregroundEvidence"),
  ("src/session/billing.rs::Session::commit_charge", "-", "System.MissingWindow.admitted", "foregroundEvidence"),
  ("src/console/bash.rs::resolve", "-", "System.Authority.PeerReplay.offer", "peerGrant"),
  ("src/console/bash.rs::grant", "-", "System.Authority.PeerReplay.witness", "peerGrant"),
  ("src/session/shared.rs::Session::reclaim", "-", "System.Authority.PeerReplay.acquired", "peerGrant"),
  ("src/session/shared.rs::Session::idle", "-", "System.Authority.PeerReplay.preserve", "peerGrant"),
  ("src/session/shared.rs::Session::refresh", "-", "System.Authority.PeerReplay.reconciled", "peerGrant"),
  ("src/terminal/input.rs::Screen::paste", "-", "System.CommandText.Replay.witness", "ttyOrigin"),
  ("src/terminal/paste.rs::literal", "-", "System.CommandText.Replay.witness", "ttyOrigin"),
  ("src/terminal/input.rs::Screen::prepare_submission", "-", "System.CommandText.Replay.same", "ttyOrigin"),
  ("src/console/bash.rs::tools", "-", "System.CommandText.consent", "ttyOrigin"),
  ("src/shell.rs::manual", "-", "System.CommandText.dispatch", "ttyOrigin"),
  ("src/shell/policy.rs::may_share", "-", "System.CommandText.Replay.witness", "ttyOrigin"),
  ("src/agent.rs::reserve", "-", "System.LaunchWindow.debt", "ttyLaunch"),
  ("src/session.rs::Session::pending", "-", "System.LaunchWindow.debt", "ttyLaunch"),
  ("src/agent/loopback.rs::Local < \\'a >::apply", "-", "System.LaunchWindow.Replay.contrast", "ttyLaunch"),
  ("src/agent/loopback.rs::Local < \\'a >::account_pending", "-", "System.LaunchWindow.debt", "ttyLaunch"),
  ("src/program.rs::Workspace::check_paths", "-", "System.LaunchWindow.exact_gate", "ttyLaunch"),
  ("src/program.rs::SessionProgram::check_launch", "-", "System.LaunchWindow.Replay.contrast", "ttyLaunch"),
  ("src/agent.rs::perform", "-", "System.LaunchWindow.position", "ttyLaunch"),
  ("src/shell.rs::execute", "-", "System.LaunchWindow.authorized", "ttyLaunch"),
  ("src/hooks.rs::invoke", "-", "System.LaunchWindow.Replay.paired", "ttyLaunch"),
  ("src/session.rs::Session::finish_turn", "-", "System.LaunchWindow.paid", "ttyLaunch"),
  ("src/session.rs::Session::open_locked", "-", "System.LaunchWindow.source", "ttyLaunch"),
  ("src/oauth.rs::OpenAi < \\'a >::authorize", "-", "System.SplitLogin.provenance", "lateLogin"),
  ("src/auth.rs::Store::login", "-", "System.SplitLogin.frame", "lateLogin"),
  ("src/main.rs::login", "-", "System.SplitLogin.Controls.failure", "lateLogin"),
  ("src/oauth.rs::apply", "-", "System.LateReplay.preserve", "lateLogin"),
  ("src/auth.rs::Store::token", "-", "System.KeyHistory.rotation", "lateLogin"),
  ("src/oauth.rs::OpenAi < \\'a >::refresh", "-", "System.LateReplay.refresh", "lateLogin"),
  ("src/auth.rs::Store::logout", "-", "System.KeyHistory.cleared", "lateLogin"),
  ("src/auth.rs::clear", "-", "System.SplitLogin.Controls.delayed", "lateLogin"),
  ("src/auth.rs::Data::signed_in", "-", "System.KeyHistory.selection", "lateLogin"),
  ("src/main.rs::status", "-", "System.LateReplay.status", "lateLogin"),
  ("src/setup.rs::destination", "-", "System.PendingDestination.changes", "dialogAccount"),
  ("src/transport.rs::credential_label", "-", "System.PendingDestination.displayed", "dialogAccount"),
  ("src/transport.rs::check_credentials", "-", "System.PendingDestination.logout", "dialogAccount"),
  ("src/console.rs::Console < \\'_ >::apply_connection", "-", "System.DialogTrail.project", "dialogAccount"),
  ("src/session.rs::Session::select_model", "-", "System.PendingDestination.portable", "dialogAccount"),
  ("src/conversion.rs::convert", "-", "System.PendingDestination.portable", "dialogAccount"),
  ("src/session.rs::Session::record_input", "-", "System.DialogReplay.refused", "dialogAccount"),
  ("src/transport.rs::Transport < \\'a >::request_pinned", "-", "System.DialogReplay.selected", "dialogAccount"),
  ("src/session.rs::Session::open", "-", "System.DialogReplay.reopened", "dialogAccount"),
  ("src/console/antigravity.rs::Console < \\'_ >::external", "-", "System.HandoffReplay.same_refusal", "handoffCut"),
  ("src/setup/models.rs::revision", "-", "System.HandoffOpen.contrast", "handoffCut"),
  ("src/antigravity.rs::models", "-", "System.HandoffOpen.exposed", "handoffCut"),
  ("src/antigravity/wire.rs::Wire::open", "-", "System.HandoffOpen.exposed", "handoffCut"),
  ("src/antigravity.rs::Agent::new", "-", "System.HandoffOpen.ordered", "handoffCut"),
  ("src/antigravity.rs::Agent::open", "-", "System.HandoffOpen.finalCut", "handoffCut"),
  ("src/antigravity.rs::Agent::select", "-", "System.OfferReplay.agreement", "handoffCut"),
  ("src/antigravity.rs::Agent::prepare", "-", "System.HandoffPrompt.guards", "handoffCut"),
  ("src/antigravity.rs::Agent::prompt", "-", "System.HandoffPrompt.single", "handoffCut"),
  ("src/console/antigravity.rs::Console < \\'_ >::external", "-", "System.HandoffReturn.exact_replay", "returnCut"),
  ("src/setup/models.rs::Target::validate", "-", "System.LeaveGuard.detach", "returnCut"),
  ("src/console.rs::Console < \\'_ >::slash", "-", "System.HandoffReturn.authorized", "returnCut"),
  ("src/terminal.rs::replay", "-", "System.ReturnDisplay.sources", "returnCut"),
  ("src/history/timeline.rs::timeline", "-", "System.ReturnReplay.distinct", "returnCut"),
  ("src/session.rs::Session::open_locked", "-", "System.ReturnJournal.suffix", "returnCut"),
  ("src/session.rs::Session::log", "-", "System.ReturnJournal.stable", "returnCut"),
  ("src/terminal/input.rs::Screen::key_with_clipboard", "-", "System.PickReclaim.Controls.sharedName", "busyPick"),
  ("src/terminal/editing.rs::Screen::close_prompt", "-", "System.PickReclaim.parked", "busyPick"),
  ("src/session/shared.rs::Session::reclaim", "-", "System.PickLock.conflict", "busyPick"),
  ("src/console.rs::run", "-", "System.PickReclaim.contention", "busyPick"),
  ("src/terminal/draft.rs::Screen::restore_queue", "-", "System.PickReclaim.manualBusy", "busyPick"),
  ("src/console/antigravity.rs::Console < \\'_ >::external", "-", "System.PickReplay.distinction", "busyPick"),
  ("src/antigravity.rs::Agent::select", "-", "System.PickReplay.distinction", "busyPick"),
  ("src/terminal/editing.rs::Screen::close_prompt", "-", "System.PickReclaim.parked", "repairPick"),
  ("src/session/shared.rs::Session::reclaim", "-", "System.PickReplace.original", "repairPick"),
  ("src/session/shared.rs::Session::refresh", "-", "System.PickRepair.afterRepair", "repairPick"),
  ("src/console.rs::run", "-", "System.RepairReplay.contrast", "repairPick"),
  ("src/console.rs::Console < \\'_ >::new_session", "-", "System.PickReplace.removed", "repairPick"),
  ("src/terminal/input.rs::Screen::prepare_submission", "-", "System.RepairReplay.restored", "repairPick"),
  ("src/console.rs::Console < \\'_ >::slash", "-", "System.RepairReplay.restored", "repairPick"),
  ("src/session/shared.rs::Session::idle", "-", "System.Authority.EnrolledWriter.drop", "ttyPrefix"),
  ("src/session/shared.rs::Session::reclaim", "-", "System.Authority.EnrolledWriter.handoff", "ttyPrefix"),
  ("src/session/shared.rs::Session::refresh", "-", "System.Authority.QuietCycles.history", "ttyPrefix"),
  ("src/console.rs::run", "-", "System.Authority.BoundRequest.availability", "ttyPrefix"),
  ("src/console/goal.rs::Console < \\'_ >::goal", "-", "System.Authority.BoundRequest.source", "ttyPrefix"),
  ("src/agent/loopback.rs::Local < \\'a >::apply", "-", "System.Authority.BoundRequest.atGate", "ttyPrefix"),
  ("src/agent/loopback.rs::run_session", "-", "System.Authority.BoundRequest.reconcile", "ttyPrefix"),
  ("src/agent/loopback.rs::Local < \\'a >::apply", "-", "System.Authority.BoundRequest.interrupted", "ttyPark"),
  ("src/agent/loopback.rs::Local < \\'a >::account_pending", "-", "System.Authority.ParkReplay.contrast", "ttyPark"),
  ("src/session.rs::Session::finish_turn", "-", "System.RefusedPost.live", "ttyPark"),
  ("src/agent/loopback.rs::run_session", "-", "System.RefusedPost.conserve", "ttyPark"),
  ("src/session.rs::Session::open_locked", "-", "System.RefusedPost.repeated", "ttyPark"),
  ("src/agent/loopback.rs::Local < \\'a >::apply", "-", "System.Authority.BoundRequest.stopping", "ttyRefusal"),
  ("src/agent/loopback.rs::Local < \\'a >::account_pending", "-", "System.Authority.BoundRequest.rejected_debt", "ttyRefusal"),
  ("src/session.rs::Session::finish_turn", "-", "System.Authority.RouteDebt.corrected", "ttyRefusal"),
  ("src/agent/loopback.rs::run_session", "-", "System.Authority.BoundRequest.recovered", "ttyRefusal"),
  ("src/session.rs::Session::open_locked", "-", "System.Authority.RefusalReplay.stable", "ttyRefusal"),
  ("src/session/shared.rs::revision", "-", "System.DirtyRefresh.current", "dirtyRefresh"),
  ("src/session/shared.rs::Session::reclaim", "-", "System.DirtyRefresh.reclaimed", "dirtyRefresh"),
  ("src/session/shared.rs::Session::refresh", "-", "System.DirtyRefresh.barrier", "dirtyRefresh"),
  ("src/session.rs::Session::open_locked", "-", "System.DirtyRefresh.all_cuts", "dirtyRefresh"),
  ("src/session.rs::Session::submit", "-", "System.DirtyRefresh.lost", "dirtyRefresh"),
  ("src/session/billing.rs::Session::submit_summary", "-", "System.DirtyRefresh.serialized", "dirtyRefresh"),
  ("src/session.rs::Session::checkpoint", "-", "System.CheckpointGate.finish", "checkpointRefresh"),
  ("src/session/shared.rs::Session::refresh", "-", "System.CheckpointGate.guarded", "checkpointRefresh"),
  ("src/session.rs::Session::load_shared", "-", "System.CheckpointGate.external_edit", "checkpointRefresh"),
  ("src/session.rs::Checkpoint::edited_question", "-", "System.CommittedImage.question_edit", "checkpointRefresh"),
  ("src/session.rs::Session::prepare_edit", "-", "System.CheckpointGate.stable", "checkpointRefresh"),
  ("src/session/returned.rs::Session::publish_pending", "-", "System.StopGuard.custody", "consoleReturned"),
  ("src/session/returned.rs::Session::check_pending_owner", "-", "System.StopGuard.custody", "consoleReturned"),
  ("src/session/returned.rs::Session::recover_returned", "-", "System.StopGuard.settled_once", "consoleReturned"),
  ("src/console.rs::Console < \\'_ >::turn", "-", "System.StopOrder.after", "consoleReturned"),
  ("src/session.rs::Session::stopped", "-", "System.StopOrder.before", "consoleReturned"),
  ("src/console/goal.rs::Console < \\'_ >::goal", "-", "System.StopOrder.parked", "consoleReturned"),
  ("src/session.rs::Session::load_shared", "-", "System.RestorePrefix.exact_copy", "missingTranscript"),
  ("src/session.rs::Session::open_locked", "-", "System.RestorePrefix.joins", "missingTranscript"),
  ("src/session.rs::Session::merge_turn", "-", "System.RestorePrefix.same_payment", "missingTranscript"),
  ("src/session/billing.rs::Session::recover_receipt", "-", "System.RestorePrefix.joins", "missingTranscript"),
  ("src/goal.rs::StopRequest::cancel_if_running", "-", "System.CancelWindow.raises", "delayedGoal"),
  ("src/goal.rs::Goal::start", "-", "System.Goal.source", "delayedGoal"),
  ("src/goal.rs::Goal::stop_request", "-", "System.Goal.enter", "delayedGoal"),
  ("src/terminal/input.rs::Screen::key_with_clipboard", "-", "System.BusyGoal.defer", "delayedGoal"),
  ("src/goal.rs::Goal::edit", "-", "System.Goal.Controls.schedules", "delayedGoal"),
  ("src/session/shared.rs::Session::refresh", "-", "System.Goal.loaded", "delayedGoal"),
  ("src/goal.rs::Goal::accept_stop", "-", "System.Goal.accepted", "delayedGoal"),
  ("src/console.rs::run", "-", "System.Goal.crossing", "delayedGoal"),
  ("src/console/goal.rs::Console < \\'_ >::goal", "-", "System.DelayedReplay.same_final", "delayedGoal"),
  ("src/usage/pricing.rs::rates", "-", "WriteDefaults.default_rates", "writeDefaults"),
  ("src/usage/pricing.rs::Input::estimate", "-", "WriteDefaults.difference", "writeDefaults"),
  ("src/usage/pricing.rs::Input::read", "-", "WriteDefaults.default_rates", "writeDefaults"),
  ("src/usage/pricing.rs::Input::read", "-", "TierCrossing.distinct", "tierCrossing"),
  ("src/usage/pricing.rs::Input::estimate", "-", "TierCrossing.split_price", "tierCrossing"),
  ("src/usage/pricing.rs::cache_quotes", "-", "TierCrossing.reversal", "tierCrossing"),
  ("src/usage/pricing.rs::checkpoint_cost", "-", "TierCrossing.reversal", "tierCrossing"),
  ("src/usage/checkpoint.rs::Score::compare", "-", "TierCrossing.reversal", "tierCrossing"),
  ("src/usage/checkpoint.rs::Score::wins", "-", "TierCrossing.reversal", "tierCrossing"),
  ("src/terminal/input.rs::Screen::key_with_clipboard", "-", "System.PaintGuard.consent", "prebusyGoal"),
  ("src/goal.rs::StopRequest::cancel_if_running", "-", "System.RunVeto.current", "prebusyGoal"),
  ("src/goal.rs::Goal::can_continue", "-", "System.ContinueCut.necessary", "prebusyGoal"),
  ("src/agent.rs::continue_goal", "-", "System.ContinueCut.denied", "prebusyGoal"),
  ("src/goal.rs::Goal::accept_stop", "-", "System.VetoReplay.distinct", "prebusyGoal"),
  ("src/console.rs::run", "-", "System.LeasedMail.history", "successiveStops"),
  ("src/session/shared.rs::Session::reclaim", "-", "System.Successive.twins", "successiveStops"),
  ("src/goal.rs::Goal::accept_stop", "-", "System.Occurrence.delivery", "successiveStops"),
  ("src/goal.rs::Goal::account", "-", "System.ContinueCut.pays", "successiveStops"),
  ("src/console/goal.rs::Console < \\'_ >::goal", "-", "System.Successive.twins", "successiveStops"),
  ("src/terminal/view.rs::Screen::input_rule", "-", "System.IdleEdit.Review.visible", "idleGoalEdit"),
  ("src/terminal/input.rs::Screen::key_with_clipboard", "-", "System.IdleEdit.Review.authorized", "idleGoalEdit"),
  ("src/session/shared.rs::Session::refresh", "-", "System.IdleEdit.Review.changed", "idleGoalEdit"),
  ("src/console.rs::run", "-", "System.IdleEdit.resubmitted", "idleGoalEdit"),
  ("src/console.rs::Console < \\'_ >::slash", "-", "System.IdleEdit.Review.authorized", "idleGoalEdit"),
  ("src/console/goal.rs::Console < \\'_ >::goal", "-", "System.IdleEdit.refusal", "idleGoalEdit"),
  ("src/goal.rs::Goal::edit", "-", "System.IdleEdit.Replay.contrast", "idleGoalEdit"),
  ("src/transport.rs::Transport < \\'a >::exchange", "-", "System.FailureReport.first", "goalRetryUsage"),
  ("src/transport.rs::Transport < \\'a >::with_retries", "-", "System.FailureReport.barrier", "goalRetryUsage"),
  ("src/agent.rs::failed_request", "-", "System.FailureReport.settle", "goalRetryUsage"),
  ("src/agent.rs::run", "-", "System.FailureReport.suffix", "goalRetryUsage"),
  ("src/agent/loopback.rs::Local < \\'a >::apply", "-", "System.FailureReport.suffix", "goalRetryUsage"),
  ("src/session.rs::Session::account", "-", "System.FailureReport.ordered", "goalRetryUsage"),
  ("src/goal.rs::Goal::account", "-", "System.FailureReport.Replay.contrast", "goalRetryUsage"),
  ("src/agent.rs::SummaryAttempt::send", "-", "System.MixedReplay.bound", "goalSummaryMixed"),
  ("src/transport.rs::Transport < \\'a >::with_retries", "-", "System.SummarySignal.first_report", "goalSummaryMixed"),
  ("src/agent.rs::SummaryAttempt::settle", "-", "System.SummarySignal.joined", "goalSummaryMixed"),
  ("src/usage/pricing.rs::Input::bill", "-", "System.QuotedPart.measured", "goalSummaryMixed"),
  ("src/usage.rs::Meter::record", "-", "System.QuotedPart.missing", "goalSummaryMixed"),
  ("src/session.rs::Session::account", "-", "System.MixedReplay.delivery", "goalSummaryMixed"),
  ("src/goal.rs::Goal::account", "-", "System.MixedReplay.completion", "goalSummaryMixed"),
  ("src/usage/pricing.rs::Input::read", "-", "System.MixedReplay.refusal", "goalSummaryMixed"),
  ("src/compaction.rs::admit", "-", "System.PartLimit.usage_stop", "goalResumeParts"),
  ("src/compaction.rs::compact", "-", "System.PartReplay.exactBills", "goalResumeParts"),
  ("src/session.rs::Session::select_model", "-", "System.EstimateRestart.joined", "goalResumeParts"),
  ("src/agent.rs::check_cost", "-", "System.PartLimit.priced", "goalResumeParts"),
  ("src/goal.rs::Goal::start", "-", "System.PartLimit.usage_stop", "goalResumeParts"),
  ("src/session.rs::Session::account", "-", "System.PartReplay.effects", "goalResumeParts"),
  ("src/goal.rs::Goal::account", "-", "System.PartReplay.settled", "goalResumeParts"),
  ("src/transport/live.rs::request", "-", "System.HeldReplay.disconnect", "socketHeld"),
  ("src/transport/live.rs::exchange", "-", "System.HeldReplay.accepted", "socketHeld"),
  ("src/transport/live.rs::Chain < \\'_ >::abandon", "-", "System.SocketJoin.rollback", "socketHeld"),
  ("src/transport/live.rs::Chain < \\'_ >::finish", "-", "System.HeldReplay.accepted", "socketHeld"),
  ("src/agent.rs::failed_request", "-", "System.SocketBatch.abort", "socketHeld"),
  ("src/session.rs::Session::account", "-", "System.HeldReplay.accepted", "socketHeld"),
  ("src/agent/context.rs::Memory::project", "-", "System.ViewBoundary.marked_gap", "goalForcedContext"),
  ("src/agent.rs::SummaryAttempt::settle", "-", "System.ViewBoundary.observation", "goalForcedContext"),
  ("src/session.rs::Session::replace_history", "-", "System.ViewBoundary.splice", "goalForcedContext"),
  ("src/compaction.rs::compact", "-", "System.ViewBoundary.bridge", "goalForcedContext"),
  ("src/goal.rs::Goal::account", "-", "System.ForcedGoal.trusted", "goalForcedContext"),
  ("src/session.rs::Session::account", "-", "System.ForcedGoal.fixed", "goalForcedContext"),
  ("src/agent/context.rs::View::recall", "-", "System.RecallWindow.recognized", "hybridOverflow"),
  ("src/agent/context.rs::View::new", "-", "System.RecallWindow.admitted", "hybridOverflow"),
  ("src/agent/context.rs::Policy::pinned", "-", "System.RecallWindow.pending_pin", "hybridOverflow"),
  ("src/agent.rs::run", "-", "System.RecallWindow.bare", "hybridOverflow"),
  ("src/session.rs::Session::finish_turn", "-", "System.RecallWindow.numbered", "hybridOverflow"),
  ("src/compaction.rs::admit", "-", "System.ManualGate.caller", "manualOwnership"),
  ("src/session.rs::Session::account", "-", "System.ManualTrace.parked", "manualOwnership"),
  ("src/goal.rs::Goal::account", "-", "System.ManualGate.live_refusal", "manualOwnership"),
  ("src/session.rs::Session::open_locked", "-", "System.ManualGate.clean_open", "manualOwnership"),
  ("src/session/billing.rs::Session::recover_billing", "-", "System.ManualGate.recover", "manualOwnership"),
  ("src/session/billing.rs::Session::commit_charge", "-", "System.ManualGate.retry", "manualOwnership"),
  ("src/usage/pricing.rs::cache_sample", "-", "TierCrossing.distinct", "tierCrossing"),
  ("src/usage/pricing.rs::rates", "-", "SessionEconomics.migration_agrees", "switchPrices"),
  ("src/usage/pricing.rs::Input::bill", "-", "SessionEconomics.migration_agrees", "switchPrices"),
  ("src/usage.rs::Meter::record", "-", "SessionEconomics.migration_agrees", "switchPrices"),
  ("src/session.rs::Session::account", "-", "SessionEconomics.migration_agrees", "switchPrices"),
  ("src/usage/pricing.rs::cache_sample", "-", "System.Session.Receipt.unknown_reads", "goalCacheEvidence")]

-- Read the live metadata, not a cached include_str. Every inventoried
-- function has a row even when no reviewed contract is registered.
private def contractIndex (env : Environment) (dest : System.FilePath)
    (inventory : List (String × List String)) : CoreM Unit := do
  let mut tests : Std.HashSet String := {}
  for line in ← IO.FS.lines "rust-tests.txt" do tests := tests.insert line
  let mut bindings : Std.HashMap String (List (String × String)) := {}
  let mut contracts : Std.HashMap String (Array (String × String)) := {}
  for row in ← IO.FS.lines "system-contracts.tsv" do
    if row.startsWith "#" then continue
    let fields := row.splitOn "\t"
    let [sym,guard,digest,entry,effect,proof,test,receipt,gap] := fields
      | throwError "Malformed contract: {row}"
    if fields.any (fun x => x.trimAscii.isEmpty) then throwError "Empty contract field: {sym}"
    let key := sym ++ "\t" ++ guard
    let prior := bindings.getD key []
    if prior.any (fun link => link.2 == receipt) then throwError "Duplicate Rust contract: {key}"
    let name := "Coder." ++ proof
    let some (.thmInfo _) := env.find? name.toName | throwError "{sym}: not a theorem: {name}"
    let library := [("tests::mixed_runtime", "mixedRuntime"),
                    ("tests::handles::private_handles", "privateHandles"),
                    ("browser::interaction::desktop_attach_order", "scopeAttachOrder")]
    let owned := if library.any (·.2 == receipt) then library.contains (test, receipt)
                 else tests.contains s!"core {test} {receipt}"
    unless owned do throwError "{sym}: wrong receipt owner: {receipt}"
    let some (.defnInfo _) := env.find? ("Coder." ++ receipt).toName
      | throwError "{sym}: missing prediction: {receipt}"
    let detail := String.intercalate "\t" ["replay",entry,effect,name,test,receipt,gap]
    bindings := bindings.insert key ((proof,receipt) :: prior)
    contracts := contracts.insert key ((contracts.getD key #[]).push (digest,detail))
  if contracts.isEmpty then throwError "Empty Rust contract map"
  -- Obligations are not inferred from the evidence being checked. Otherwise
  -- deleting a reviewed row would silently demote it to inventory-only.
  let mut obligations : Std.HashSet (String × String × String) := {}
  for (symbol,guard,proof,receipt) in requiredBindings do
    let key := (symbol,guard,receipt)
    if obligations.contains key then throwError "Duplicate required contract: {symbol} {receipt}"
    obligations := obligations.insert key
    let some links := bindings[symbol ++ "\t" ++ guard]?
      | throwError "Required Rust contract missing: {symbol}"
    unless links.contains (proof,receipt) do throwError "Required Rust contract redirected: {symbol}"
  let mut seen : Std.HashSet String := {}
  let mut expected : Std.HashMap String Nat := {}
  for (path, names) in inventory do
    for name in names do
      let k := path ++ "::" ++ name
      expected := expected.insert k (expected.getD k 0 + 1)
  let mut rows := #[]
  let mut matched := 0
  for row in ← IO.FS.lines "system-symbols.tsv" do
    let [sym,guard,digest] := row.splitOn "\t" | throwError "Malformed Rust symbol: {row}"
    let key := sym ++ "\t" ++ guard
    if seen.contains key then throwError "Duplicate Rust symbol: {key}"
    seen := seen.insert key
    let path :: rest := sym.splitOn "::" | throwError "No Rust path: {sym}"
    let some fn := rest.getLast? | throwError "No Rust function: {sym}"
    let some owner := rustOwners.lookup (root path) | throwError "Unknown symbol owner: {path}"
    unless !guard.isEmpty && digest.length == 64 && digest.toList.all (fun c => "0123456789abcdef".contains c) do
      throwError "Invalid condition or fingerprint: {sym}"
    let k := path ++ "::" ++ fn
    let some count := expected[k]? | throwError "Unexpected Rust declaration: {sym}"
    expected := if count == 1 then expected.erase k else expected.insert k (count - 1)
    match contracts[key]? with
    | none => rows := rows.push (String.intercalate "\t" [owner,row,"missing\t-\t-\t-\t-\t-\tunreviewed"])
    | some links =>
      matched := matched + 1
      for (pin,detail) in links do
        unless digest == pin do throwError "Stale Rust contract fingerprint: {key}"
        rows := rows.push (String.intercalate "\t" [owner,row,detail])
  for (k,_) in expected do throwError "Missing Rust declaration: {k}"
  for (k,_) in contracts do
    unless seen.contains k do throwError "Orphan Rust contract: {k}"
  let header := "domain\tsymbol\tguard\tbody-sha256\tevidence\tentry\teffect\ttheorem\ttest\treceipt\tgap\n"
  IO.FS.writeFile (dest.withFileName "contract-index.tsv") (header ++ String.intercalate "\n" rows.toList ++ "\n")
  let unreviewed := seen.size - matched
  IO.println s!"Rust contracts: {seen.size} symbols, {rows.size - unreviewed} replay links on {matched} symbols, {unreviewed} unreviewed."

set_option maxHeartbeats 15000000 in
run_cmd Lean.Elab.Command.liftCoreM do
  let env ← getEnv
  let mut levels : Std.HashMap String Coder.System.Levels.Level := {}
  for (base, modules) in defaults do
    if base == .system then throwError "Whole-system level cannot be inherited"
    for mod in words modules do
      let key := "Coder." ++ mod
      if levels.contains key then throwError "Duplicate default level: {key}"
      unless (env.getModuleIdx? key.toName).isSome do throwError "Unknown model in level map: {key}"
      levels := levels.insert key base
  -- Pin one declaration per active level. Check both tag persistence in
  -- imported oleans and fallback for declarations without an override.
  for (name,expected) in [(``Coder.Goal.cache_partition, Coder.System.Levels.Level.primitive),
      (``Coder.System.Session.ticket_safe, .component), (``Coder.Agent.Valid, .subsystem),
      (``Coder.System.Session.Joined, .interaction), (``Coder.System.foreground_safe, .profile)] do
    let some idx := env.getModuleIdxFor? name | throwError "Missing declaration: {name}"
    let some base := levels[env.header.moduleNames[idx.toNat]!.toString]? | throwError "No base level: {name}"
    unless resolve base (levelAttr.getParam? env name) == expected do
      throwError "{name}: expected {label expected}"
  unless invariantAttr.hasTag env ``Coder.System.Session.Joined do
    throwError "Session.Joined must be an invariant"
  let inventory ← readInventory
  let mut mapped : Std.HashMap String (List String) := {}
  let mut features : Std.HashSet String := {}
  let mut gaps := 0
  for row in ← IO.FS.lines "features.tsv" do
    if row.startsWith "#" then continue
    let [keys,guide,owner,proof,visual] := row.splitOn "\t" | throwError "Bad feature row: {row}"
    unless inventory.any (fun x => x.1 == owner) do throwError "Unknown Rust owner: {owner}"
    unless guide.contains '#' && ["image","cli","variable","private"].contains visual do
      throwError "Missing guide or visual decision for {keys}"
    for key in keys.splitOn ";" do
      if key.isEmpty || features.contains key then throwError "Blank or duplicate feature: {key}"
      features := features.insert key
    if proof == "gap" then
      gaps := gaps + (keys.splitOn ";").length
    else
      let name := "Coder." ++ proof
      let some (.thmInfo _) := env.find? name.toName | throwError "{keys}: not a theorem: {name}"
      mapped := mapped.insert name ((keys ++ " → " ++ guide) :: mapped.getD name [])
  if features.isEmpty then throwError "Empty feature map"
  IO.println s!"Documentation map: {features.size} command keys, {gaps} without a related theorem."
  let mut rows := #[]
  let mut explicitCount := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`Coder).isPrefixOf mod do continue
    let (base,domain) ← if mod == `Coder then pure (Coder.System.Levels.Level.component,"receipts") else do
      let some base := levels[mod.toString]? | throwError "No default abstraction level: {mod}"
      let some domain := modelOwners.lookup mod.toString | throwError "No domain for {mod}"
      pure (base,domain)
    let file := (mod.toString.replace "." "/") ++ ".lean"
    for info in data.constants do
      let kind ← role env info
      if kind.isEmpty then continue
      let n := info.name
      let override := levelAttr.getParam? env n
      let level := resolve base override
      let loc ← findDeclarationRanges? n
      if loc.isNone && kind != "theorem" && override.isNone then continue
      if override.isSome then explicitCount := explicitCount + 1
      let source := if loc.isNone then "generated" else if override.isSome then "explicit" else "module"
      let line := loc.map (·.selectionRange.pos.line) |>.getD 0
      rows := rows.push (String.intercalate "\t" [label level,domain,kind,n.toString,s!"{file}:{line}",source,
        String.intercalate " | " (mapped.getD n.toString [])])
  if explicitCount == 0 then throwError "No explicit Coder levels found"
  let header := "level\tdomain\trole\tdeclaration\tsource\tattribution\tfeatures\n"
  let index := header ++ String.intercalate "\n" (rows.qsort (· < ·)).toList ++ "\n"
  let some dest ← IO.getEnv "CODER_PROOF_INDEX" | throwError "Set CODER_PROOF_INDEX or run make proof-index"
  contractIndex env dest inventory
  IO.FS.writeFile dest index
  IO.println s!"Indexed {rows.size} declarations, {explicitCount} explicit level overrides."
