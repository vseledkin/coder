import Coder.System.ConsentTrail
import Coder.System.SettlementChecks

/-! One dispatch, a denial at the same visible policy after regrant, and
settlement after consent loss. The lock snapshot is used for exclusion only;
posting in this writer is not publication to that snapshot. -/
namespace Coder.System.Authority.Cases
open Ownership

@[coder_level 1] def ctx : Context :=
  ⟨{SettlementChecks.binding with lease := ⟨8,1⟩},"workspace",true,Session.fixture 100⟩
@[coder_level 1] def disk := GoalResume.paused false 100
@[coder_level 2] def start : Joint :=
  ⟨⟨⟨{disk},none⟩,fun _ => none,⟨⟨31,.responses,0,false⟩,[],0,0,none⟩,
    ⟨fun _ => none,false⟩⟩,initial (selection ctx)⟩
@[coder_level 1] def g : Grant := ⟨ctx.owner,3,31,true⟩
@[coder_level 1] def q : Question := {SettlementChecks.question with grant := g, visit := none}
@[coder_level 1] def x : Exchange := ⟨q,0,50⟩
@[coder_level 1] def answer := {SettlementChecks.answer with source := x}
@[coder_level 1] def begin : Action := .edit ⟨none,.replace ⟨23,7⟩ (some 81) .plain,{}⟩
@[coder_level 3] def heldEnv : Environment :=
  {start.env with lock := LockIdentity.next ctx.owner.descriptor ctx.config start.env.lock (.reclaim 8 (.path ctx.owner.descriptor))}
@[coder_level 2] def locked := refresh ctx start heldEnv
@[coder_level 2] def trusted := consent ctx locked .terminal (.trust true)
@[coder_level 2] def enabled := consent ctx trusted .terminal (.shell true true)
@[coder_level 2] def act (s : Joint) (a : Action) := {s with writer := next s.writer a}
@[coder_level 2] def pending := act (act enabled begin) (.reserve none q)
@[coder_level 2] def flight := act pending (.send x)

@[coder_level 3] theorem init : (system ctx disk).init start :=
  ⟨rfl,⟨rfl,GoalResume.paused_consistent false _ (by decide)⟩,rfl⟩

@[coder_level 4] theorem opening : Trace ctx disk start [
    .lock (.reclaim 8 (.path ctx.owner.descriptor)) (.lease (.acquired ctx.owner.lease)) (some none),
    .choose .paste (.trust true) none,
    .choose .terminal (.trust true) (some (some (31,false))),
    .choose .model (.shell true true) none,
    .choose .terminal (.shell true true) (some (some (31,true))),
    .inspect g true,.work begin true,.work (.reserve none q) true] pending := by
  refine .cons (t := locked) ⟨rfl,rfl⟩ ?_
  refine .cons (t := locked) rfl ?_
  refine .cons (t := trusted) rfl ?_
  refine .cons (t := trusted) rfl ?_
  refine .cons (t := enabled) rfl ?_
  refine .cons (t := enabled) ⟨rfl,rfl⟩ ?_
  refine .cons (t := act enabled begin) ⟨trivial,rfl,rfl⟩ ?_
  exact .cons (t := pending) ⟨trivial,rfl,rfl⟩ .nil

@[coder_level 4] theorem split :
    Reachable (system ctx disk) pending ∧ Step ctx pending (.work (.send x) true) flight ∧
    let off := consent ctx pending .terminal (.shell true false)
    let on := consent ctx off .terminal (.shell true true)
    Trace ctx disk pending [.choose .terminal (.shell true false) (some (some (31,false))),
      .choose .terminal (.shell true true) (some (some (31,true))),
      .inspect g false,.work (.send x) false] on ∧
    on.writer.selection.policy = pending.writer.selection.policy ∧
    on.writer.outstanding = pending.writer.outstanding ∧
    on.writer.selection.epoch = g.epoch + 2 := by
  refine ⟨opening.reachable (.start init),⟨trivial,rfl,rfl⟩,?_⟩
  intro off on
  refine ⟨?_,rfl,rfl,rfl⟩
  exact .cons (t := off) rfl (.cons (t := on) rfl (.cons (t := on) ⟨rfl,rfl⟩
    (.cons (t := on) ⟨trivial,rfl,rfl⟩ .nil)))

@[coder_level 4] theorem paid :
    let off := consent ctx flight .terminal (.trust false)
    let received := act off (.response x (.paid answer))
    let closed := act received .settle
    Trace ctx disk pending [.work (.send x) true,.choose .terminal (.trust false) (some none),
      .work (.response x (.paid answer)) true,.work .settle true,.work .settle false] closed ∧
    closed.writer.journal = [answer] ∧ closed.writer.goal.meter.bill.calls = 1 ∧
    closed.writer.outstanding = none ∧ authority closed.writer.selection = none := by
  intro off received closed
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  exact .cons (t := flight) split.2.1 (.cons (t := off) rfl
    (.cons (t := received) ⟨trivial,rfl,rfl⟩ (.cons (t := closed) ⟨trivial,rfl,rfl⟩
      (.cons (t := closed) ⟨trivial,rfl,rfl⟩ .nil))))

end Coder.System.Authority.Cases
