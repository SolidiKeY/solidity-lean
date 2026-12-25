import Solidity.Yul.Composition.Controls
import Solidity.Yul.Composition.CorrectnessControls
import Solidity.Yul.Composition.DoWhilePhysical
import Solidity.Yul.Composition.NestedModifierPhysical

/-!
# Mutation kills: Yul composition

Each theorem states a property of definitions under `Solidity/Yul/Composition/` that fails
under a one-change mutant of one (protocol of `docs/audits/direction-tools/mutation-run/`) which
the rebuilt dependents accepted, or refused only by the form of a proof whose statement stayed
true. The docstring names the mutant. Nothing here adds an adequacy claim to those modules.
-/

namespace Solidity.Examples.MutationKills.YulComposition
open Solidity.Yul.Composition Solidity.Yul.Views Solidity.Yul.Views.Controls

/-- The caller enters with a non-empty returndata buffer.
Mutant: the entry buffer is empty. -/
theorem caller_buffer_nonempty :
    Controls.entry.returndata = [0xff] := rfl

/-- `literalSum a b` pushes `b` first, so `a` is on top at the addition.
Mutant: the operands are pushed the other way round (the sum is the same). -/
theorem literalSum_code (a b : UInt8) :
    (literalSum a b).code =
      [Solidity.Backend.Scalar.pushByte b, Solidity.Backend.Scalar.pushByte a, .op .ADD] := rfl

/-- The projection keeps the caller's returndata buffer.  Mutant: it is dropped. -/
theorem physicalExecution_buffer {E : Source.Env} {Γ : Source.RCtx} (s : Source.EMState E Γ)
    (logs : List Solidity.Yul.World.Log) (buffer : Solidity.Roadmap.Bytes) :
    (physicalExecution s logs buffer).returndata = buffer := rfl

/-- The wrong-owner control writes the flag of account 2.  Mutant: the owner is account 3. -/
theorem wrongOwner_writes_two :
    (PhysicalControls.wrongOwnerRun.map fun out =>
      (out.1.1.2.2.ex.world.accounts ⟨2, by decide⟩).storage.read (originPath "c")) =
      some (some (Source.Val.bool true)) := rfl

/-- The successful copy also commits the source write: flag `c` is set in its world.
Mutant: the completion gets no operation. -/
theorem copiedFirst_commits :
    (PhysicalControls.copiedFirst.map fun out =>
      (((out.1.execution.world.accounts account).storage.read (originPath "c")).bind
        Source.Val.word).map Fin.val) = some (some 1) := by
  unfold PhysicalControls.copiedFirst PhysicalControls.firstPayload
  rw [show PhysicalControls.firstRaw = some ownedOriginRequest.raw from
    owned_origin_actual_fullword]
  decide +kernel

/-- The two function-pointer locals are external `view` functions.  Mutant: `pure`. -/
theorem functionTy_view :
    LocalPhysicalControls.functionTy = .fn true [.bool] [.int Source.IntTy.u8] (some .view) := rfl

/-- The dirty prefix writes the small integer last, after both function-pointer words.
Mutant: before the selector (the writes are independent, so the final words agree). -/
theorem dirtyCode_order (c : Solidity.Yul.Control) :
    LocalPhysicalControls.dirtyCode c =
      .seq (LocalPhysicalControls.assign c LocalPhysicalControls.flag
          (.literal (Solidity.Yul.word 2)))
        (.seq (LocalPhysicalControls.assign c (.address LocalPhysicalControls.first)
            LocalPhysicalControls.maxExpr)
          (.seq (LocalPhysicalControls.assign c (.selector LocalPhysicalControls.second)
              LocalPhysicalControls.maxExpr)
            (LocalPhysicalControls.assign c LocalPhysicalControls.small
              LocalPhysicalControls.addExpr))) := rfl

/-- The witness placement starts the object at 160, not at the first free address 128.
Mutant: it starts at 128. -/
theorem placement_not_first_free : LocalPhysicalControls.placement.address 0 = 160 := rfl

/-- BREAK and LEAVE keep the raw words written before the transfer.
Mutants: either one runs without the dirty prefix. -/
theorem transfers_keep_dirty_words :
    LocalPhysicalControls.breakRun.map (fun r => LocalPhysicalControls.snapshot r.state) =
      some [2,2^256-1,2309737967,257,22136,2^256-1,171*2^248] ∧
    LocalPhysicalControls.leaveRun.map (fun r => LocalPhysicalControls.snapshot r.state) =
      some [2,2^256-1,2309737967,257,22136,2^256-1,171*2^248] := by decide +kernel

/-- The caller of the reverted call enters with a non-empty returndata buffer.
Mutant: the buffer is empty. -/
theorem rollback_entry_buffer : RawCatchPhysical.entry.returndata = [0xfa] := rfl

/-- The state after the child is the child's, not the first write's.  Mutant: the first write's. -/
theorem afterChild_state :
    RawCatchPhysical.afterChild.2 = LocalPhysicalControls.childPhysical.1.1.2.2 := rfl

/-- A halt outside the captured result is passed on unchanged.  Mutant: it becomes a timeout. -/
theorem heap_afterCaptured_error (halt : Source.Halt) (s : Source.EMState originEnv []) :
    (HeapCatchPhysical.afterCaptured (.error halt)).run s = (.error halt, s) := rfl

/-- A halt outside the captured result is passed on unchanged.  Mutant: it becomes a timeout. -/
theorem scope_afterCaptured_error (halt : Source.Halt)
    (s : Source.EMState originEnv ScopeCatchPhysical.Outer) :
    (ScopeCatchPhysical.afterCaptured (.error halt)).run s = (.error halt, s) := rfl

/-- The halting action leaves the inner locals at references 0 and 2.
Mutant: it leaves them alone. -/
theorem mutatedHalt_locals (halt : Source.Halt)
    (s : Source.EMState originEnv ScopeCatchPhysical.Inner) :
    ((ScopeCatchPhysical.mutatedHalt halt).run s).2.1 =
      .cons (.memRef rfl 0) (.cons (.memRef rfl 2) .nil) := rfl

/-- The rethrow router passes an outer halt on unchanged.  Mutant: it becomes a timeout. -/
theorem route_error (G : Source.Glob originEnv) (fuel : Nat) (halt : Source.Halt)
    (s : Source.EMState originEnv ScopeCatchPhysical.Outer) :
    (RethrowPhysical.route G fuel (.error halt)).run s = (.error halt, s) := rfl

/-- The dangling reference is the first unallocated index of the heap it is read in.
Mutant: one further. -/
theorem dangling_is_next (bytes : List UInt8) :
    RethrowPhysical.danglingInner =
      .cons (.memRef rfl (HeapCatchPhysical.allocated bytes).2.2.heap.next)
        ScopeCatchPhysical.outer := by
  rw [HeapCatchPhysical.next_exact, ScopeCatchPhysical.input_next]
  rfl

/-- A success with no return values and no data gives empty bytes.
Mutant: it gives one zero byte. -/
theorem externalResult_success {E : Source.Env} {Γ : Source.RCtx} (s : Source.EMState E Γ) :
    (RuntimeBlockPhysical.externalResult [] (.success [])).run s = (.ok [], s) := rfl

/-- The items after the unchecked block would revert with the old alias if they ran.
Mutant: there are none, so skipping them shows nothing. -/
theorem unchecked_poison_reverts (G : Source.Glob originEnv) (bytes : List UInt8) :
    (Source.execItems G packedStepFrame 2 0 none UncheckedLoopPhysical.poison
      (UncheckedLoopPhysical.sampleInside bytes)).run
      (.nil, (UncheckedLoopPhysical.sampleRaw bytes).2) =
      (.error (.revert [0xaa, 0xbb]), (.nil, (UncheckedLoopPhysical.sampleRaw bytes).2)) :=
  RuntimeBlockPhysical.tail_run G packedStepFrame 0 0 [0xaa, 0xbb] (.there .here) _ _ rfl rfl

/-- The poisoned post expression panics with an index error after a CONTINUE body, on two bytes
of data.
Mutant: its index is in range. -/
theorem for_poison_panics (G : Source.Glob originEnv) :
    ((Source.execS G packedStepFrame 8 0 none
      (.forLoop (l := false) (ForPhysical.init true) ForPhysical.condition
        (ForPhysical.poison ForPhysical.dataIndex)
        (.cont : Source.RStmt originEnv [] false ⟨true, false⟩ _ _))
      (ForPhysical.sampleInside [0xde, 0xad])).run
      (.nil, (UncheckedLoopPhysical.sampleRaw [0xde, 0xad]).2)).1 =
      Source.panic .index := rfl

/-- The post expression clears the caller's flag first and then the loop condition with its
value.  Mutant: the other way round (both end up `false` either way). -/
theorem post_order {E : Source.Env} {Γ : Source.RCtx} (flag : Source.Idx Γ .bool) :
    (ForPhysical.post flag : Source.ROptExpr E (.bool :: Γ)) =
      .some (.assign (.local .here) (.assign (.local (.there flag)) (.bool false))) := rfl

/-- A rethrow follows the BREAK, so the body laws really skip an item.  Mutant: nothing follows. -/
theorem breakBody_items {E : Source.Env} {Γ : Source.RCtx}
    (index : Source.Idx Γ (.bytes .memory)) :
    (ForPhysical.breakBody index : Source.RStmt E [] false ⟨true, false⟩ _ _) =
      .block (.stmt .brk (.stmt (.rethrow (.there index)) .nil)) := rfl

/-- The loop keeps the given condition.  Mutant: the condition is `false`. -/
theorem doWhile_condition {E : Source.Env} {Γ : Source.RCtx}
    (index : Source.Idx Γ (.bytes .memory))
    (condition : Source.RExpr E Γ .bool) :
    (DoWhilePhysical.loop index condition : Source.RStmt E [] false ⟨false, false⟩ _ _) =
      .doWhile (DoWhilePhysical.body index) condition := rfl

/-- The declared parameters are `old` and then `data`, the order `arguments old current` passes
them in.  Mutant: the names are swapped. -/
theorem functionDecl_params :
    (match ModifierPhysical.functionDecl.node with
      | .function _ ps _ _ _ _ _ _ _ => ps.paramNames
      | _ => []) = [some "old", some "data"] := rfl

/-- Installing the function leaves every other declaration's body alone.
Mutant: every declaration gets the function's body. -/
theorem functionBase_other {E : Source.Env} (G : Source.Glob E)
    (index : Source.Idx ModifierPhysical.Parameters (.bytes .memory)) (d : Source.Decl)
    (other : d.name ≠ "ownedRethrow") :
    (ModifierPhysical.functionBase G index).prog.body d = G.prog.body d := if_neg other

/-- The empty modifier has no items, not even a RETURN.  Mutant: it returns (the modified call
ends the same way). -/
theorem emptyBody_items (E : Source.Env) :
    (ModifierPostPhysical.emptyBody E).items = .nil := rfl

/-- Installing the empty modifier leaves every other declaration's body alone.
Mutant: the others lose theirs. -/
theorem emptyProgram_other {E : Source.Env} (G : Source.Glob E) (d : Source.Decl)
    (other : d.name ≠ "ownedPost") :
    (ModifierPostPhysical.emptyProgram G).prog.body d = G.prog.body d := if_neg other

/-- Installing the outer modifier leaves every other declaration's body alone.
Mutant: the others lose theirs. -/
theorem outerBase_other {E : Source.Env} (G : Source.Glob E) (d : Source.Decl)
    (other : d.name ≠ "ownedOuter") :
    (NestedModifierPhysical.outerBase G).prog.body d = G.prog.body d := if_neg other

/-- The saved events are in order, 9 before 17.  Mutant: they are swapped. -/
theorem callerState_events (bytes : List UInt8) :
    (ModifierPostPhysical.callerState bytes).events =
      [.credit account (Solidity.Yul.word 9), .credit account (Solidity.Yul.word 17)] := rfl

section
open Solidity.Roadmap Solidity.Roadmap.Controls
/-- The empty input, which the compiler rejects, gets the empty table.  Mutant: a one-byte table
(linking only asks about admitted inputs). -/
theorem table_rejected (q : Pipeline) :
    CorrectnessControls.table { text := [], pipeline := q } = artOf [] := by cases q <;> rfl

/-- The bound the encoding asks for has the source horizon and no gas.
Mutants: one more step, or one unit of gas. -/
theorem encodeCert_need (t : Toy) (d : CorrectnessControls.encodePass.Dom t) (e : SessionEnv)
    (r : Bound) (es : List Event) :
    (CorrectnessControls.encodeCert.need t d e r).horizon = r.horizon ∧
    (CorrectnessControls.encodeCert.need t d e r).gas es = 0 := ⟨rfl, rfl⟩
end

/-- info: 'Solidity.Examples.MutationKills.YulComposition.caller_buffer_nonempty' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms caller_buffer_nonempty
/-- info: 'Solidity.Examples.MutationKills.YulComposition.literalSum_code' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms literalSum_code
/-- info: 'Solidity.Examples.MutationKills.YulComposition.physicalExecution_buffer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms physicalExecution_buffer
/-- info: 'Solidity.Examples.MutationKills.YulComposition.wrongOwner_writes_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms wrongOwner_writes_two
/-- info: 'Solidity.Examples.MutationKills.YulComposition.copiedFirst_commits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms copiedFirst_commits
/-- info: 'Solidity.Examples.MutationKills.YulComposition.functionTy_view' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms functionTy_view
/-- info: 'Solidity.Examples.MutationKills.YulComposition.dirtyCode_order' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dirtyCode_order
/-- info: 'Solidity.Examples.MutationKills.YulComposition.placement_not_first_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms placement_not_first_free
/-- info: 'Solidity.Examples.MutationKills.YulComposition.transfers_keep_dirty_words' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms transfers_keep_dirty_words
/-- info: 'Solidity.Examples.MutationKills.YulComposition.rollback_entry_buffer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rollback_entry_buffer
/-- info: 'Solidity.Examples.MutationKills.YulComposition.afterChild_state' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms afterChild_state
/-- info: 'Solidity.Examples.MutationKills.YulComposition.heap_afterCaptured_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms heap_afterCaptured_error
/-- info: 'Solidity.Examples.MutationKills.YulComposition.scope_afterCaptured_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms scope_afterCaptured_error
/-- info: 'Solidity.Examples.MutationKills.YulComposition.mutatedHalt_locals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms mutatedHalt_locals
/-- info: 'Solidity.Examples.MutationKills.YulComposition.route_error' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms route_error
/-- info: 'Solidity.Examples.MutationKills.YulComposition.dangling_is_next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dangling_is_next
/-- info: 'Solidity.Examples.MutationKills.YulComposition.externalResult_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms externalResult_success
/-- info: 'Solidity.Examples.MutationKills.YulComposition.unchecked_poison_reverts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms unchecked_poison_reverts
/-- info: 'Solidity.Examples.MutationKills.YulComposition.for_poison_panics' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms for_poison_panics
/-- info: 'Solidity.Examples.MutationKills.YulComposition.post_order' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms post_order
/-- info: 'Solidity.Examples.MutationKills.YulComposition.breakBody_items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms breakBody_items
/-- info: 'Solidity.Examples.MutationKills.YulComposition.doWhile_condition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms doWhile_condition
/-- info: 'Solidity.Examples.MutationKills.YulComposition.functionDecl_params' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms functionDecl_params
/-- info: 'Solidity.Examples.MutationKills.YulComposition.functionBase_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms functionBase_other
/-- info: 'Solidity.Examples.MutationKills.YulComposition.emptyBody_items' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms emptyBody_items
/-- info: 'Solidity.Examples.MutationKills.YulComposition.emptyProgram_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms emptyProgram_other
/-- info: 'Solidity.Examples.MutationKills.YulComposition.outerBase_other' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms outerBase_other
/-- info: 'Solidity.Examples.MutationKills.YulComposition.callerState_events' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms callerState_events
/-- info: 'Solidity.Examples.MutationKills.YulComposition.table_rejected' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms table_rejected
/-- info: 'Solidity.Examples.MutationKills.YulComposition.encodeCert_need' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in #print axioms encodeCert_need

end Solidity.Examples.MutationKills.YulComposition
