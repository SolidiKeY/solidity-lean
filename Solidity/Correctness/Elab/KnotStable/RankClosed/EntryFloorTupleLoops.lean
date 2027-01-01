import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryTailDispatch
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementTupleDecodeReserve

/-!
# Loop payment at tuple decoding requests

`decl` and `assign` compare each statement emitted by the builtin ABI decoder
with the original tuple. `resume` compares the ABI tuple reconstructed by a
successful slice opening with the original slice tuple. The ABI branch and
arity guards are checked by `StatementAbiDecodeTuples`.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntryFloorTupleLoops

open Semantics ElabV2
open EntryTailDispatch (loops)
open StatementAbiDecodeTuples (decodeDecls decodeAssigns)
open StatementSliceTuplesGeneralOrder (resumed)
open StatementTupleDecodeReserve (Form Passed)

variable {C : Contract} {sc sc' : ElabScope}
  {e e₁ d : RawExpr} {ts : List RawExpr} {x : String} {s : RawStmt}

private abbrev zeroCharges : ElabScope → String → Nat := fun _ _ => 0

private theorem loops_eq :
    DispatchReserve.value (StatementTupleDecodeReserve.ranked zeroCharges zeroCharges .payment) = loops :=
  DispatchReserve.value_payment _

-- The landed payload comparison pays for the capture and each write from the
-- prepared tuple. Both that comparison and the passes account for all statement
-- expressions; the tuple forms and the emitted statements have zero loop count.
private theorem payload [FreshNames] {Γ : ECtx} {F G : Form}
    (passed : Passed C sc Γ (F.stmt e) (StatementTupleDecodeReserve.decode G d ts))
    (emitted : s ∈ G.payload C x d ts) :
    loops (.stmt s) sc' ≤ loops (.stmt (F.stmt e)) sc := by
  change loops (.stmt s) sc ≤ loops (.stmt (F.stmt e)) sc
  rw [← loops_eq]
  exact Nat.le_trans (StatementTupleDecodeReserve.payload_le (Nat.le_refl 0) s emitted)
    (StatementTupleDecodeReserve.passed_le ⟨⟨fun _ _ _ => rfl⟩, rfl⟩ passed)

/-- Each emitted ABI declaration statement is paid for at the original tuple. -/
theorem decl [FreshNames] {Γ : ECtx} (vs : List (Option (RawTy × String)))
    (order : e.orderNamed sc.funs = .ok e₁)
    (pure : fnPure C Γ e₁ = .ok (.call "abi.decode" [d, .tuple ts]))
    (emitted : s ∈ decodeDecls C x vs d ts) :
    loops (.stmt s) sc' ≤ loops (.stmt (.tupleDecl vs e)) sc := by
  refine payload (Γ := Γ) (F := .decl vs) (G := .decl vs) ⟨.tupleDecl vs e₁, ?_, ?_⟩ emitted
  · simp only [Form.stmt, RawStmt.mapExprsM, order]; rfl
  · simp only [RawStmt.mapExprsM, pure]; rfl

/-- Each emitted ABI assignment statement uses the targets produced by both passes. -/
theorem assign [FreshNames] {Γ : ECtx} {ls ls₁ ls₂ : List (Option RawExpr)}
    (order : (RawStmt.tupleAssign ls e).mapExprsM (·.orderNamed sc.funs) = .ok (.tupleAssign ls₁ e₁))
    (pure : (RawStmt.tupleAssign ls₁ e₁).mapExprsM (fnPure C Γ) =
      .ok (.tupleAssign ls₂ (.call "abi.decode" [d, .tuple ts])))
    (emitted : s ∈ decodeAssigns C x ls₂ d ts) :
    loops (.stmt s) sc' ≤ loops (.stmt (.tupleAssign ls e)) sc :=
  payload (F := .assign ls) (G := .assign ls₂) ⟨_, order, pure⟩ emitted

private theorem resumeForm (F : Form) {view : RawExpr} {rest : List RawExpr}
    {v : SliceView} {pre : List RawStmt} (opened : inlineSliceOpen x view = .ok (v, pre)) :
    loops (.stmt (resumed F.stmt rest v)) sc' ≤
      loops (.stmt (F.stmt (.call "#sliceDecode" (view :: rest)))) sc := by
  change loops (.stmt (resumed F.stmt rest v)) sc ≤
    loops (.stmt (F.stmt (.call "#sliceDecode" (view :: rest)))) sc
  rw [← loops_eq]
  exact StatementTupleDecodeReserve.resume_le opened (Nat.le_refl 0)

/-- The resumed ABI tuple preserves the targets and argument tail. The opened
offset and length are paid for by the original view. -/
theorem resume {tuple : RawExpr → RawStmt} {view : RawExpr} {rest : List RawExpr}
    {v : SliceView} {pre : List RawStmt}
    (form : (∃ vs, tuple = .tupleDecl vs) ∨ ∃ ls, tuple = .tupleAssign ls)
    (opened : inlineSliceOpen x view = .ok (v, pre)) :
    loops (.stmt (resumed tuple rest v)) sc' ≤
      loops (.stmt (tuple (.call "#sliceDecode" (view :: rest)))) sc := by
  rcases form with ⟨vs, rfl⟩ | ⟨ls, rfl⟩
  · exact resumeForm (.decl vs) opened
  · exact resumeForm (.assign ls) opened

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorTupleLoops.decl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms decl
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorTupleLoops.assign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms assign
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntryFloorTupleLoops.resume' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms resume

end Solidity.ElabKnotLaws.RankClosed.EntryFloorTupleLoops
