import Solidity.Correctness.Elab.KnotStable.DeclaredCallValue
import Solidity.Correctness.Elab.KnotStable.RankClosed.LoopPayment

/-!
# Loop payment at declared `#callValue` sites

The `named_stays`, `callee_stays`, `member_stays`, `capture_stays` and
`destination_stays` lemmas bound the loop payment for the corresponding
`CallArm.CallValueBounds` sites at the parent's scope.
-/

namespace Solidity.ElabKnotLaws.RankClosed.DeclaredCallValuePayment
open Semantics ElabV2 ElabV3 ElabAgree CallArm ElabLoopMeasure
open LoopCodings LoopPayment StatementLexLift

variable {sc : ElabScope} {h : RawExpr} {rest : List RawExpr}
  {res : Option (Var × PrimTy)} {w : Nat} {resNew selfFrame : Bool}

/-- Calling the selected name drops the first argument from the maximum. -/
theorem named_stays (g : String) (_hg : h = .name g) :
    Stays payment (.callRet g rest res w false false resNew false) sc
      (payment (.callRet callValueName (h :: rest) res w false false resNew selfFrame) sc) :=
  stays_nat_iff.mpr (Nat.le_max_right _ _)

private theorem capture_le {args : List RawExpr} {s : RawStmt} (hs : Capture (Operand args) s) :
    stmtPayment s ≤ exprPotentials hoistWeights args := by
  obtain ⟨e, T, y, he, rfl | rfl | rfl⟩ := hs
  all_goals
    apply Nat.max_le.mpr
    refine ⟨?_, Nat.zero_le _⟩
    rcases he with he | ⟨z, rfl⟩
    · exact argument_le hoistWeights he
    · exact Nat.zero_le _

/-- Capturing the callee in a local charges for the first parent argument. -/
theorem callee_stays (ty y : String) :
    Stays payment (.stmt (.decl (.named ty) y (some h))) sc
      (payment (.callRet callValueName (h :: rest) res w false false resNew selfFrame) sc) :=
  stays_nat_iff.mpr (capture_le ⟨h, .named ty, y, .inl List.mem_cons_self, .inl rfl⟩)

/-- Both receivers and both generated external call shapes fit the parent payment.
The revert branches and the optional assignment between names have zero payment. -/
theorem member_stays (r r' : RawExpr) (g : String) (s : RawStmt)
    (hf : h = .field r g) (hr : r' = r ∨ r' = .env .selfAddress)
    (hs : GeneratedExtCall r' g rest s) :
    Stays payment (.stmt s) sc
      (payment (.callRet callValueName (h :: rest) res w false false resNew selfFrame) sc) := by
  have recv : hoistLoops r' ≤ hoistLoops h := by
    rcases hr with hr | hr
    · rw [hr]
      exact part_potential_le hoistWeights h r (by simp only [hf, RawExpr.parts, List.mem_cons_self])
    · rw [hr]
      exact Nat.zero_le _
  have operands : ∀ a ∈ r' :: rest, hoistLoops a ≤ exprPotentials hoistWeights (h :: rest) := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact Nat.le_trans recv (argument_le hoistWeights List.mem_cons_self)
    · exact argument_le hoistWeights (List.mem_cons_of_mem _ ha)
  apply stays_nat_iff.mpr
  change stmtPayment s ≤ exprPotentials hoistWeights (h :: rest)
  cases hs <;> simp only [stmtPayment, stmtCount, listCount, Nat.add_zero] <;>
    refine peak_le.mpr ⟨operands, ?_⟩
  all_goals
    intro b hb
    simp only [RawStmt.blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl <;> exact Nat.zero_le _

/-- A value, memory or storage capture reads a parent argument or a free name. -/
theorem capture_stays (_hn : res = none) (s : RawStmt) (hs : Capture (Operand (h :: rest)) s) :
    Stays payment (.stmt s) sc
      (payment (.callRet callValueName (h :: rest) res w false false resNew selfFrame) sc) :=
  stays_nat_iff.mpr (capture_le hs)

/-- An uninitialized memory destination has zero loop payment. -/
theorem destination_stays (_hn : res = none) (T : RawTy) (y : String) :
    Stays payment (.stmt (.declMemory T y none)) sc
      (payment (.callRet callValueName (h :: rest) res w false false resNew selfFrame) sc) :=
  stays_nat_iff.mpr (Nat.zero_le _)

end Solidity.ElabKnotLaws.RankClosed.DeclaredCallValuePayment
