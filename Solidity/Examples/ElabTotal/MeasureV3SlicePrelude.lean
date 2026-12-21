import Solidity.Syntax.Elab.MeasureV3.SlicePrelude

/-! Production controls for local slice-bound declarations and guards. -/

namespace Solidity.Examples.ElabTotal.MeasureV3SlicePrelude

open Semantics ElabV3 ElabV3.SlicePrelude ElabSliceOpen

private def pre : Array RawStmt := #[.require (.bool true)]
private def power : RawExpr := .binop .pow (.num 2) (.num 3)

/-- A nonfixed operand is captured after a nonempty prefix. -/
example : bindBound "#slice$t" "b" "s" power pre =
    (.name "#slice$t$view$s", pre.push (.decl (.named "uint") "#slice$t$view$s" (some power))) := by
  rfl

/-- Fixed literal bounds preserve a nonempty prefix exactly. -/
example : (bindBound "#slice$t" "b" "s" (.num 8) pre).2 = pre := by rfl

/-- The nonfixed operand's potential is charged, with arbitrary weights. -/
example (w : ExprWeights) : AppendBound w pre
    (bindBound "#slice$t" "b" "s" power pre).2 1 (w.binary .pow + w.atom) := by
  simpa only [power, exprPotential, Nat.max_self] using
    bindBound_append w "#slice$t" "b" "s" power pre

private def run (i j : RawExpr) : Array RawStmt :=
  ((openWith (fun _ _ _ _ => pure none) (fun x => pure x) "t"
    (.call "#sliceDesc" [.name "b", .num 4, .num 20]) i j)
    (false, false) ([], [], 0, pre)).2.2.2.2

/-- Invalid numeric ranges retain their false guard before offset arithmetic. -/
example : run (.num 8) (.num 2) =
    pre ++ #[.require (.bool false), .require (.binop .le (.num 2) (.num 16))] := by
  rfl

/-- Explicit end mode emits both dynamic guards and all four captures. -/
example : (run power (.name "end")).size = pre.size + 6 := by rfl

/-- Implicit end uses outer length, omits the upper guard, and keeps the
nonzero offset capture for the dynamic start. -/
example : (run power (.call "#sliceEnd" [])).size = pre.size + 3 := by rfl

/-- A zero start avoids the ordering guard; explicit end still checks length. -/
example : run (.num 0) (.num 2) =
    pre ++ #[.require (.binop .le (.num 2) (.num 16))] := by rfl

/-- The base length and previously captured bound are fixed operands. -/
example : (bindBound "#slice$t" "b" "s" (.field (.name "b") "length") pre).2 = pre ∧
    (bindBound "#slice$t" "b" "s" (.name "#slice$prior") pre).2 = pre := by
  exact ⟨rfl, rfl⟩

/-- The dynamic ordering guard compares the captured start and end. -/
example : (run power (.name "end"))[3]? =
    some (.require (.binop .le (.name "#slice$t$view$s") (.name "#slice$t$view$e"))) := by
  rfl

/-- The production suffix theorem applies with a nonempty prefix and arbitrary
weights (including all-zero weights), without callback contribution assumptions. -/
example (w : ExprWeights) : AppendBound w pre (run power (.name "end")) 6
    (suffixPotential w "#slice$t" ⟨"b", .num 4, .num 20⟩ power (.name "end")) := by
  exact openWith_suffix w (fun _ _ _ _ => pure none) (fun x => pure x) "t"
    ⟨"b", .num 4, .num 20⟩ power (.name "end") power (.name "end")
    (false, false) (false, false) (false, false)
    ([], [], 0, pre) ([], [], 0, pre) ([], [], 0, pre) rfl rfl

/-- Implicit end charges the actual outer length at arbitrary weights. -/
example (w : ExprWeights) : AppendBound w pre (run power (.call "#sliceEnd" [])) 5
    (suffixPotential w "#slice$t" ⟨"b", .num 4, .num 20⟩ power (.num 16)) := by
  exact openWith_suffix w (fun _ _ _ _ => pure none) (fun x => pure x) "t"
    ⟨"b", .num 4, .num 20⟩ power (.call "#sliceEnd" []) power (.num 16)
    (false, false) (false, false) (false, false)
    ([], [], 0, pre) ([], [], 0, pre) ([], [], 0, pre) rfl rfl

end Solidity.Examples.ElabTotal.MeasureV3SlicePrelude
