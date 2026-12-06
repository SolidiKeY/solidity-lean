import Solidity.Correctness.Elab.KnotStable.HoistConditional

/-! Kernel controls using the production knot bodies, with bounded unfolding
only in this example module. No successful final-result hypothesis is supplied. -/
namespace Solidity.Examples.ElabTotal.HoistSliceCopyEntry
open Solidity Semantics ElabAgree ElabAgree.HoistConditional

private def C0 : Contract := { vars := [] }
private abbrev Knot0 := DecodeKnot C0
private def unfoldKnot : Nat → Knot0
  | 0 => fun _ => throw "control recursion exhausted"
  | n + 1 => knotF C0 (unfoldKnot n)
private def view : RawExpr := .call "#sliceDesc" [.name "input", .num 0, .num 1]
private def request : ElabV2.Call := .hoist (.call "#sliceCopy" [view])
private def sc : ElabScope := { funs := [] }
private def source (E : Ty) : ECtx := [("input", .mem (.array E))]
private def rank (_ : ElabV2.Call) (_ : ElabScope) : Nat := 0

/-- The actual supported primitive element producer emits the source-to-target
assignment used by the copy block, preserving its incoming state and memo. -/
theorem supported_element_copy :
    sliceElementCopy (.prim .uint) []
      (.index (.name "input") (sliceAdd (.num 0) (.name "se2")))
      (.index (.name "mv3") (.name "se2")) sc (source (.prim .uint), 4) {} =
      .ok (([.assign (.index (.name "mv3") (.name "se2"))
        (.index (.name "input") (.name "se2"))], (source (.prim .uint), 4)), {}) := by
  rfl

-- Evaluator regression for the complete production entry. The kernel control
-- above certifies the element producer; this guard additionally checks the full
-- finite unfolding reaches a nonempty program and its allocated result name.
#guard match knotF C0 (unfoldKnot 3) request sc (source (.prim .uint), 0) {} with
  | .ok (((program, .name x), (_, counter)), _) =>
      !program.isEmpty && x == toString (Var.fresh "mv" 3) && counter ≥ 4
  | _ => false

/-- The delivered theorem applies to the real supported entry and preserves
its complete result, including program, locals, counter and memo. -/
theorem supported_cut_agreement :
    knotF C0 (unfoldKnot 3) request sc (source (.prim .uint), 0) {} =
      knotF C0 (ElabV2.cut rank 1 (unfoldKnot 3)) request sc
        (source (.prim .uint), 0) {} := by
  apply sliceCopy_entry_cut_run
  · unfold SlicePreludeBelow
    intros
    exact Nat.zero_lt_succ 0
  · unfold SliceCopyBodyBelow
    intros
    exact Nat.zero_lt_succ 0

/-- Cutting the first reached copy-block statement at equality refuses: the
strict decrease cannot be replaced by a non-strict bound. -/
theorem supported_empty_cut :
    knotF C0 (ElabV2.cut rank 0 (unfoldKnot 3)) request sc
      (source (.prim .uint), 0) {} = .error "" := by
  conv => lhs; whnf
  rw [synth]
  rfl

/-- A dynamic reference row reaches the production unsupported-copy boundary
before any generated block callback, even under an empty cut. -/
theorem reference_refusal :
    knotF C0 (ElabV2.cut rank 0 (unfoldKnot 3)) request sc
      (source (.ref (.array (.prim .uint))), 0) {} =
      .error "sliceReferenceCopyUnsupported: a slice reference element needs a fixed primitive row; other reference shapes are refused" := by
  conv => lhs; whnf
  rw [synth]
  rfl

end Solidity.Examples.ElabTotal.HoistSliceCopyEntry
