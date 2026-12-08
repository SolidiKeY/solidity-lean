import Solidity.Syntax.Elab.MeasureV3.StructLiterals

/-! Kernel-checked exact callback shapes and bounds for both evaluation orders.
The downstream production reference is read-only and is not imported. -/
namespace Solidity.Examples.ElabTotal.MeasureV3.StructLiterals

open Solidity Semantics ElabV3 ElabV3.StructLiterals

/-- The primitive callback preserves the exact nominal type and initializer. -/
example (n y : String) (p : PrimTy) (m : Name) (a : RawExpr) :
    capture n ((m, .prim p), a) y =
      .decl (rawTyW (structWidths n) (.prim p) m) y (some a) := rfl

/-- The reference callback preserves the exact nominal type and initializer. -/
example (n y : String) (t : RefTy) (m : Name) (a : RawExpr) :
    capture n ((m, .ref t), a) y =
      .declMemory (rawTyW (structWidths n) (.ref t) m) y (some a) := rfl

/-- A primitive member capture preserves its nominal width and non-atomic initializer. -/
example (w : ExprWeights) (a0 : RawExpr) (y : String) :
    potential w (.decl (rawTyW (structWidths "Packed") (.prim .uint) "a") y
      (some (.binop .add a0 (.num 1)))) = exprPotential w (.binop .add a0 (.num 1)) ∧
    nodes (.decl (rawTyW (structWidths "Packed") (.prim .uint) "a") y
      (some (.binop .add a0 (.num 1)))) = a0.nodes + 2 := by
  have h := capture_exact w "Packed" ("a", .prim .uint) (.binop .add a0 (.num 1)) y
  constructor
  · exact h.2.1
  · simp only [nodes, RawStmt.flatMapDeep, RawStmt.exprs, Option.toList,
      List.append_nil, RawExpr.nodesList, RawExpr.nodes]
    omega

/-- `Token memory token = mkToken(v)`: the call initializer remains charged. -/
example (w : ExprWeights) (n y : String) (v : RawExpr) :
    Leaf (.declMemory (rawTyW (structWidths n) (.ref (.struct "Token")) "token") y
      (some (.call "mkToken" [v]))) ∧
    potential w (.declMemory (rawTyW (structWidths n) (.ref (.struct "Token")) "token") y
      (some (.call "mkToken" [v]))) = w.call "mkToken" + exprPotential w v := by
  have h := capture_exact w n ("token", .ref (.struct "Token")) (.call "mkToken" [v]) y
  exact ⟨h.1, by simpa only [exprPotential, exprPotentials, Nat.max_zero] using h.2.1⟩

/-- Direct writes retain a reference member's original initializer at position one. -/
example (w : ExprWeights) (C : Contract) (f x : String) (a b : RawExpr)
    (fields : C.structFields f = [("balance", .prim .uint), ("token", .ref (.struct "Token"))]) :
    (writes C f [a, b] x)[2]? = some (.assign (.field (.name x) "token") b) ∧
    ∀ s ∈ writes C f [a, b] x,
      nodes s ≤ 2 + RawExpr.nodesList [a, b] ∧
      potential w s ≤ max (w.unary + w.atom) (exprPotentials w [a, b]) := by
  constructor
  · apply write_at C f x [a, b] 1 ("token", .ref (.struct "Token")) b
    · simp only [fields]; rfl
    · rfl
  · intro s hs
    have h := writes_bounds w C f x [a, b] s hs
    exact ⟨h.2.2, h.2.1⟩

/-- The direct route's actual statements satisfy the strict reserve projection. -/
example (w : ExprWeights) (C : Contract) (f x : String) (args : List RawExpr)
    (reserve : 1 + w.unary + w.atom < w.call f) (s : RawStmt)
    (hs : s ∈ writes C f args x) :
    CalleeKernel.stmtWeight s + potential w s < exprPotential w (.call f args) :=
  writes_budget w C f x args s hs reserve

/-- Source-order capture writes `se`, then `mv`, using arbitrary fresh spellings;
the second final write has the same source position and a three-node bound. -/
example (w : ExprWeights) (C : Contract) (n f x se mv : String) (a b : RawExpr)
    (fields : C.structFields f = [("balance", .prim .uint), ("token", .ref (.struct "Token"))])
    (reserve : 1 + w.unary + w.atom < w.call f) :
    (writes C f ([se, mv].map RawExpr.name) x)[2]? =
      some (.assign (.field (.name x) "token") (.name mv)) ∧
    ∀ s ∈ writes C f ([se, mv].map RawExpr.name) x,
      nodes s ≤ 3 ∧ CalleeKernel.stmtWeight s + potential w s < exprPotential w (.call f [a, b]) := by
  constructor
  · exact (captured_write_at w C n f x [a, b] [se, mv] 1
      ("token", .ref (.struct "Token")) b mv (by rw [fields]; rfl) rfl rfl).2.1
  · intro s hs
    exact ⟨(captured_writes_bounds w C f x [se, mv] s hs).2.2,
      captured_writes_budget w C f x [a, b] [se, mv] s hs reserve⟩

/-- Each capture callback spends its own initializer budget before final writes. -/
example (w : ExprWeights) (n f y : String) (fields : List (Name × Ty))
    (args : List RawExpr) (m : Name × Ty) (a : RawExpr)
    (hm : (m, a) ∈ fields.zip args) (reserve : 1 < w.call f) :
    CalleeKernel.stmtWeight (capture n (m, a) y) + potential w (capture n (m, a) y) <
      exprPotential w (.call f args) :=
  capture_budget w n f y fields args m a hm reserve

/-- Allocation also consumes its structural leaf, even with no arguments. -/
example (w : ExprWeights) (f x : String) (reserve : 1 < w.call f) :
    CalleeKernel.stmtWeight (.declMemory (.named f) x none) +
      potential w (.declMemory (.named f) x none) < exprPotential w (.call f []) :=
  allocation_budget w f x [] reserve

/-- Appending the reference capture after the primitive capture preserves order. -/
example (se mv : String) :
    ([se] ++ [mv]).map RawExpr.name = [.name se] ++ [.name mv] :=
  captured_append [se] mv

/-- A completed source-length check lets every captured final callback use the
original argument node bound, via same-index source recovery. -/
example (w : ExprWeights) (C : Contract) (f x : String) (args : List RawExpr)
    (ys : List String) (s : RawStmt) (hlen : (C.structFields f).length = args.length)
    (hs : s ∈ writes C f (ys.map RawExpr.name) x) :
    nodes s ≤ 2 + RawExpr.nodesList args :=
  (captured_original_bounds w C f x args ys s hlen hs).2.2

end Solidity.Examples.ElabTotal.MeasureV3.StructLiterals
