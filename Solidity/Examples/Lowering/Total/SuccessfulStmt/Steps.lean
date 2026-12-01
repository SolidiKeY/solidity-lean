import Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt.Steps

/-! Executable checks of Source inference and local-context threading.
These are model checks, not producer completeness or EVM validation. -/
namespace Solidity.Examples.Lowering.Total.SuccessfulStmt.Steps
open Source
open Correctness.Lowering.Total.Decode.SuccessfulStmt

private def C : Ctx := { env := (Syn.unit .nil).env, scope := none, locals := [] }
private def uint : Syn .typeName := .elem (.int false 256 (by decide))
private def decl : Syn .simple := .declVar (.varDecl uint none "x") .none
private def init : Syn .simple := .declVar (.varDecl uint none "x") (.some (.lit (.num (.dec 1 0 0))))
private def test : Syn .expr := .order .lt (.ident "x") (.lit (.num (.dec 3 0 0)))
private def update : Syn .expr := .unarySuffix .inc (.ident "x")
private def locals {k : SCtx} (n : Nat) (L : List (String × STy)) (s : Syn (.stmt k)) :=
  (StmtD.inferN n C L s).map (·.1)
private def sameLocals (actual expected : Option (List (String × STy))) : Bool :=
  match actual, expected with
  | none, none => true
  | some xs, some ys => xs.map Prod.fst == ys.map Prod.fst &&
      STy.sameList (xs.map Prod.snd) (ys.map Prod.snd)
  | _, _ => false
private def empty {k : SCtx} : Syn (.stmt k) := .blockStmt (.block .nil)

#guard sameLocals (locals 1 [] (.simpleStmt decl : Syn (.stmt ⟨false, false⟩))) (some [("x", .int IntTy.u256)])
#guard sameLocals (locals 1 [] (.simpleStmt init : Syn (.stmt ⟨false, false⟩))) (some [("x", .int IntTy.u256)])
#guard sameLocals (locals 1 [("x", .int IntTy.u256)] (.simpleStmt (.exprStmt update) : Syn (.stmt ⟨false, false⟩))) (some [("x", .int IntTy.u256)])
-- The initializer's declaration is visible to condition, update and body, then discarded.
#guard sameLocals (locals 4 [] (.forStmt (.some init) (.some test) (.some update) (.simpleStmt (.exprStmt update)) : Syn (.stmt ⟨false, false⟩))) (some [])
#guard sameLocals (locals 4 [] (.forStmt .none (.some test) (.some update) empty : Syn (.stmt ⟨false, false⟩))) (none)
#guard sameLocals (locals 4 [] (.forStmt .none .none .none empty : Syn (.stmt ⟨false, false⟩))) (some [])
#guard sameLocals (locals 4 [("x", .int IntTy.u256)] (.forStmt .none .none (.some update) empty : Syn (.stmt ⟨false, false⟩))) (some [("x", .int IntTy.u256)])
#guard sameLocals (locals 4 [("x", .int IntTy.u256)] (.forStmt (.some (.exprStmt update)) (.some test) .none empty : Syn (.stmt ⟨false, false⟩))) (some [("x", .int IntTy.u256)])
#guard sameLocals (locals 4 [("x", .int IntTy.u256)] (.forStmt .none .none (.some (.assign .assign (.ident "x") (.lit (.num (.dec 2 0 0))))) empty : Syn (.stmt ⟨false, false⟩))) (some [("x", .int IntTy.u256)])
#guard sameLocals (locals 4 [("x", .int IntTy.u256)] (.forStmt .none .none (.some (.assign .add (.ident "x") (.lit (.num (.dec 2 0 0))))) empty : Syn (.stmt ⟨false, false⟩))) (some [("x", .int IntTy.u256)])
-- Block-local declarations do not escape, while consecutive items see them.
#guard sameLocals (locals 5 [] (.blockStmt (.block (.cons (.stmtItem (.simpleStmt init)) (.cons (.stmtItem (.simpleStmt (.exprStmt update))) .nil))) : Syn (.stmt ⟨false, false⟩))) (some [])
#guard sameLocals (locals 4 [] (.ifStmt (.lit (.bool true)) empty .none : Syn (.stmt ⟨false, false⟩))) (some [])
#guard sameLocals (locals 4 [] (.ifStmt (.lit (.bool false)) empty (.some empty) : Syn (.stmt ⟨false, false⟩))) (some [])
#guard sameLocals (locals 4 [] (.whileStmt (.lit (.bool true)) .breakStmt : Syn (.stmt ⟨false, false⟩))) (some [])
#guard sameLocals (locals 4 [] (.doWhile .continueStmt (.lit (.bool false)) : Syn (.stmt ⟨false, false⟩))) (some [])
#guard sameLocals (locals 1 [] (.returnStmt .none : Syn (.stmt ⟨false, false⟩))) (some [])
#guard sameLocals (locals 0 [] (.returnStmt .none : Syn (.stmt ⟨false, false⟩))) (none)
-- Scalar and tuple-valued return dispatch use the expression/slot inferences.
#guard (StmtD.inferN 1 { C with rets := [.bool] } []
  (.returnStmt (.some (.lit (.bool true))) : Syn (.stmt ⟨false, false⟩))).isSome
#guard (StmtD.inferN 1 { C with rets := [.bool, .bool] } []
  (.returnStmt (.some (.tuple (.some (.lit (.bool true)))
    (.cons (.some (.lit (.bool false))) .nil))) : Syn (.stmt ⟨false, false⟩))).isSome
-- Unchecked is nested inside a checked block; its locals do not reach the tail.
private def uncheckedDecl : Syn (.list (.item ⟨false, false⟩)) :=
  .cons (.uncheckedItem (.block (.cons (.stmtItem (.simpleStmt init)) .nil)))
    (.cons (.stmtItem (.simpleStmt (.exprStmt update))) .nil)
#guard sameLocals ((ItemsD.inferN 5 C [] uncheckedDecl).map (·.1)) (none)
#guard sameLocals ((ItemsD.inferN 5 C [("x", .int IntTy.u256)] uncheckedDecl).map (·.1)) (some [("x", .int IntTy.u256)])

/-- Kernel-checked applications also exercise the public one-step interfaces. -/
private abbrev InfersAs {k : SCtx} (n : Nat) (C : Ctx) (L : List (String × STy))
    (s : Syn (.stmt k)) (L' : List (String × STy)) :=
  ∃ d, StmtD.inferN n C L s = some ⟨L', d⟩

example : InfersAs 1 C [] (.simpleStmt decl : Syn (.stmt ⟨false, false⟩))
    [("x", .int IntTy.u256)] := ⟨_, inferN_simple (inferSimple_decl rfl rfl)⟩
example : InfersAs 1 C [] (.simpleStmt init : Syn (.stmt ⟨false, false⟩))
    [("x", .int IntTy.u256)] := ⟨_, inferN_simple (inferSimple_declInit rfl rfl rfl rfl)⟩
example : InfersAs 1 C [("x", .int IntTy.u256)]
    (.simpleStmt (.exprStmt update) : Syn (.stmt ⟨false, false⟩)) [("x", .int IntTy.u256)] :=
  ⟨_, inferN_simple (inferSimple_expr rfl rfl)⟩
example : InfersAs 1 { C with inModifier := true } []
    (.simpleStmt (.exprStmt (.ident "_")) : Syn (.stmt ⟨false, false⟩)) [] :=
  ⟨_, inferN_simple (inferSimple_placeholder rfl)⟩
example : InfersAs 2 C [] (empty : Syn (.stmt ⟨false, false⟩)) [] :=
  ⟨_, inferN_block inferItems_nil⟩
example : InfersAs 3 C [] (.ifStmt (.lit (.bool true)) empty .none : Syn (.stmt ⟨false, false⟩)) [] :=
  ⟨_, inferN_ifThen rfl rfl rfl⟩
example : InfersAs 3 C [] (.ifStmt (.lit (.bool true)) empty (.some empty) : Syn (.stmt ⟨false, false⟩)) [] :=
  ⟨_, inferN_ifElse rfl rfl rfl rfl rfl⟩
example : InfersAs 2 C [] (.whileStmt (.lit (.bool true)) .breakStmt : Syn (.stmt ⟨false, false⟩)) [] :=
  ⟨_, inferN_while rfl rfl inferN_break⟩
example : InfersAs 2 C [] (.doWhile .continueStmt (.lit (.bool false)) : Syn (.stmt ⟨false, false⟩)) [] :=
  ⟨_, inferN_doWhile rfl rfl inferN_continue⟩
example : InfersAs 2 C [] (.forStmt .none .none .none .breakStmt : Syn (.stmt ⟨false, false⟩)) [] :=
  ⟨_, inferN_for inferOptCond_none inferOptExpr_none rfl inferN_break⟩
example : InfersAs 2 C [("x", .int IntTy.u256)]
    (.forStmt .none (.some test) (.some update) .breakStmt : Syn (.stmt ⟨false, false⟩))
    [("x", .int IntTy.u256)] :=
  ⟨_, inferN_for (inferOptCond_some rfl) (inferOptExpr_some rfl) rfl inferN_break⟩
example : InfersAs 2 C []
    (.forStmt (.some init) (.some test) (.some update) .breakStmt : Syn (.stmt ⟨false, false⟩)) [] :=
  ⟨_, inferN_forInit (inferSimple_declInit rfl rfl rfl rfl)
    (inferOptCond_some rfl) (inferOptExpr_some rfl) rfl inferN_break⟩
example : InfersAs 1 C [] (.returnStmt .none : Syn (.stmt ⟨false, false⟩)) [] :=
  ⟨_, inferN_return rfl⟩
example : InfersAs 1 { C with rets := [.bool] } []
    (.returnStmt (.some (.lit (.bool true))) : Syn (.stmt ⟨false, false⟩)) [] :=
  ⟨_, inferN_returnExpr (inferReturn_single (by intro a es h; cases h) (inferSingle rfl rfl rfl))⟩
example : InfersAs 1 { C with rets := [.bool, .bool] } []
    (.returnStmt (.some (.tuple (.some (.lit (.bool true)))
      (.cons (.some (.lit (.bool false))) .nil))) : Syn (.stmt ⟨false, false⟩)) [] :=
  ⟨_, inferN_returnExpr (inferReturn_tuple rfl rfl rfl)⟩
example : ∃ d, ItemsD.inferN 3 C []
    (.cons (.stmtItem (.simpleStmt init))
      (.cons (.stmtItem (.simpleStmt (.exprStmt update))) .nil) : Syn (.list (.item ⟨false, false⟩))) =
      some ⟨[("x", .int IntTy.u256)], d⟩ := ⟨_, inferItems_stmt rfl rfl⟩
example : ∃ d, ItemsD.inferN 3 C []
    (.cons (.uncheckedItem (.block (.cons (.stmtItem (.simpleStmt init)) .nil))) .nil :
      Syn (.list (.item ⟨false, false⟩))) = some ⟨[], d⟩ := ⟨_, inferItems_unchecked rfl inferItems_nil⟩

-- Builtin abrupt calls use the same expression-statement equation.
example : InfersAs 1 C []
    (.simpleStmt (.exprStmt (.call (.ident "require")
      (.positional (.cons (.lit (.bool true)) .nil)))) : Syn (.stmt ⟨false, false⟩)) [] :=
  ⟨_, inferN_simple (inferSimple_expr rfl rfl)⟩
example : InfersAs 1 C []
    (.simpleStmt (.exprStmt (.call (.ident "assert")
      (.positional (.cons (.lit (.bool true)) .nil)))) : Syn (.stmt ⟨false, false⟩)) [] :=
  ⟨_, inferN_simple (inferSimple_expr rfl rfl)⟩
example : InfersAs 1 C []
    (.simpleStmt (.exprStmt (.call (.ident "revert") (.positional .nil))) :
      Syn (.stmt ⟨false, false⟩)) [] :=
  ⟨_, inferN_simple (inferSimple_expr rfl rfl)⟩

-- An uninitialized declaration also extends all three for-loop child contexts.
example : InfersAs 2 C []
    (.forStmt (.some decl) (.some test) (.some update) .continueStmt :
      Syn (.stmt ⟨false, false⟩)) [] :=
  ⟨_, inferN_forInit (inferSimple_decl rfl rfl)
    (inferOptCond_some rfl) (inferOptExpr_some rfl) rfl inferN_continue⟩

-- Prefix updates and suffix decrement share the generic optional-expression fact.
example (op : PrefixOp) (h : op = .inc ∨ op = .dec) : InfersAs 2 C []
    (.forStmt (.some init) .none (.some (.unaryPrefix op (.ident "x"))) .breakStmt :
      Syn (.stmt ⟨false, false⟩)) [] := by
  rcases h with rfl | rfl <;>
    exact ⟨_, inferN_forInit (inferSimple_declInit rfl rfl rfl rfl)
      inferOptCond_none (inferOptExpr_some rfl) rfl inferN_break⟩
example : InfersAs 2 C []
    (.forStmt (.some init) .none (.some (.unarySuffix .dec (.ident "x"))) .breakStmt :
      Syn (.stmt ⟨false, false⟩)) [] :=
  ⟨_, inferN_forInit (inferSimple_declInit rfl rfl rfl rfl)
    inferOptCond_none (inferOptExpr_some rfl) rfl inferN_break⟩

-- Unchecked nested in a loop retains loop permission and discards its local x.
example : InfersAs 6 C []
    (.whileStmt (.lit (.bool true)) (.blockStmt (.block
      (.cons (.uncheckedItem (.block
        (.cons (.stmtItem (.simpleStmt init)) (.cons (.stmtItem .continueStmt) .nil))))
        (.cons (.stmtItem .breakStmt) .nil)))) : Syn (.stmt ⟨false, false⟩)) [] :=
  ⟨_, inferN_while rfl rfl (inferN_block
    (inferItems_unchecked (inferItems_stmt rfl (inferItems_stmt inferN_continue inferItems_nil))
      (inferItems_stmt inferN_break inferItems_nil)))⟩

end Solidity.Examples.Lowering.Total.SuccessfulStmt.Steps
