import Solidity.Correctness.Lowering.Total.Decode.SuccessfulStmt.Steps.Abrupt

/-! Model controls for abrupt inference. Executable rejection checks complement
exact exported equations; none establish compiler or external EVM correctness. -/
namespace Solidity.Examples.Lowering.Total.SuccessfulStmt.Steps.Abrupt
open Source
open Correctness.Lowering.Total.Decode.SuccessfulStmt

private def event : Syn (.part false) :=
  .event "E" (.cons (.eventParam (.elem .bool) false none) .nil) false
private def error : Syn (.part false) := .error "E" .nil
private def context (parts : Syn (.list (.part false))) : Ctx :=
  { env := (Syn.unit (.cons (.contract false "C" .none .nil parts) .nil)).env,
    scope := some "C", locals := [] }
private def C := context (.cons event (.cons error .nil))
private def yes : Syn .expr := .lit (.bool true)
private def args : Syn (.list .expr) := .cons yes .nil
private def emit : Syn (.stmt .body) := .emit (.ident "E") (.positional args)
private def revert : Syn (.stmt .body) := .revert (.ident "E") (.positional .nil)

-- Same name, different declaration kinds and signatures: each selects its own kind.
#guard (StmtD.inferN 1 C [] emit).isSome
#guard (StmtD.inferN 1 C [] revert).isSome
#guard !(StmtD.inferN 0 C [] emit).isSome
#guard !(StmtD.inferN 0 C [] revert).isSome
#guard !(StmtD.inferN 1 C [] (.emit (.ident "E") (.positional .nil) : Syn (.stmt .body))).isSome
#guard !(StmtD.inferN 1 C [] (.revert (.ident "E") (.positional args) : Syn (.stmt .body))).isSome
#guard !(StmtD.inferN 1 C [] (.emit (.ident "missing") (.positional args) : Syn (.stmt .body))).isSome
#guard !(StmtD.inferN 1 C [] (.emit (.ident "E")
  (.positional (.cons (.ident "missing") .nil)) : Syn (.stmt .body))).isSome
#guard !(StmtD.inferN 1 (context (.cons event (.cons event .nil))) [] emit).isSome
#guard !(StmtD.inferN 1 (context (.cons error (.cons error .nil))) [] revert).isSome

-- Filtering among multiple same-name declarations must leave exactly one candidate.
private def event0 : Syn (.part false) := .event "E" .nil false
private def error1 : Syn (.part false) :=
  .error "E" (.cons (.errorParam (.elem .bool) none) .nil)
#guard (StmtD.inferN 1 (context (.cons event0 (.cons event .nil))) [] emit).isSome
#guard (StmtD.inferN 1 (context (.cons error1 (.cons error .nil))) [] revert).isSome
#guard !(StmtD.inferN 1 C [] (.emit (.ident "E")
  (.positional (.cons (.lit (.num (.dec 1 0 0))) .nil)) : Syn (.stmt .body))).isSome
#guard !(StmtD.inferN 1 C [] (.revert (.ident "E")
  (.positional (.cons (.ident "missing") .nil)) : Syn (.stmt .body))).isSome

-- Exact results, including the derivation and unchanged locals, use the exports.
example {C : Ctx} {L : List (String × STy)} {n : Nat} {ev : String}
    {as : Syn (.list .expr)} {σs : List STy} {da : TypedArgs (C.at L) as σs} {d : Decl}
    (ha : TypedArgs.infer (C.at L) as = some ⟨σs, da⟩)
    (hf : ((C.at L).declsOf .event ev).filter
      (·.fitsParams C.env C.isBase C.mapFree σs) = [d]) :
    StmtD.inferN (n + 1) C (k := .body) L (.emit (.ident ev) (.positional as)) =
      some ⟨L, .emit da hf⟩ := inferN_emit ha hf

example {C : Ctx} {L : List (String × STy)} {n : Nat} {er : String}
    {as : Syn (.list .expr)} {σs : List STy} {da : TypedArgs (C.at L) as σs} {d : Decl}
    (ha : TypedArgs.infer (C.at L) as = some ⟨σs, da⟩)
    (hf : ((C.at L).declsOf .error er).filter
      (·.fitsParams C.env C.isBase C.mapFree σs) = [d]) :
    StmtD.inferN (n + 1) C (k := .body) L (.revert (.ident er) (.positional as)) =
      some ⟨L, .revertError da hf⟩ := inferN_revertError ha hf

private def body (other : String := "data") : Syn (.list .yulStmt) :=
  .cons (.yulExprStmt (.yulCall "revert" (.cons (.yulCall "add" (.cons
    (.yulPath "data" []) (.cons (.yulLit (.dec 32)) .nil))) (.cons (.yulCall "mload"
    (.cons (.yulPath other []) .nil)) .nil)))) .nil
private def locals : List (String × STy) := [("other", .bool), ("data", .bytes .memory)]

-- Resolution must preserve the actual index (one here), and bytes must be in memory.
example : StmtD.inferN 1 C (k := .body) locals (.assembly false ["memory-safe"] (body)) =
    some ⟨locals, .rethrow (d := "data") (i := 1) (by rfl) (by rfl) (by rfl) (by rfl)⟩ :=
  inferN_rethrow (d := "data") (i := 1) (by rfl) (by rfl) (by rfl) (by rfl)
#guard !(StmtD.inferN 1 C (k := .body) [] (.assembly false [] (body))).isSome
#guard !(StmtD.inferN 1 C (k := .body) [("data", .bytes .storage)]
  (.assembly false [] (body))).isSome
#guard !(StmtD.inferN 1 C (k := .body) [("data", .bool)]
  (.assembly false [] (body))).isSome
#guard !(StmtD.inferN 1 C (k := .body) locals (.assembly true [] (body))).isSome
#guard !(StmtD.inferN 1 C (k := .body) locals (.assembly false [] (body "other"))).isSome

private def goodTail : Syn (.list (.opt .expr)) := .cons (.some yes) .nil
private def badTail : Syn (.list (.opt .expr)) := .cons (.some (.ident "missing")) .nil

example : StmtD.inferReturn { C with rets := [.bool] } (k := .body) [] (.tuple (.some (.ident "missing")) goodTail) =
    StmtD.inferSingle { C with rets := [.bool] } [] (.tuple (.some (.ident "missing")) goodTail) :=
  inferReturn_tupleHeadFailure (by rfl)
example : StmtD.inferReturn { C with rets := [.bool] } (k := .body) [] (.tuple (.some yes) badTail) =
    StmtD.inferSingle { C with rets := [.bool] } [] (.tuple (.some yes) badTail) :=
  inferReturn_tupleTailFailure (by rfl)
-- Both failures also work when the other child fails; no successful child is assumed.
example : StmtD.inferReturn { C with rets := [.bool] } (k := .body) [] (.tuple (.some (.ident "missing")) badTail) =
    StmtD.inferSingle { C with rets := [.bool] } [] (.tuple (.some (.ident "missing")) badTail) :=
  inferReturn_tupleTailFailure (by rfl)
#guard !(StmtD.inferSingle { C with rets := [.bool] } (k := .body) []
  (.tuple (.some (.ident "missing")) goodTail)).isSome
#guard !(StmtD.inferReturn { C with rets := [.bool] } (k := .body) []
  (.tuple (.some (.ident "missing")) goodTail)).isSome
#guard !(StmtD.inferSingle { C with rets := [.bool] } (k := .body) []
  (.tuple (.some yes) badTail)).isSome
#guard !(StmtD.inferReturn { C with rets := [.bool] } (k := .body) []
  (.tuple (.some yes) badTail)).isSome

#print axioms inferN_emit
#print axioms inferN_revertError
#print axioms inferN_rethrow
#print axioms inferReturn_tupleHeadFailure
#print axioms inferReturn_tupleTailFailure
end Solidity.Examples.Lowering.Total.SuccessfulStmt.Steps.Abrupt
