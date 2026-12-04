import Solidity.Correctness.Lowering.Total.Decode.LexicalScope
import Solidity.Frontend.Checked.Print

/-!
# Lexical-scope inference controls

Kernel-checked Source syntax and inference, not event/refinement proofs or
external Solidity/EVM tests. In particular no equality of execution horizons
is inferred from the extra Source block nodes.
-/
namespace Solidity.Examples.Lowering.Total.LexicalScope
open Source
open Correctness.Lowering.Total

private def C : Source.Ctx :=
  { env := (Syn.unit .nil).env, scope := none, locals := [] }
private def outer : List (String × STy) := [("outside", .bool), ("counter", .int IntTy.u256)]
private def decl {k : SCtx} : Syn (.stmt k) :=
  .simpleStmt (.declVar (.varDecl (.elem .bool) none "inside") (.some (.ident "outside")))
private def braced {k : SCtx} : Syn (.stmt k) :=
  .blockStmt (.block (.cons (.stmtItem decl) .nil))
private def test : Syn .expr := .ident "outside"
private def init : Syn (.opt .simple) :=
  .some (.declVar (.varDecl (.elem Decode.uintElem) none "i") (.some (Decode.num 0)))
private def guard : Syn (.opt .expr) := .some (.order .lt (.ident "i") (.ident "counter"))
private def post : Syn (.opt .expr) := .some (.unarySuffix .inc (.ident "i"))

/-- `bool inside = outside;` retains its name, type, initializer and outer locals. -/
theorem declaration_locals :
    (StmtD.infer C outer (decl (k := .body))).map (·.1) =
      some (("inside", .bool) :: outer) := by rfl

/-- `{ bool inside = outside; }` discards only the inner binding at the boundary. -/
theorem block_locals : (StmtD.infer C outer (braced (k := .body))).map (·.1) = some outer := by rfl

/-- Every originally unbraced declaration control is refused. -/
theorem unbraced_refused :
    StmtD.infer C outer (.ifStmt test decl .none : Syn (.stmt .body)) = none ∧
    StmtD.infer C outer (.ifStmt test braced (.some decl) : Syn (.stmt .body)) = none ∧
    StmtD.infer C outer (.whileStmt test decl : Syn (.stmt .body)) = none ∧
    StmtD.infer C outer (.doWhile decl test : Syn (.stmt .body)) = none ∧
    StmtD.infer C outer (.forStmt .none .none .none decl : Syn (.stmt .body)) = none ∧
    StmtD.infer C outer (.forStmt init guard post decl : Syn (.stmt .body)) = none := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Both if arms and every loop body infer with the outer context intact after repair. -/
theorem scoped_accepted :
    (StmtD.infer C outer (Decode.LexicalScope.stmt (.ifStmt test decl (.some decl) : Syn (.stmt .body)))).map (·.1) = some outer ∧
    (StmtD.infer C outer (Decode.LexicalScope.stmt (.whileStmt test decl : Syn (.stmt .body)))).map (·.1) = some outer ∧
    (StmtD.infer C outer (Decode.LexicalScope.stmt (.doWhile decl test : Syn (.stmt .body)))).map (·.1) = some outer ∧
    (StmtD.infer C outer (Decode.LexicalScope.stmt (.forStmt .none .none .none decl : Syn (.stmt .body)))).map (·.1) = some outer ∧
    (StmtD.infer C outer (Decode.LexicalScope.stmt (.forStmt init guard post decl : Syn (.stmt .body)))).map (·.1) = some outer := by
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private def rawDecl : RawStmt := .decl (.named "bool") "inside" (some (.name "outside"))
private def rawNested : List RawStmt :=
  [.block [.unchecked [
    .ite (.name "outside")
      [.whileLoop {} (.name "outside") [rawDecl]]
      [.forLoop {} [.decl (.named "uint") "i" (some (.num 0))]
        (some (.binop .lt (.name "i") (.name "counter"))) [.incDec .postInc (.name "i")]
        [.doWhile {} [.ite (.name "outside") [rawDecl] [rawDecl]] (.name "outside")]],
    rawDecl]]]

private def checkedLocals (ss : List RawStmt) : Option (List (String × STy)) := do
  let b ← Decode.LexicalScope.spellItems .body ss
  let d ← ItemsD.infer C outer b
  pure d.1

/-- Nested `block/unchecked/if/while/for/do/if` repairs both branches recursively. -/
theorem nested_accepted : checkedLocals rawNested = some outer := by rfl

/-- The frozen spelling really is refused for the same nested program. -/
theorem nested_old_refused :
    ((Decode.items .body rawNested).bind fun b => (ItemsD.infer C outer b).map (·.1)) = none := by rfl

/-- Ordinary non-declaration controls and their existing nested blocks stay exact. -/
theorem ordinary_unchanged :
    Decode.LexicalScope.spellItems .body
      [.ite (.name "outside") [.assign (.name "outside") (.bool false)]
          [.block [.assign (.name "outside") (.bool true)]],
       .whileLoop {} (.name "outside") [.incDec .postInc (.name "counter")],
       .doWhile {} [.incDec .postDec (.name "counter")] (.name "outside"),
       .forLoop {} [] none [] [.brk]] =
    Decode.items .body
      [.ite (.name "outside") [.assign (.name "outside") (.bool false)]
          [.block [.assign (.name "outside") (.bool true)]],
       .whileLoop {} (.name "outside") [.incDec .postInc (.name "counter")],
       .doWhile {} [.incDec .postDec (.name "counter")] (.name "outside"),
       .forLoop {} [] none [] [.brk]] := by rfl

/-- An unrelated refusal is retained: nested unchecked remains unsupported. -/
theorem nested_unchecked_refused :
    Decode.LexicalScope.spellItems .body [.unchecked [.unchecked [rawDecl]]] = none := by rfl

/-- The lowered model loop uses the same braced while spelling. -/
theorem lowered_loop_spelling :
    Decode.LexicalScope.spellStmt .body (.loop {} (.name "outside") [rawDecl]) =
      some (.whileStmt test braced) := by rfl

private def outerElse : Syn (.stmt .body) :=
  .ifStmt test (.ifStmt test (.returnStmt .none) .none) (.some (.returnStmt .none))
private def innerElse : Syn (.stmt .body) :=
  .ifStmt test (.ifStmt test (.returnStmt .none) (.some (.returnStmt .none))) .none

/-- H3765: distinct branch associations have identical landed Source token yields.
Both old Source trees typecheck and therefore must stay exact here. Thus this
repair cannot also establish a uniquely associated token roundtrip. More scope
spelling/producer evidence belongs to the downstream full-domain obligation. -/
theorem branch_association_obstruction :
    outerElse ≠ innerElse ∧
    (∃ ts, outerElse.toks [] = some ts ∧ innerElse.toks [] = some ts) ∧
    (StmtD.infer C outer outerElse).map (·.1) = some outer ∧
    (StmtD.infer C outer innerElse).map (·.1) = some outer ∧
    Decode.LexicalScope.stmt outerElse = outerElse ∧
    Decode.LexicalScope.stmt innerElse = innerElse := by
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl⟩
  · intro h
    cases h
  · exact ⟨_, rfl, rfl⟩

end Solidity.Examples.Lowering.Total.LexicalScope
