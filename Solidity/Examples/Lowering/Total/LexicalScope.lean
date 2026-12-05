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

/-- Each originally unbraced declaration control form is refused. -/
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
Both old Source trees typecheck and therefore must stay exact here. The frozen
decoder itself produces the outer-else tree, whose tokens read as the inner-else one. Thus this
repair cannot also establish a uniquely associated token roundtrip. More scope
spelling/producer evidence belongs to the downstream full-domain obligation. -/
theorem branch_association_obstruction :
    outerElse ≠ innerElse ∧
    (∃ ts, outerElse.toks [] = some ts ∧ innerElse.toks [] = some ts) ∧
    (StmtD.infer C outer outerElse).map (·.1) = some outer ∧
    (StmtD.infer C outer innerElse).map (·.1) = some outer ∧
    Decode.LexicalScope.stmt outerElse = outerElse ∧
    Decode.LexicalScope.stmt innerElse = innerElse ∧
    Decode.stmt .body (.ite (.name "outside") [.ite (.name "outside") [.ret none] []]
      [.ret none]) = some outerElse := by
  refine ⟨?_, ?_, rfl, rfl, rfl, rfl, rfl⟩
  · intro h
    cases h
  · exact ⟨_, rfl, rfl⟩

/-- The inferred declaration body satisfies the enclosing control's scope guard. -/
theorem repaired_body_guard : (Decode.LexicalScope.enclose (decl (k := .body))).isDecl = false :=
  Decode.LexicalScope.enclose_not_decl _

/-- The syntax laws compose through nested while/if scopes without changing the guard. -/
theorem nested_while_if_shape :
    Decode.LexicalScope.stmt (.whileStmt test (.ifStmt test decl (.some decl)) : Syn (.stmt .body)) =
      .whileStmt test (.ifStmt test braced (.some braced)) := by
  rw [Decode.LexicalScope.stmt_while, Decode.LexicalScope.stmt_if]
  change Syn.whileStmt test (.ifStmt test (Decode.LexicalScope.enclose decl)
    (.some (Decode.LexicalScope.enclose decl))) = _
  have h : Decode.LexicalScope.enclose (decl (k := ⟨true, false⟩)) = braced :=
    Decode.LexicalScope.enclose_decl
      (.varDecl (.elem .bool) none "inside") (.some (.ident "outside"))
  simp only [h]

/-- For/do-while composition retains the initialized loop's guard and update verbatim. -/
theorem nested_for_do_shape :
    Decode.LexicalScope.stmt (.forStmt init guard post (.doWhile decl test) : Syn (.stmt .body)) =
      .forStmt init guard post (.doWhile braced test) := by
  rw [Decode.LexicalScope.stmt_for, Decode.LexicalScope.stmt_doWhile]
  rfl

private def oldStmt : Syn (.stmt .body) :=
  .whileStmt test (.simpleStmt (.exprStmt (.unarySuffix .inc (.ident "counter"))))
private def oldRaw : RawStmt := .whileLoop {} (.name "outside") [.incDec .postInc (.name "counter")]
private def oldItems : Syn (.list (.item .body)) := .cons (.stmtItem oldStmt) .nil

/-- Consume the preservation interface on an actually inferred ordinary update loop. -/
theorem old_statement_compatibility : ∃ d : StmtInferred C outer oldStmt,
    StmtD.infer C outer oldStmt = some d ∧
    Decode.LexicalScope.stmt oldStmt = oldStmt ∧
    Decode.LexicalScope.spellStmt .body oldRaw = some oldStmt ∧
    HEq (StmtD.inferN 7 C outer (Decode.LexicalScope.stmt oldStmt)) (StmtD.inferN 7 C outer oldStmt) ∧
    HEq (StmtD.infer C outer (Decode.LexicalScope.stmt oldStmt)) (StmtD.infer C outer oldStmt) := by
  obtain ⟨d, hd⟩ : ∃ d, StmtD.infer C outer oldStmt = some d := ⟨_, rfl⟩
  exact ⟨d, hd, Decode.LexicalScope.infer_success_fixed (n := oldStmt.nodes.length + 1) hd,
    Decode.LexicalScope.spellStmt_preserved .body oldRaw rfl d.2,
    Decode.LexicalScope.infer_preserved d.2 7, Decode.LexicalScope.infer_default_preserved d.2⟩

/-- The block interface preserves the same successful decoded loop and its outer locals. -/
theorem old_items_compatibility :
    ∃ d : (L' : List (String × STy)) × ItemsD C outer oldItems L',
      ItemsD.infer C outer oldItems = some d ∧
      Decode.LexicalScope.items oldItems = oldItems ∧
      Decode.LexicalScope.spellItems .body [oldRaw] = some oldItems := by
  obtain ⟨d, hd⟩ : ∃ d, ItemsD.infer C outer oldItems = some d := ⟨_, rfl⟩
  exact ⟨d, hd, Decode.LexicalScope.items_infer_success_fixed
    (n := oldItems.nodes.length + 1) hd,
    Decode.LexicalScope.spellItems_preserved .body [oldRaw] rfl d.2⟩

/-- The scope law derives acceptance at its explicit additional inference budget. -/
theorem declaration_boundary_inference : ∃ d : StmtInferred C outer (decl (k := .body)),
    StmtD.inferN 1 C outer decl = some d ∧
    StmtD.inferN 3 C outer braced = some ⟨outer, Decode.LexicalScope.scopedDerivation d.2⟩ := by
  obtain ⟨d, hd⟩ : ∃ d, StmtD.inferN 1 C outer (decl (k := .body)) = some d := ⟨_, rfl⟩
  exact ⟨d, hd, Decode.LexicalScope.scoped_infer (n := 0) hd⟩

/-- H3765 enclosure ambiguity is instantiated on the named, initialized declaration. -/
theorem declaration_brace_ambiguity :
    (decl (k := .body)) ≠ braced ∧
    Decode.LexicalScope.enclose (decl (k := .body)) = Decode.LexicalScope.enclose braced :=
  Decode.LexicalScope.brace_provenance_obstruction
    (.varDecl (.elem .bool) none "inside") (.some (.ident "outside"))

/-- The raw interface's empty else choice stays absent around an ordinary nested loop. -/
theorem empty_else_retained :
    Decode.LexicalScope.spellStmt .body (.ite (.name "outside") [oldRaw] []) =
      some (.ifStmt test oldStmt .none) :=
  Decode.LexicalScope.empty_else_choice .body (.name "outside") [oldRaw] test oldItems rfl rfl

private theorem bodyDecl {k : SCtx} {L L' : List (String × STy)}
    (d : StmtD C L (braced (k := k)) L') : ∃ L₂, Nonempty (StmtD C L (decl (k := k)) L₂) := by
  cases d with
  | block db => cases db with | stmt dd _ => exact ⟨_, ⟨dd⟩⟩

open Decode.LexicalScope in
/-- The general typing laws rebuild every control form over a declaration body from the
guard, initializer and update derivations of actually inferred programs. -/
theorem control_declarations_typed :
    Nonempty (StmtD C outer (.whileStmt test (enclose decl) : Syn (.stmt .body)) outer) ∧
    Nonempty (StmtD C outer (.doWhile (enclose decl) test : Syn (.stmt .body)) outer) ∧
    Nonempty (StmtD C outer (.ifStmt test (enclose decl) .none : Syn (.stmt .body)) outer) ∧
    Nonempty (StmtD C outer
      (.ifStmt test (enclose decl) (.some (enclose decl)) : Syn (.stmt .body)) outer) ∧
    Nonempty (StmtD C outer
      (.forStmt .none .none .none (enclose decl) : Syn (.stmt .body)) outer) ∧
    Nonempty (StmtD C outer
      (.forStmt init guard post (enclose decl) : Syn (.stmt .body)) outer) := by
  obtain ⟨⟨_, w⟩, _⟩ : ∃ d, StmtD.infer C outer
    (.whileStmt test braced : Syn (.stmt .body)) = some d := ⟨_, rfl⟩
  obtain ⟨⟨_, f⟩, _⟩ : ∃ d, StmtD.infer C outer
    (.forStmt .none .none .none braced : Syn (.stmt .body)) = some d := ⟨_, rfl⟩
  obtain ⟨⟨_, g⟩, _⟩ : ∃ d, StmtD.infer C outer
    (.forStmt init guard post braced : Syn (.stmt .body)) = some d := ⟨_, rfl⟩
  obtain ⟨⟨_, i⟩, _⟩ : ∃ d, StmtD.infer C outer
    (.ifStmt test braced .none : Syn (.stmt .body)) = some d := ⟨_, rfl⟩
  cases w with | whileLoop dc _ ds =>
  cases f with | forLoop fc fp _ fs =>
  cases g with | forInit gi gc gp _ gs =>
  cases i with | ifThen _ _ is =>
  obtain ⟨_, ⟨dd⟩⟩ := bodyDecl ds
  obtain ⟨_, ⟨fd⟩⟩ := bodyDecl fs
  obtain ⟨_, ⟨gd⟩⟩ := bodyDecl gs
  obtain ⟨_, ⟨id⟩⟩ := bodyDecl is
  exact ⟨⟨whileDerivation dc dd⟩, ⟨doWhileDerivation dd dc⟩, ⟨ifThenDerivation dc id⟩,
    ⟨ifElseDerivation dc id id⟩, ⟨forLoopDerivation fc fp fd⟩, ⟨forInitDerivation gi gc gp gd⟩⟩

/-- The enclosed declaration's derivation ends in the outer locals, not in its own. -/
theorem declaration_scope_locals : ∃ d : StmtInferred C outer (decl (k := .body)),
    d.1 = ("inside", .bool) :: outer ∧ (Decode.LexicalScope.encloseDerivation d.2).1 = outer := by
  obtain ⟨d, hd⟩ : ∃ d, StmtD.inferN 1 C outer (decl (k := .body)) = some d := ⟨_, rfl⟩
  refine ⟨d, ?_, Decode.LexicalScope.encloseDerivation_decl_locals d.2 rfl⟩
  cases hd
  rfl

/-- A second pass over the nested repaired program adds no further block, and the
program meets the scope guard at every depth. -/
theorem nested_idempotent_guarded (b : Syn (.list (.item .body)))
    (h : Decode.LexicalScope.spellItems .body rawNested = some b) :
    Decode.LexicalScope.items b = b ∧ Decode.LexicalScope.guarded b = true := by
  simp only [Decode.LexicalScope.spellItems, Option.map_eq_some_iff] at h
  obtain ⟨a, _, rfl⟩ := h
  exact ⟨Decode.LexicalScope.items_idem a, Decode.LexicalScope.items_guarded a⟩

/-- The statement-level laws on a `for` whose `do`-`while` body declares. -/
theorem for_do_idempotent_guarded :
    let s : Syn (.stmt .body) := .forStmt init guard post (.doWhile decl test)
    Decode.LexicalScope.stmt (Decode.LexicalScope.stmt s) = Decode.LexicalScope.stmt s ∧
    Decode.LexicalScope.guarded (Decode.LexicalScope.stmt s) = true :=
  ⟨Decode.LexicalScope.stmt_idem _, Decode.LexicalScope.stmt_guarded _⟩

/-- The frozen spelling of the nested program violates the global scope guard; the
repaired spelling satisfies it at every depth. -/
theorem nested_guard :
    (Decode.items .body rawNested).map Decode.LexicalScope.guarded = some false ∧
    (Decode.LexicalScope.spellItems .body rawNested).map Decode.LexicalScope.guarded =
      some true := ⟨rfl, rfl⟩

end Solidity.Examples.Lowering.Total.LexicalScope
