import Solidity.Correctness.Elab.KnotStable.HoistCallTailDecreasesV2
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Statement

/-! # What version 2 of the call-tail inequalities repairs, and what it does not

The instances behind `RankPotential.dispatch_literal_conflict` and `prepared_length_conflict`
are no longer clauses (the examples). `conversion` and `argument` still conflict with `StmtBounds`
at the output relation `Within`, as `MemberBounds` does (`RankPotential.own_conflict`). Unproved:
`declaredResult` seems to conflict there with `StmtBounds.own` and `CallBounds.memoryChain`
together, at a parent call of a function in scope. No potential is shown to meet version 2
together with the bounds of the other arms. -/
namespace Solidity.ElabAgree.HoistCallTailDecreases.Examples
open Semantics ElabV2 ElabKnotLaws.RankPotential StmtDecreases
variable {C : Contract} {sc : ElabScope} {R : RawExpr → RawExpr → Prop}

/-- `dispatch_literal_conflict` reads a kept panic's bytes as a call of a local `#bytes`.
The dispatch clauses are not about that call: it is no `ValueCall`. -/
example (h rest) : ¬ ValueCall C sc bytesLitName
    (((encodePanic 0x51).map UInt8.toNat).map .num) h rest :=
  fun v => absurd v.dispatched.enters.literal (by decide)

/-- `prepared_length_conflict` lengthens the one argument of `#callValue`. The lists are still
`Prepared`, but `declaredResult` asks neither for a longer list nor for `#callValue`. -/
example (n : Nat) (a : RawExpr) : Prepared R (List.replicate 1 a) (List.replicate (n + 2) a) ∧
    ¬ (List.replicate (n + 2) a).length ≤ (List.replicate 1 a).length ∧ ¬ callValueName ≠ callValueName :=
  ⟨fun b h => .inl (by simp [List.eq_of_mem_replicate h]), by simp, fun h => h rfl⟩
variable [FreshNames]
private def converted (g : String) (c : RawExpr) : RawExpr := .call g [.ternary c (.name "y") (.name "y")]
/-- What the passes make of `x[y] == b`. -/
private def passed : RawExpr := .binop .eqB (byteAt (.name "y")) (.name "b")
private theorem passed_bytes : bytesPure C byteCtx (byteTest (.name "y")) = pure passed := by
  have at_name : bytesOf? C byteCtx (.name "x") = some 32 ∧ bytesOf? C byteCtx (.name "b") = some 1 := by
    constructor <;> rw [bytesOf?_name] <;> simp [localBytes?, byteCtx, lookupBy, LocalTy.shape]
  have at_x : bytesOf? C byteCtx (.index (.name "x") (.name "y")) = some 1 := by
    rw [bytesOf?_index]; simp only [at_name]; rfl
  rw [byteTest, bytesPure_binop, bytesPure_index]
  simp only [(bytesPure_other C byteCtx).2.1, at_x, at_name, RawExpr.hasIncDec, RawExpr.any,
    joinBytes, toBytesAt?, toBytesAt, pure_bind]
  rfl
private theorem converted_prepared {g : String} (plain : g = "address" ∨ g = "g")
    (free : lookupBy g C.funs = none) (t e : List RawStmt) :
    StmtDecreases.Prepared C { funs := [] } byteCtx (.ite (converted g (byteTest (.name "y"))) t e)
      (.ite (converted g passed) t e) := by
  have mark : g.startsWith "#bytesPrefix" = false ∧ bytesTy? g = none := by
    rcases plain with rfl | rfl <;> constructor <;> try unfold bytesTy?
    all_goals rw [HoistConditional.prefix_first_ne_export _ _ (by decide) (by decide)]; try rfl
  refine ⟨.ite (converted g (byteTest (.name "y"))) t e, .ite (converted g (byteTest (.name "y"))) t e,
    .ite (converted g passed) t e, by rcases plain with rfl | rfl <;> rfl, ?_, ?_, ?_⟩
  · simp only [RawStmt.mapExprsM, converted, byteTest]
    rw [fnPure_call_cons _ _ _ _ _ (by rcases plain with rfl | rfl <;> decide)
      (by rcases plain with rfl | rfl <;> simp [encodeBuiltin]) (by rcases plain with rfl | rfl <;> decide)]
    simp only [fnPure_ternary, fnPure_binop, fnPure_index, (fnPure_other C byteCtx).2.1,
      List.mapM_nil, pure_bind]; rfl
  · simp only [bytesStmt, RawStmt.mapExprsM, converted]
    rw [bytesPure_call _ _ _ _ (by rcases plain with rfl | rfl <;> decide)]
    simp only [mark, free, List.mapM_cons, List.mapM_nil, bytesPure_ternary, passed_bytes,
      (bytesPure_other C byteCtx).2.1, pure_bind]; rcases plain with rfl | rfl <;> rfl
  · simp only [RawStmt.mapExprsM, converted, passed, byteAt, narrowPure_call, narrowPure_ternary,
      narrowPure_binop, narrowWrapNode_eqB, List.mapM_cons, List.mapM_nil,
      (narrowPure_other C false byteCtx).1, (narrowPure_other C false byteCtx).2.1, pure_bind]; rfl

/-- Hoisting `g(c ? y : y)` requests `if (c') …` for every `c'` that weighs no more than `c`; the
passes turn the condition `c' = g(x[y] == b ? y : y)` into that very call, which `own` puts
below the `if`. That hoisting `c` returns `c'` is no run of production: only `Within` admits it. -/
private theorem no_own {p : Call → ElabScope → Nat} {g : String} (plain : g = "address" ∨ g = "g")
    (free : lookupBy g C.funs = none) (b : StmtBounds C p)
    (low : ∀ i, Requests C (Within C) (.ternary passed (.name "y") (.name "y")) i →
      Lowers p { funs := [] } g [.ternary passed (.name "y") (.name "y")] i) : False := by
  let body : List RawStmt := [.assign (.name "y") (.name "y")]
  refine Nat.lt_asymm
    (b.own _ _ byteCtx { funs := [] } rfl (converted_prepared plain free body body) _
      List.mem_cons_self rfl _ List.mem_cons_self)
    (low (.stmt (.ite (converted g (byteTest (.name "y"))) body body)) (.generated
      (.ternary (.named "uint") "y" (c' := converted g (byteTest (.name "y"))) ?_ (by simp [body]))))
  have h : weight C (byteAt (.name "y")) = unit C * 1 + 0 + (unit C * 6 + 0 + 1) := rfl
  have := sixteen_le_unit (C := C)
  have cost (e) : weight C (.call g [e]) = unit C * 1 + 0 + max (weight C e) 0 := by
    rcases plain with rfl | rfl <;> rfl
  show weight C (converted g (byteTest (.name "y"))) ≤ weight C passed
  simp only [converted, cost, h, passed, byteTest, weight, binary, BinOp.shortCircuits,
    Bool.false_eq_true, if_false]
  omega
private theorem later {g : String} (plain : g = "address" ∨ g = "g") :
    Conversion.earlierBuiltin g = false := by
  rcases plain with rfl | rfl <;>
    rw [Conversion.earlierBuiltin, HoistConditional.prefix_first_ne_export _ _ (by decide) (by decide)] <;> decide

/-- **`conversion` cannot stand beside `StmtBounds` at `Within`**, for any potential, in a
contract without a function named `address`. -/
theorem conversion_own_conflict {p : Call → ElabScope → Nat} (free : lookupBy "address" C.funs = none)
    (t : CallTailBoundsV2 C (Within C) p) : ¬ StmtBounds C p := fun b =>
  no_own (.inl rfl) free b fun i =>
    t.conversion { funs := [] } "address" _ i ⟨rfl, rfl, by rw [later (.inl rfl), Bool.and_false]⟩
      (by unfold Conversion.select; rw [later (.inl rfl)]; rfl)

/-- **Nor can `argument`**, in a contract that declares nothing named `g`. -/
theorem argument_own_conflict {p : Call → ElabScope → Nat} (free : lookupBy "g" C.funs = none)
    (enums : lookupBy "g" C.enums = none) (structs : C.structFields "g" = [])
    (t : CallTailBoundsV2 C (Within C) p) : ¬ StmtBounds C p := fun b =>
  no_own (.inr rfl) free b fun i =>
    t.argument { funs := [] } "g" _ _ i ⟨⟨rfl, rfl, by rw [later (.inr rfl), Bool.and_false]⟩,
      by unfold Conversion.select; rw [later (.inr rfl), enums]; rfl, by rw [structs]; rfl⟩ (by decide)
      List.mem_cons_self
/-- info: 'Solidity.ElabAgree.HoistCallTailDecreases.Examples.conversion_own_conflict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms conversion_own_conflict
/-- info: 'Solidity.ElabAgree.HoistCallTailDecreases.Examples.argument_own_conflict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms argument_own_conflict
end Solidity.ElabAgree.HoistCallTailDecreases.Examples
