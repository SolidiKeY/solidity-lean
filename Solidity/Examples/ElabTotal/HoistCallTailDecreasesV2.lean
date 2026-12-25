import Solidity.Correctness.Elab.KnotStable.HoistCallTailDecreasesV2
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Statement

/-! # What version 2 of the call-tail inequalities repairs, and what it does not

The instances behind `RankPotential.dispatch_literal_conflict` and `prepared_length_conflict`
are no longer clauses (the examples). `conversion` still conflicts with `StmtBounds` at the
output relation `Within` (`conversion_own_conflict`), as `MemberBounds` does (`own_conflict`).
No potential is shown to meet version 2 together with the bounds of the other arms. -/
namespace Solidity.ElabAgree.HoistCallTailDecreases.Examples
open Semantics ElabV2 ElabKnotLaws.RankPotential StmtDecreases
variable {C : Contract} {sc : ElabScope} {R : RawExpr → RawExpr → Prop}

/-- `dispatch_literal_conflict` reads a kept panic's bytes as a call of a local `#bytes`.
The dispatch clauses are not about that call: it is no `ValueCall`. -/
example (h rest) : ¬ ValueCall C sc bytesLitName
    (((encodePanic 0x51).map UInt8.toNat).map .num) h rest :=
  fun v => absurd v.dispatched.enters.literal (by decide)

/-- `prepared_length_conflict` lengthens the one argument of `#callValue`. The lists are still
`Prepared`, but `declaredResult` does not ask for a longer one. -/
example (n : Nat) (a : RawExpr) : Prepared R (List.replicate 1 a) (List.replicate (n + 2) a) ∧
    ¬ (List.replicate (n + 2) a).length ≤ (List.replicate 1 a).length :=
  ⟨fun b h => .inl (by simp [List.eq_of_mem_replicate h]), by simp⟩

variable [FreshNames]

private def converted (c : RawExpr) : RawExpr :=
  .call "address" [.ternary c (.name "y") (.name "y")]
/-- What the passes make of `x[y] == b`. -/
private def passed : RawExpr := .binop .eqB (byteAt (.name "y")) (.name "b")

private theorem passed_bytes : bytesPure C byteCtx (byteTest (.name "y")) = pure passed := by
  have at_name : bytesOf? C byteCtx (.name "x") = some 32 ∧ bytesOf? C byteCtx (.name "b") = some 1 := by
    constructor <;> rw [bytesOf?_name] <;> simp [localBytes?, byteCtx, lookupBy, LocalTy.shape]
  have at_x : bytesOf? C byteCtx (.index (.name "x") (.name "y")) = some 1 := by
    rw [bytesOf?_index]; simp only [at_name]; rfl
  have plain : (RawExpr.name "y").hasIncDec = false := by
    simp only [RawExpr.hasIncDec, RawExpr.any]; rfl
  rw [byteTest, bytesPure_binop, bytesPure_index]
  simp only [(bytesPure_other C byteCtx).2.1, at_x, at_name, plain, joinBytes, toBytesAt?,
    toBytesAt, pure_bind]
  rfl

private theorem converted_prepared (free : lookupBy "address" C.funs = none) (t e : List RawStmt) :
    StmtDecreases.Prepared C { funs := [] } byteCtx (.ite (converted (byteTest (.name "y"))) t e)
      (.ite (converted passed) t e) := by
  have mark : "address".startsWith "#bytesPrefix" = false :=
    HoistConditional.prefix_first_ne_export _ _ (by decide) (by decide)
  have fixed : bytesTy? "address" = none := by
    rw [bytesTy?, HoistConditional.prefix_first_ne_export _ _ (by decide) (by decide)]; rfl
  refine ⟨.ite (converted (byteTest (.name "y"))) t e, .ite (converted (byteTest (.name "y"))) t e,
    .ite (converted passed) t e, rfl, ?_, ?_, ?_⟩
  · simp only [RawStmt.mapExprsM, converted, byteTest]
    rw [fnPure_call_cons _ _ _ _ _ (by decide) (by simp [show encodeBuiltin "address" = false by decide])
      (by decide)]
    simp only [fnPure_ternary, fnPure_binop, fnPure_index, (fnPure_other C byteCtx).2.1,
      List.mapM_nil, pure_bind]; rfl
  · simp only [bytesStmt, RawStmt.mapExprsM, converted]
    rw [bytesPure_call _ _ _ _ (by decide)]
    simp only [mark, free, fixed, List.mapM_cons, List.mapM_nil, bytesPure_ternary, passed_bytes,
      (bytesPure_other C byteCtx).2.1, pure_bind]; rfl
  · simp only [RawStmt.mapExprsM, converted, passed, byteAt, narrowPure_call, narrowPure_ternary,
      narrowPure_binop, narrowWrapNode_eqB, List.mapM_cons, List.mapM_nil,
      (narrowPure_other C false byteCtx).1, (narrowPure_other C false byteCtx).2.1, pure_bind]; rfl

/-- **`conversion` cannot stand beside `StmtBounds` at `Within`**, for any potential, in a
contract without a function named `address`. Hoisting `address(c ? y : y)` requests
`if (c') …` for every `c'` that weighs no more than `c`; the passes turn the condition
`c' = address(x[y] == b ? y : y)` into that very call, which `own` puts below the `if`.
That hoisting `c` returns `c'` is not a run of production: only `Within` admits it. -/
theorem conversion_own_conflict {p : Call → ElabScope → Nat}
    (free : lookupBy "address" C.funs = none) (t : CallTailBoundsV2 C (Within C) p) :
    ¬ StmtBounds C p := by
  intro b
  let sc : ElabScope := { funs := [] }
  let body : List RawStmt := [.assign (.name "y") (.name "y")]
  have later : Conversion.earlierBuiltin "address" = false := by
    rw [Conversion.earlierBuiltin, HoistConditional.prefix_first_ne_export _ _ (by decide) (by decide)]; decide
  refine Nat.lt_asymm
    (b.own _ _ byteCtx sc rfl (converted_prepared free body body) _ List.mem_cons_self rfl _
      List.mem_cons_self)
    (t.conversion sc "address" (.ternary passed (.name "y") (.name "y"))
      (.stmt (.ite (converted (byteTest (.name "y"))) body body)) ⟨rfl, rfl, ?_⟩ ?_
      (.generated (.ternary (.named "uint") "y" (c' := converted (byteTest (.name "y"))) ?_ (by simp [body]))))
  · rw [later, Bool.and_false]
  · unfold Conversion.select; rw [later]; rfl
  · have h : weight C (byteAt (.name "y")) = unit C * 1 + 0 + (unit C * 6 + 0 + 1) := rfl
    have hc (e) : weight C (.call "address" [e]) = unit C * 1 + 0 + max (weight C e) 0 := rfl
    have := sixteen_le_unit (C := C)
    show weight C (converted (byteTest (.name "y"))) ≤ weight C passed
    simp only [converted, hc, h, passed, byteTest, weight, binary, BinOp.shortCircuits,
      Bool.false_eq_true, if_false]
    omega

/-- info: 'Solidity.ElabAgree.HoistCallTailDecreases.Examples.conversion_own_conflict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms conversion_own_conflict
end Solidity.ElabAgree.HoistCallTailDecreases.Examples
