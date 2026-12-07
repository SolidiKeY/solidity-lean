import Solidity.Correctness.Lowering.Sim.Match.UncheckedV2.Arithmetic
import Solidity.Correctness.Lowering.Sim.Coverage.LoweringReceipt

/-! Typed local-power spelling for `Solidity.Goals.loweringBySimulationV3`.
The producer correspondence is a separate obligation: in particular, signed
casts can introduce target captures before the final assignment. -/
namespace Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerPower
open Solidity.Lowering.G16.Arithmetic
open Solidity.Lowering.V07

/-- `unchecked { destination = base ** exponent; }`. Names may alias. -/
def sourceSyntax (destination base exponent : String) : Source.Syn (.list (.item .body)) :=
  .cons (.uncheckedItem (.block (.cons (.stmtItem (.simpleStmt
    (.exprStmt (.assign .assign (.ident destination)
      (.exp (.ident base) (.ident exponent)))))) .nil))) .nil

/-- The corresponding producer input uses the ordinary power token inside
an explicit unchecked region. -/
def raw (destination base exponent : String) : List RawStmt :=
  [.unchecked [.assign (.name destination) (.binop .pow (.name base) (.name exponent))]]

/-- Actual loop lowering preserves this fragment and both state layers,
including arbitrary counters and memo contents. -/
theorem lowered [FreshNames] (destination base exponent : String)
    (scope : ElabScope) (before : Checker.Snapshot) :
    (((Solidity.Goals.Shrink.Lowering.lowerAt none (raw destination base exponent)).run
      scope).run before.locals).run before.memo =
        .ok ((raw destination base exponent, before.locals), before.memo) := by
  exact Coverage.lowerAt_of_lowersTo ⟨5, rfl⟩

/-- Local lookup and type evidence for the three source operands. No distinctness
condition is imposed, so every type-compatible alias is retained. -/
structure Locals (C : Source.Ctx) (L : List (String × Source.STy))
    (t : Source.IntTy) (bits : Nat) (valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256)
    (destination base exponent : String) where
  destIndex : Nat
  baseIndex : Nat
  exponentIndex : Nat
  destResolve : (C.at L).resolve destination = some (.loc destIndex)
  baseResolve : (C.at L).resolve base = some (.loc baseIndex)
  exponentResolve : (C.at L).resolve exponent = some (.loc exponentIndex)
  destType : (C.at L).tys[destIndex]? = some (.int t)
  baseType : (C.at L).tys[baseIndex]? = some (.int t)
  exponentType : (C.at L).tys[exponentIndex]? =
    some (.int (UnsignedNarrowing.ty bits valid))

variable {C : Source.Ctx} {L : List (String × Source.STy)}
  {t : Source.IntTy} {bits : Nat} {valid : bits % 8 = 0 ∧ 8 ≤ bits ∧ bits ≤ 256}
  {destination base exponent : String}

/-- The actual typing constructors retain the base conversion and assignment
conversion for all supported widths and signs. -/
def Locals.derivation (h : Locals C L t bits valid destination base exponent) :
    Source.ItemsD C L (sourceSyntax destination base exponent) L := by
  have a : Source.Typed (C.at L) (.ident base) (.int t) :=
    .loc h.baseResolve h.baseType
  have b : Source.Typed (C.at L) (.ident exponent)
      (.int (UnsignedNarrowing.ty bits valid)) := .loc h.exponentResolve h.exponentType
  exact .unchecked (.stmt (.expr (.assign (.loc h.destResolve h.destType)
    (.exp rfl a b rfl rfl rfl)
      (by
        change t.implicit t = true
        simp only [Source.IntTy.implicit, beq_self_eq_true, Nat.le_refl,
          decide_true, Bool.true_and, Bool.true_or]) rfl)
      (by simp only [Source.Syn.isUnderscore, Bool.and_false])) .nil) .nil

/-- Resolution computes the same indices from the typing receipt, retaining
both conversions. This is a syntactic equality, with no execution premise. -/
theorem Locals.resolved (h : Locals C L t bits valid destination base exponent) :
    Source.RStmt.block (Locals.derivation h).toR =
      convertedPowerBlock t bits valid
        (Source.Idx.ofGet? _ h.destIndex h.destType)
        (Source.Idx.ofGet? _ h.baseIndex h.baseType)
        (Source.Idx.ofGet? _ h.exponentIndex h.exponentType) (.inr rfl) := rfl

end Solidity.Correctness.Lowering.Sim.UncheckedV2.ProducerPower
