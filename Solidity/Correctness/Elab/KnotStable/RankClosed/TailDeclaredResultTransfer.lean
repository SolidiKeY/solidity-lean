import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryLastComponent
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryLevelHoist

/-! # Rank transfer at the declared call-tail result

The prepared result call keeps the parent's head and compares at the same reader.
`declaredResult` combines the level bound and the trailing descent, given prefix
non-rise on the aligned preparation supplied by `TailDeclaredReached`. -/

namespace Solidity.ElabKnotLaws.RankClosed.TailDeclaredResultTransfer
open Semantics ElabV2 ElabAgree HoistCallTailDecreases HoistConditional
open EntryLastComponent
open TailCodings (Aligned Declared)
open StatementLexLift (Stays)

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {sc : ElabScope}
  {f : String} {args args' : List RawExpr} {res : Option (Var × PrimTy)} {w : Nat} {resNew : Bool}

local notation "request" => Call.callRet f args' res w false false resNew false
local notation "parent" => Call.hoist (RawExpr.call f args)

/-- A result call on prepared operands has no higher level than its source call. -/
theorem level_le (shallow : Shallow R) (prepared : Prepared R args args') :
    Le (EntryLastComponent.level request) (EntryLastComponent.level parent) := by
  simp only [EntryLastComponent.level, depth]
  refine le_iff.mpr fun B => toll_mono (depths_le.mpr fun b hb => ?_)
  rcases prepared b hb with kept | ⟨a, ha, ⟨x, rfl⟩ | output⟩
  · exact depth_mem kept
  · simp only [depth, enc_zero, Nat.zero_le]
  · exact Nat.le_trans (le_iff.mp (shallow a b output) B) (depth_mem ha)

private theorem outside_openTree : ¬ EntryTail.OpenTree C sc f args request := by
  rintro ⟨_, _, _, _, _, _, _, _, _, _, _, _, eq⟩
  exact nomatch eq

/-- At the original reader, the declared result request lowers the closing rank
when the prefix does not rise on the aligned, prepared arguments. -/
theorem declaredResult {α : Type} [WellFoundedRelation α] {d : Call → ElabScope → α}
    {t : Call → ElabScope → Nat}
    (shallow : Shallow R) (base : CallTrailing.Follows C t) (out : CallTrailing.Outputs C R sc)
    (call : Dispatched C sc f args) (ordinary : f ≠ callValueName) (declared : Declared sc f)
    (aligned : Aligned R args args') (prepared : Prepared R args args')
    (length : args'.length ≤ args.length)
    (shape : res.isSome = true ∧ resNew = true ∨ res = none ∧ w = 256 ∧ resNew = false)
    (prefixNonRise : Aligned R args args' → Prepared R args args' →
      Stays d request sc (d parent sc)) :
    Lowers (closing d (CallTrailing.last C t)) sc f args request := by
  have edge : TailLexLift.TailRequest C R sc f args request :=
    .declaredResult call ordinary declared prepared length shape
  have trailing : CallTrailing.last C t request sc < CallTrailing.last C t parent sc :=
    EntryLevelHoist.tail_last base out edge fun openTree => outside_openTree openTree.2
  exact keeps (prefixNonRise aligned prepared) (level_le shallow prepared) trailing

/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDeclaredResultTransfer.level_le' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms level_le

/-- info: 'Solidity.ElabKnotLaws.RankClosed.TailDeclaredResultTransfer.declaredResult' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms declaredResult

end Solidity.ElabKnotLaws.RankClosed.TailDeclaredResultTransfer
