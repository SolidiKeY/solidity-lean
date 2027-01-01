import Solidity.Correctness.Elab.KnotStable.RankClosed.DeclaredCallValueCodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.DeclaredCallValueRemainingPaymentCharges
import Solidity.Correctness.Elab.KnotStable.RankClosed.OutsidePayment

/-!
# Loop payment at the remaining declared `#callValue` sites

`captured_payment` covers both forms of the captured call. `memoryChain_payment`
computes the charge of the dispatch fold, including both failure branches.
`DeclaredCallValueRemainingPaymentCharges.Landed.raised` gives a guarded rise
from zero to three for each site at `#sliceCopy`. `captured_middle` and
`memoryChain_middle` combine the local payment cutoffs with the leading coding
bounds. The cutoffs remain premises for rank assembly.
-/

namespace Solidity.ElabKnotLaws.RankClosed.DeclaredCallValueRemainingPayment
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.CallDispatchConditional
  CallArm LoopCodings LoopPayment StatementLexLift ElabLoopMeasure

variable {C : Contract} {sc : ElabScope} {h : RawExpr} {rest : List RawExpr}
  {res : Option (Var × PrimTy)} {w : Nat} {rn sf : Bool}

/-- A result-free invocation charges only its arguments. The assignment
also charges the call head. -/
theorem captured_payment [FreshNames] (k : Nat) :
    payment (.stmt (candidateCall res rest (seName k))) sc =
      (if res.isSome ∧ seName k = "#sliceCopy" then 3 else 0) +
      exprPotentials hoistWeights rest :=
  OutsidePayment.candidateCall_payment res rest (seName k)

/-- Dropping the callee operand can leave up to three units to pay for
the new head. The result-free form always stays within the parent. -/
theorem captured_le_parent [FreshNames] (k : Nat) :
    payment (.stmt (candidateCall res rest (seName k))) {sc with top := false} ≤
      (if res.isSome ∧ seName k = "#sliceCopy" then 3 else 0) +
      payment (.callRet callValueName (h :: rest) res w false false rn sf) sc := by
  rw [captured_payment]
  exact Nat.add_le_add_left (Nat.le_max_right _ _) _

/-- The precise cutoff for the fold. A chain with no tests reads no tag.
Both permitted failure statements have zero loop payment. -/
theorem memoryChain_le {tag : RawExpr} {dst : String} {as : List RawExpr}
    {fail : RawStmt} {cands : List (String × Nat)} {n : Nat}
    (names : DispatchNames as) (hf : fail = .revert ∨ fail = panicRevert) :
    payment (.stmt (CallArm.memoryChain tag dst as fail cands)) sc ≤ n ↔
      (cands ≠ [] → hoistLoops tag ≤ n) ∧
        ∀ c ∈ cands, (if c.1 = "#sliceCopy" then 3 else 0) ≤ n := by
  rw [← SlicePayment.paymentAt_landed,
    DeclaredCallValueRemainingPaymentCharges.memoryChain_le_iff names hf]
  have literal : hoistWeights.call bytesLitName = 0 := by decide
  rw [literal]
  simp only [Nat.zero_le, implies_true, and_true,
    DeclaredCallValueRemainingPaymentCharges.Landed.charge]
  rfl

/-- Each test pays for its tag and its candidate assignment. Name operands
are free, and an empty chain pays only its failure statement, which is free. -/
theorem memoryChain_payment {tag : RawExpr} {dst : String} {as : List RawExpr}
    {fail : RawStmt} {cands : List (String × Nat)}
    (names : DispatchNames as) (hf : fail = .revert ∨ fail = panicRevert) :
    payment (.stmt (CallArm.memoryChain tag dst as fail cands)) sc =
      cands.foldr (fun c q => max (max (hoistLoops tag)
        (if c.1 = "#sliceCopy" then 3 else 0)) q) 0 := by
  suffices fold_le : ∀ {n}, cands.foldr (fun c q => max (max (hoistLoops tag)
      (if c.1 = "#sliceCopy" then 3 else 0)) q) 0 ≤ n ↔
      (cands ≠ [] → hoistLoops tag ≤ n) ∧
        ∀ c ∈ cands, (if c.1 = "#sliceCopy" then 3 else 0) ≤ n by
    exact Nat.le_antisymm
      ((memoryChain_le names hf).mpr (fold_le.mp (Nat.le_refl _)))
      (fold_le.mpr ((memoryChain_le names hf).mp (Nat.le_refl _)))
  induction cands with
  | nil => simp
  | cons c cs ih =>
    simp only [List.foldr_cons, Nat.max_le, ih, List.forall_mem_cons]
    exact ⟨fun ⟨⟨tagBound, head⟩, _, tail⟩ => ⟨fun _ => tagBound, head, tail⟩,
      fun ⟨tagBound, head, tail⟩ => by
        have tagBound := tagBound (List.cons_ne_nil c cs)
        exact ⟨⟨tagBound, head⟩, fun _ => tagBound, tail⟩⟩

/-- The operand guard already bounds the tag at the parent payment. -/
theorem tag_le_parent {tag : RawExpr} (ht : Operand (h :: rest) tag) :
    hoistLoops tag ≤ payment (.callRet callValueName (h :: rest) res w false false rn sf) sc := by
  rw [← SlicePayment.paymentAt_landed]
  exact DeclaredCallValueRemainingPaymentCharges.operand_le ht

variable {u : String → Nat} {d : Call → ElabScope → Nat} {m n : Nat}

/-- The leading traversal charges the head in either result form. This field
uses the parent reader. See `captured_le_parent` for the cleared production reader. -/
theorem captured_middle [FreshNames] (k : Nat)
    (leading : d (.stmt (candidateCall res rest (seName k))) sc ≤
      EncoderCodings.stmtCount u (candidateCall res rest (seName k)))
    (coding : u (seName k) + exprPotentials (OutputCodings.callWeights u) rest ≤ m)
    (loops : (if res.isSome ∧ seName k = "#sliceCopy" then 3 else 0) +
      exprPotentials hoistWeights rest ≤ n) :
    Stays (pair d payment) (.stmt (candidateCall res rest (seName k)))
      sc (m, n) := by
  apply middle_stays
  · apply stays_nat_iff.mpr (Nat.le_trans leading _)
    rwa [DeclaredCallValueCodings.capturedName]
  · apply stays_nat_iff.mpr
    rwa [captured_payment]

/-- The memory dispatch runs at the parent reader, with the original operand,
name, arity, dispatch and failure guards. -/
theorem memoryChain_middle {tag : RawExpr} {dst : String} {as : List RawExpr}
    {cands : List (String × Nat)} {fail : RawStmt}
    (_result : res = none) (ht : Operand (h :: rest) tag) (names : DispatchNames as)
    (_arity : as.length = rest.length) (_size : cands.length ≤ C.funs.length)
    (scope : ∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true)
    (hf : fail = .revert ∨ fail = panicRevert)
    (leading : d (.stmt (CallArm.memoryChain tag dst as fail cands)) sc ≤
      EncoderCodings.stmtCount u (CallArm.memoryChain tag dst as fail cands))
    (operands : exprPotentials (OutputCodings.callWeights u) (h :: rest) ≤ m)
    (coding : ∀ g, sc.funs.any (·.1 == g) = true → u g ≤ m)
    (panic : u bytesLitName ≤ m)
    (parent : payment (.callRet callValueName (h :: rest) res w false false rn sf) sc ≤ n)
    (loops : ∀ c ∈ cands, (if c.1 = "#sliceCopy" then 3 else 0) ≤ n) :
    Stays (pair d payment) (.stmt (CallArm.memoryChain tag dst as fail cands)) sc (m, n) := by
  apply middle_stays
  · apply stays_nat_iff.mpr (Nat.le_trans leading _)
    refine DeclaredCallValueCodings.memoryChain_le ?_ names
      (fun c hc => coding c.1 (scope c hc)) panic hf
    rcases ht with ht | ⟨_, rfl⟩
    · exact Nat.le_trans (argument_le _ ht) operands
    · exact Nat.zero_le _
  · exact stays_nat_iff.mpr ((memoryChain_le names hf).mpr
      ⟨fun _ => Nat.le_trans (tag_le_parent ht) parent, loops⟩)

end Solidity.ElabKnotLaws.RankClosed.DeclaredCallValueRemainingPayment
