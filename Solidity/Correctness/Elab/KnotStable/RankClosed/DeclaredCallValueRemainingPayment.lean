import Solidity.Correctness.Elab.KnotStable.RankClosed.DeclaredCallValueCodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.LoopPayment
import Solidity.FreshNames

/-!
# Loop payment at the remaining declared `#callValue` sites

`captured_payment` covers both forms of the captured call. `memoryChain_payment`
computes the charge of the dispatch fold, including both failure branches.
`captured_rises` and `memoryChain_rises` exhibit the charge of a `#sliceCopy`
head under the declared-call guards. `captured_middle` and `memoryChain_middle`
combine the local payment cutoffs with the leading coding bounds.
-/

namespace Solidity.ElabKnotLaws.RankClosed.DeclaredCallValueRemainingPayment
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.CallDispatchConditional
  CallArm LoopCodings LoopPayment StatementLexLift ElabLoopMeasure

variable {C : Contract} {sc : ElabScope} {h : RawExpr} {rest : List RawExpr}
  {res : Option (Var × PrimTy)} {w : Nat} {rn sf : Bool}

private theorem assignment_payment (dst g : String) (as : List RawExpr) :
    stmtPayment (.assign (.name dst) (.call g as)) =
      (if g = "#sliceCopy" then 3 else 0) + exprPotentials hoistWeights as := by
  simp [stmtPayment, peak, most, RawStmt.exprs, stmtCount, exprPotential, hoistWeights]

/-- A result-free invocation reads a name and its arguments. The assignment
form includes the call expression itself. -/
theorem captured_payment [FreshNames] (k : Nat) :
    payment (.stmt (candidateCall res rest (seName k))) sc =
      (if res.isSome ∧ seName k = "#sliceCopy" then 3 else 0) +
      exprPotentials hoistWeights rest := by
  rcases res with _ | ⟨x, ty⟩
  · have args : most hoistLoops rest = exprPotentials hoistWeights rest :=
      Nat.le_antisymm (most_le.mpr fun _ he => argument_le _ he)
        (potentials_le _ _ _ (most_le.mp (Nat.le_refl _)))
    simpa [payment, candidateCall, stmtPayment, peak, RawStmt.exprs, stmtCount,
      most, exprPotential, hoistWeights] using args
  · simpa [candidateCall] using
      assignment_payment (toString x) (seName k) rest

/-- Dropping the callee operand can leave up to three units to pay for
the new head. The result-free form always stays within the parent. -/
theorem captured_le_parent [FreshNames] (k : Nat) :
    payment (.stmt (candidateCall res rest (seName k))) {sc with top := false} ≤
      (if res.isSome ∧ seName k = "#sliceCopy" then 3 else 0) +
      payment (.callRet callValueName (h :: rest) res w false false rn sf) sc := by
  rw [captured_payment]
  exact Nat.add_le_add_left (Nat.le_max_right _ _) _

private theorem failure_payment {fail : RawStmt} (hf : fail = .revert ∨ fail = panicRevert) :
    stmtPayment fail = 0 := by
  rcases hf with rfl | rfl
  · rfl
  · have bytes := bytesLit_potential_le hoistWeights ((encodePanic 0x51).map UInt8.toNat)
    apply Nat.le_zero.mp
    simpa [stmtPayment, panicRevert, peak, most, RawStmt.exprs, stmtCount,
      hoistWeights, bytesLitName] using bytes

/-- Each test pays for its tag and its candidate assignment. Dispatch names
are free, and an empty chain pays only its failure statement, which is free. -/
theorem memoryChain_payment {tag : RawExpr} {dst : String} {as : List RawExpr}
    {fail : RawStmt} {cands : List (String × Nat)}
    (names : DispatchNames as) (hf : fail = .revert ∨ fail = panicRevert) :
    payment (.stmt (CallArm.memoryChain tag dst as fail cands)) sc =
      cands.foldr (fun c q => max (max (hoistLoops tag)
        (if c.1 = "#sliceCopy" then 3 else 0)) q) 0 := by
  have as_zero : exprPotentials hoistWeights as = 0 := by
    apply Nat.le_zero.mp
    apply potentials_le
    intro e he
    obtain ⟨_, rfl⟩ := names e he
    exact Nat.le_refl _
  have no_loops : ∀ cs, stmtCount (CallArm.memoryChain tag dst as fail cs) = 0 := by
    intro cs
    induction cs with
    | nil => rcases hf with rfl | rfl <;> rfl
    | cons c cs ih =>
      obtain ⟨g, t⟩ := c
      change 0 + (stmtCount (CallArm.memoryChain tag dst as fail cs) + 0) = 0
      simpa only [Nat.zero_add, Nat.add_zero] using ih
  change stmtPayment (CallArm.memoryChain tag dst as fail cands) = _
  induction cands with
  | nil => exact failure_payment hf
  | cons c cs ih =>
    obtain ⟨g, t⟩ := c
    have body : peak hoistLoops (.assign (.name dst) (.call g as)) =
        (if g = "#sliceCopy" then 3 else 0) := by
      simpa only [stmtPayment, stmtCount, as_zero, Nat.add_zero] using assignment_payment dst g as
    simp only [stmtPayment, no_loops, Nat.add_zero] at ih ⊢
    change max (hoistLoops (.binop .eqB tag (.num t)))
      (max (max (peak hoistLoops (.assign (.name dst) (.call g as))) 0)
        (max (peak hoistLoops (CallArm.memoryChain tag dst as fail cs)) 0)) = _
    have test : hoistLoops (.binop .eqB tag (.num t)) = hoistLoops tag := by
      change 0 + max (hoistLoops tag) 0 = hoistLoops tag
      simp only [Nat.max_zero, Nat.zero_add]
    simp only [test, Nat.max_zero, body, ih, List.foldr_cons]
    exact (Nat.max_assoc _ _ _).symm

/-- The precise cutoff for the fold. A chain with no tests reads no tag. -/
theorem memoryChain_le {tag : RawExpr} {dst : String} {as : List RawExpr}
    {fail : RawStmt} {cands : List (String × Nat)} {n : Nat}
    (names : DispatchNames as) (hf : fail = .revert ∨ fail = panicRevert) :
    payment (.stmt (CallArm.memoryChain tag dst as fail cands)) sc ≤ n ↔
      (cands ≠ [] → hoistLoops tag ≤ n) ∧
        ∀ c ∈ cands, (if c.1 = "#sliceCopy" then 3 else 0) ≤ n := by
  rw [memoryChain_payment names hf]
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
  rcases ht with ht | ⟨_, rfl⟩
  · exact argument_le _ ht
  · exact Nat.zero_le _

variable {u : String → Nat} {d : Call → ElabScope → Nat} {m n : Nat}

/-- The leading traversal charges the head in either result form. Use the
parent reader for the bounds field and the cleared `top` reader at the cut site. -/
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
name, arity, dispatch and failure guards. The cutoffs are supplied by assembly. -/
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

private def witnessFuns : List (Name × FunDecl) :=
  [(callValueName, { params := [], body := [] }), ("#sliceCopy", { params := [], body := [] })]

private def witnessScope : ElabScope := { funs := witnessFuns, top := false }
private def sliceNames : FreshNames := .ofTable [("#sliceCopy", "se0")]

/-- A legal fresh spelling raises payment from zero to three in the assignment
form, even with `top` already false. -/
theorem captured_rises :
    ∃ (F : FreshNames) (sc : ElabScope),
      sc.funs.all (·.1 != callValueName) = false ∧ sc.top = false ∧
      let res := some (Var.user "out", PrimTy.uint)
      payment (.callRet callValueName [.name "callee"] res 0 false false false false) sc = 0 ∧
      payment (.stmt (@candidateCall F res [] (@seName F 0))) {sc with top := false} = 3 := by
  refine ⟨sliceNames, witnessScope, rfl, rfl, rfl, ?_⟩
  letI : FreshNames := sliceNames
  rw [captured_payment (sc := { witnessScope with top := false }) 0]
  rfl

/-- A singleton in-scope dispatch can raise payment from zero to three, for
either permissible failure statement. All memory-chain guards hold. -/
theorem memoryChain_rises {fail : RawStmt} (hf : fail = .revert ∨ fail = panicRevert) :
    ∃ (C : Contract) (sc : ElabScope),
      sc.funs.all (·.1 != callValueName) = false ∧
      let tag := RawExpr.name "tag"
      let rest : List RawExpr := []
      let as : List RawExpr := []
      let cands := [("#sliceCopy", 0)]
      Operand (tag :: rest) tag ∧ DispatchNames as ∧ as.length = rest.length ∧
      cands.length ≤ C.funs.length ∧ (∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true) ∧
      payment (.callRet callValueName (tag :: rest) none 0 false false false false) sc = 0 ∧
      payment (.stmt (CallArm.memoryChain tag "out" as fail cands)) sc = 3 := by
  refine ⟨{ vars := [], funs := witnessFuns }, witnessScope, rfl, .inl (List.mem_cons_self ..),
    ?_, rfl, by decide, ?_, rfl, ?_⟩
  · simp [DispatchNames]
  · intro c hc
    obtain rfl := List.mem_singleton.mp hc
    rfl
  · rw [memoryChain_payment (by simp [DispatchNames]) hf]
    rfl

end Solidity.ElabKnotLaws.RankClosed.DeclaredCallValueRemainingPayment
