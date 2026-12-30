import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementCasesV2
import Solidity.Correctness.Elab.KnotStable.HoistConditional
import Solidity.Correctness.Elab.StmtClosureFallback

/-!
# Slice-decode tuple statements in a general well-founded order

`tupleDeclSlice` and `tupleAssignSlice` provide the corresponding fields of
`StatementCasesV2.StatementFamilies` from decreases at the reached prelude
statements and the reached callbacks of the resumed ABI decode.
-/

namespace Solidity.ElabKnotLaws.RankClosed.StatementSliceTuplesGeneralOrder

open Semantics ElabV2 ElabAgree
open ElabAgree.StmtDecreases (Below Under)
open ElabAgree.StmtTraceExistence (DecodeTraceV2)
open StatementCasesV2 (Always)

variable [FreshNames] {C : Contract} {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))] {p : Call → ElabScope → α}

/-- Comparisons for the statements reached in the list returned by the opening.
The opening run includes the fresh capture and the result of `inlineSliceOpen`. -/
abbrev PreludeDecrease (C : Contract) (p : Call → ElabScope → α) (s : RawStmt)
    (view : RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) : Prop :=
  HoistConditional.SlicePreludeBelow (ElabV3.weightedRank C p)
    (ElabV3.weightedRank C p (.stmt s) sc) (knotWith (ElabV3.weightedRank C p) C)
    view sc st memo

/-- The original tuple form resumes with the reconstructed view and original tail arguments. -/
abbrev resumed (tuple : RawExpr → RawStmt) (rest : List RawExpr) (v : SliceView) : RawStmt :=
  tuple (.call "abi.decode" (.call sliceViewName [.name v.base, v.off, v.len] :: rest))

/-- After the emitted list succeeds, select a certificate for the ABI tuple.
Compare its sites at their own readers with the original statement at its entry reader. -/
def ResumeDecrease (C : Contract) (p : Call → ElabScope → α)
    (tuple : RawExpr → RawStmt) (view : RawExpr) (rest : List RawExpr)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) : Prop :=
  let k := knotWith (ElabV3.weightedRank C p) C
  ∀ opened mid mm, sliceDecodeOpen view sc st memo = .ok ((opened, mid), mm) →
    ∀ P next nm, (callBodyRec C k).elabStmtsP opened.2 sc mid mm = .ok ((P, next), nm) →
      ∃ sites, DecodeTraceV2 C k (fun K => knotF C K (.stmt (resumed tuple rest opened.1)))
        sc next nm sites ∧
        ∀ site ∈ sites, Under C p (tuple (.call "#sliceDecode" (view :: rest))) sc site

private theorem sliceTuple
    (tuple : RawExpr → RawStmt)
    (form : (∃ vs, tuple = RawStmt.tupleDecl vs) ∨ (∃ ls, tuple = RawStmt.tupleAssign ls))
    (view : RawExpr) (rest : List RawExpr) (sc st memo)
    (prelude : PreludeDecrease C p (tuple (.call "#sliceDecode" (view :: rest))) view sc st memo)
    (resume : ResumeDecrease C p tuple view rest sc st memo) :
    StmtArmConditional.StmtSelectedDecreasesAt C p
      (tuple (.call "#sliceDecode" (view :: rest))) sc st memo := by
  let k := knotWith (ElabV3.weightedRank C p) C
  let B := Under C p (tuple (.call "#sliceDecode" (view :: rest))) sc
  change Below C k B _ sc st memo
  refine Below.transfer (G := fun K =>
    sliceDecodePrefix C (callBodyRec C K) view >>= sliceDecodeContinue C (callBodyRec C K)
      (fun data => tuple (.call "abi.decode" (data :: rest)))) ?_ ?_
  · intro K
    rw [StmtConditional.statementEntry_eq]
    rcases form with ⟨vs, rfl⟩ | ⟨ls, rfl⟩
    · rw [elabStmtPClosedWith_sliceDecl]
    · rw [elabStmtPClosedWith_sliceAssign]
  · simp only [sliceDecodePrefix, bind_assoc, pure_bind]
    refine Below.bind (.const (sliceDecodeOpen view) sc st memo) fun opened mid mm hopen => ?_
    have pre : Below C k B (fun K => (callBodyRec C K).elabStmtsP opened.2) sc mid mm := by
      obtain ⟨sites, trace, low⟩ := HoistSlice.Covered.stmts (C := C) (k := k)
        (sc := sc) (st := mid) (memo := mm) (P := B) opened.2
        (fun s st' memo' reached => prelude opened mid mm hopen s st' memo' reached)
      exact ⟨sites, .ofV1 trace, low⟩
    refine Below.bind pre fun P next nm hpre => ?_
    change Below C k B (fun K => do
      let Q ← elabStmtPWith C (callBodyRec C K) (resumed tuple rest opened.1)
      pure (P ++ Q)) sc next nm
    refine Below.bind (Below.transfer (G := fun K => knotF C K (.stmt (resumed tuple rest opened.1)))
      ?_ (resume opened mid mm hopen P next nm hpre)) fun _ _ _ _ => .const _ _ _ _
    intro K
    change _ = knotF C K (.stmt (resumed tuple rest opened.1)) sc next nm
    rw [StmtConditional.statementEntry_eq]
    symm
    apply elabStmtPClosedWith_fallback
    · rcases form with ⟨vs, rfl⟩ | ⟨ls, rfl⟩ <;> simp [resumed]
    · rcases form with ⟨vs, rfl⟩ | ⟨ls, rfl⟩ <;> rfl

/-- Tuple declarations decoded from a slice, under the two reached-site comparisons. -/
theorem tupleDeclSlice (vs : List (Option (RawTy × String))) (view : RawExpr) (rest : List RawExpr)
    (prelude : ∀ sc st memo,
      PreludeDecrease C p (.tupleDecl vs (.call "#sliceDecode" (view :: rest))) view sc st memo)
    (resume : ∀ sc st memo, ResumeDecrease C p (.tupleDecl vs) view rest sc st memo) :
    Always C p (.tupleDecl vs (.call "#sliceDecode" (view :: rest))) :=
  fun sc st memo => sliceTuple _ (.inl ⟨vs, rfl⟩) view rest sc st memo
    (prelude sc st memo) (resume sc st memo)

/-- Tuple assignments decoded from a slice, under the two reached-site comparisons. -/
theorem tupleAssignSlice (ls : List (Option RawExpr)) (view : RawExpr) (rest : List RawExpr)
    (prelude : ∀ sc st memo,
      PreludeDecrease C p (.tupleAssign ls (.call "#sliceDecode" (view :: rest))) view sc st memo)
    (resume : ∀ sc st memo, ResumeDecrease C p (.tupleAssign ls) view rest sc st memo) :
    Always C p (.tupleAssign ls (.call "#sliceDecode" (view :: rest))) :=
  fun sc st memo => sliceTuple _ (.inr ⟨ls, rfl⟩) view rest sc st memo
    (prelude sc st memo) (resume sc st memo)

end Solidity.ElabKnotLaws.RankClosed.StatementSliceTuplesGeneralOrder
