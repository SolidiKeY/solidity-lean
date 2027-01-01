import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryTupleSpecial

/-! The statement premise of `ElabKnotLaws.stableOfArms` at a weighted rank,
with pointwise coverage. `stmtArm_at` uses either a selected decrease certificate
or agreement of the complete results at the same entry. `bytes4_covered` supplies
the agreement branch at the sites of `EntryTupleSpecial.endless`. The caller of
`stmtArm` must supply coverage at every original statement entry. -/

namespace Solidity.ElabKnotLaws.RankClosed.StatementCutAgreement
open Semantics ElabV2 ElabV3
open ElabAgree.StmtArmConditional (StmtSelectedDecreasesAt)
open EntryTupleSpecial (measured below)

variable {α : Type} [WellFoundedRelation α]
  [DecidableRel (WellFoundedRelation.rel (α := α))]

section General
variable (C : Contract) [FreshNames] (p : Call → ElabScope → α)

/-- Equality of the complete cut and uncut results at one statement entry. -/
abbrev AgreesAt (s : RawStmt) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) : Prop :=
  knotF C (below C p ⟨.stmt s, sc, st, memo⟩) (.stmt s) sc st memo =
    knotF C (measured C p) (.stmt s) sc st memo

/-- Two refusals with the same error give complete agreement. -/
theorem agreesAt_of_sameError {s : RawStmt} {sc : ElabScope} {st : ECtx × Nat}
    {memo : CallMemo} {err : String}
    (cutError : knotF C (below C p ⟨.stmt s, sc, st, memo⟩) (.stmt s) sc st memo = .error err)
    (uncutError : knotF C (measured C p) (.stmt s) sc st memo = .error err) :
    AgreesAt C p s sc st memo :=
  cutError.trans uncutError.symm

/-- Either form of evidence suffices at the original statement, reader, state and memo. -/
abbrev CoveredAt (s : RawStmt) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) : Prop :=
  StmtSelectedDecreasesAt C p s sc st memo ∨ AgreesAt C p s sc st memo

/-- The pointwise statement equation from either branch of coverage. -/
theorem stmtArm_at (s : RawStmt) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (covered : CoveredAt C p s sc st memo) : AgreesAt C p s sc st memo :=
  covered.elim (ElabAgree.StmtArmConditional.stmtArm_at C p s sc st memo) id

/-- The statement premise of `ElabKnotLaws.stableOfArms` at `weightedRank C p`. -/
theorem stmtArm (coverage : ∀ s sc st memo, CoveredAt C p s sc st memo)
    (s : RawStmt) (sc : ElabScope) :
    (knotF C (cut (weightedRank C p) (weightedRank C p (.stmt s) sc)
        (knotWith (weightedRank C p) C)) (.stmt s)).run sc =
      (knotF C (knotWith (weightedRank C p) C) (.stmt s)).run sc := by
  funext st memo
  exact stmtArm_at C p s sc st memo (coverage s sc st memo)

end General

open EntryTupleSpecial (demo sig request endless never_ends)

/-- Coverage at each site of the existing `bytes4` run with default fresh names. -/
theorem bytes4_covered (p : Call → ElabScope → α) (canon : canonFnTy [] sig = sig) (i : Nat) :
    CoveredAt demo p (request i) (endless i).scope (endless i).state (endless i).memo :=
  .inr ((never_ends canon).stable (p := p) i)

/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementCutAgreement.agreesAt_of_sameError' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms agreesAt_of_sameError
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementCutAgreement.stmtArm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms stmtArm
/-- info: 'Solidity.ElabKnotLaws.RankClosed.StatementCutAgreement.bytes4_covered' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bytes4_covered

end Solidity.ElabKnotLaws.RankClosed.StatementCutAgreement
