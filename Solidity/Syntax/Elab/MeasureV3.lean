import Solidity.Syntax.Elab.MeasureV3.Preprocessing

/-!
# Weighted elaborator measure

Reexports the unchanged weighted preprocessing foundation. The concrete rank
and every-real-call decrease proof remain open.
-/

namespace Solidity.ElabV3

open Semantics

/-- The explicit mapped-function, byte-statement and mapped-narrow sequence
bounds the whole statement under the default fresh-name instance. Child blocks
are preserved, so the direct-callee reserve is paid once. This does not cover
intervening statement rewrites or their recursive edges. -/
theorem fnStmt_bytes_narrow_stmtHeight (C : Contract) (Γf Γb Γn : ECtx) (unc : Bool)
    (s f b out : RawStmt) (hf : s.mapExprsM (fnPure C Γf) = .ok f)
    (hb : bytesStmt C Γb f = .ok b)
    (hn : b.mapExprsM (narrowPure C unc Γn) = .ok out) :
    ElabV2.stmtHeight out ≤ 2112 * ElabV2.stmtHeight s + 119 := by
  have own := fnStmt_bytes_narrow_weighted_height C Γf Γb Γn unc s f b out hf hb hn
  have input := ElabV2.exprs_le_stmtHeight s
  have keep : out.blocks = s.blocks :=
    (RawStmt.mapExprsM_blocks _ b out hn).trans
      ((RawStmt.bytesStmt_blocks C Γb f b hb).trans
        (RawStmt.mapExprsM_blocks _ s f hf))
  have full : ElabV2.stmtHeight out ≤ (2112 * ElabV2.stmtHeight s + 110) + 9 := by
    apply RawStmt.stmtHeight_le_of_blocks_eq keep <;> omega
  omega

end Solidity.ElabV3
