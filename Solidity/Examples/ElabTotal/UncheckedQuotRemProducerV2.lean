import Solidity.Syntax.Elab.UncheckedQuotRemProducerV2

/-! Candidate preprocessing controls. These do not approve the interface or
replace all-width production and semantic preservation laws. -/
namespace Solidity.Examples.ElabTotal.UncheckedQuotRemProducerV2
open Solidity.UncheckedQuotRemProducerV2

private instance : FreshNames := .ofPrefixes "se" "sp" "ie" "mv"
private def C0 : Contract := { vars := [] }
private def locals : ECtx :=
  [("z", .val .uint), ("a", .val .uint), ("b", .val .uint)]
private def Γ : NCtx := locals.toNCtx
private def raw : RawStmt := .assign (.name "z") (.binop .div (.name "a") (.name "b"))
private theorem ordered (fs : List (Name × FunDecl)) :
    raw.mapExprsM (RawExpr.orderNamed fs) = .ok raw := rfl

private theorem functions_prepared : raw.mapExprsM (fnPure C0 locals) = .ok raw := by
  simp [raw, RawStmt.mapExprsM, fnPure_binop, fnPure_other]
  rfl

private theorem bytes_prepared : bytesStmt C0 locals raw = .ok raw := by
  simp [bytesStmt, raw, RawStmt.mapExprsM, bytesPure_binop, bytesPure_other,
    bytesOf?_name, localBytes?, locals, toBytesAt?]
  rfl

private theorem narrow_prepared :
    raw.mapExprsM (narrowPure C0 true locals) = .ok raw := by
  simp only [raw, RawStmt.mapExprsM, narrowPure_binop, narrowPure_other, pure_bind]
  rfl

-- Full actual-public emission, chain and execution controls remain unfinished.
-- These kernel-checked facts cover preprocessing only, not receipt admission.

end Solidity.Examples.ElabTotal.UncheckedQuotRemProducerV2
