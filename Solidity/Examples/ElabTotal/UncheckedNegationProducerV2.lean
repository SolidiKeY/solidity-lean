import Solidity.Syntax.Elab.UncheckedNegationProducerV2

/-! Reservation-only controls for the candidate API. Actual-helper declaration,
chaining and ordinary/minimum/self-alias/collision execution controls remain
unfinished; these allocator checks do not establish producer repair. -/
namespace Solidity.Examples.ElabTotal.UncheckedNegationProducerV2
open Solidity.UncheckedNegationProducerV2

private def C : Contract := { vars := [] }
private def locals : ECtx := [("z", .val .int 256), ("se01", .val .int 256)]

/-- `unchecked { se01 = -se01; }`: allocation begins above its interpreted
index, so neither of the two cast captures can shadow the destination. -/
theorem collision_reservation : start C locals { funs := [] } "se01" "se01" 0 = 2 := by decide

/-- An already sufficient caller counter is preserved. -/
theorem high_counter : start C locals { funs := [] } "se01" "se01" 17 = 17 := by decide

/-- The historical collision remains real; no caller interpretation changed. -/
theorem old_collision : Var.ofName "se01" = Var.ofName "se1" := rfl

/-- Both proposed capture identities avoid the collision's destination. -/
theorem selected_names :
    Var.fresh "se" 2 ≠ Var.ofName "se01" ∧
    Var.fresh "se" 3 ≠ Var.ofName "se01" := by decide

end Solidity.Examples.ElabTotal.UncheckedNegationProducerV2
