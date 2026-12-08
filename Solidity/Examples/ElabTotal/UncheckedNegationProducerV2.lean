import Solidity.Syntax.Elab.UncheckedNegationProducerV2

/-! Reservation and width-refusal controls for the candidate API. Declaration,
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
theorem high_counter : start C locals { funs := [] } "se01" "se01" 17 = 17 :=
  Nat.le_antisymm (by decide) (counter_le_start C locals { funs := [] } "se01" "se01" 17)

/-- The historical collision remains real; no caller interpretation changed. -/
theorem old_collision : Var.ofName "se01" = Var.ofName "se1" := rfl

/-- Both proposed capture identities avoid the collision's destination. -/
theorem selected_names :
    Var.fresh "se" 2 ≠ Var.ofName "se01" ∧
    Var.fresh "se" 3 ≠ Var.ofName "se01" := by decide

/-- The actual assignment helper refuses an implicit int16-to-int8 narrowing. -/
theorem width_refusal (rc : ElabRec C) (sc : ElabScope) (memo : CallMemo) :
    ∃ e, elabStmt1With C rc (.assign (.name "d") (.name "r")) sc
      ([("d", .val .int 8), ("r", .val .int 16)], 7) memo = .error e := by
  rw [name_assignment_run C [("d", .val .int 8), ("r", .val .int 16)] "d" "r"
    .int .int .int 8 16 7 [] [] (by decide) (by decide) .here
    (by decide) (by rfl) rc sc memo]
  exact ⟨_, rfl⟩

end Solidity.Examples.ElabTotal.UncheckedNegationProducerV2
