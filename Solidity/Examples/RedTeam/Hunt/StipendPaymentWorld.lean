import Solidity.Examples.RedTeam.Hunt.Stipend

/-! # Stipend admission in the installed-code payment world

The examples check the world interpreter's policy and rollback. They use the
same installed receiver and funds as the historical unmetered witness.
-/

namespace Solidity.Examples.RedTeam.Hunt.StipendPaymentWorld

open ContractWorld
open HuntStipend.World
open Semantics.Nondeterminism (ForkSpec)

private def five : Word := ⟨5, rfl⟩

/-- The legacy `send(5)` commits `x = 1`. The Osaka stipend refuses that
same receive for both 5 and 0 wei, returning the exact starting world. -/
theorem storage_write_blocked :
    seen (pay installed writes five) = some (true, some 1, 5, 5) ∧
    installed.stipendAt ForkSpec.osaka .send payee (receive writes) sender five =
      .ok (installed, false) ∧
    installed.stipendAt ForkSpec.osaka .send payee (receive writes) sender ⟨0, rfl⟩ =
      .ok (installed, false) :=
  ⟨storage_write_paid.2.1, rfl, rfl⟩

/-- Both payment kinds settle a funded payment to `receive() external payable {}`. -/
theorem empty_receive_paid (kind : StipendPayment) :
    seen (installed.stipendAt ForkSpec.osaka kind payee (Entry.unit .nil true) sender five) =
      some (true, some 0, 5, 5) := by
  cases kind <;> decide +kernel

/-- A fork with no stipend refuses even the empty receive. -/
theorem no_stipend_refuses :
    installed.stipendAt ForkSpec.noStipend .send payee (Entry.unit .nil true) sender five =
      .ok (installed, false) := rfl

/-- Refusal of the storage write reverts `transfer(5)` at the transaction boundary. -/
theorem storage_write_transfer_rollback :
    atomic installed (installed.stipendAt ForkSpec.osaka .transfer payee (receive writes)
      sender five) = (installed, .error .revert) := rfl

private def reason : Entry R Unit :=
  Entry.unit (sol[R]{ revert(hex"73746970656e64207265636569766572"); }) true

/-- An admitted receiver's `revert("stipend receiver")` rolls back send and
preserves the exact reason bytes on transfer. -/
theorem admitted_revert :
    installed.stipendAt ForkSpec.osaka .send payee reason sender five = .ok (installed, false) ∧
    installed.stipendAt ForkSpec.osaka .transfer payee reason sender five =
      .error (.revertWith (Semantics.encodeError "stipend receiver".toUTF8.data.toList)) :=
  ⟨rfl, rfl⟩

/-- A refused zero-value send after `new R()` retains the created receiver
with its initial storage and leaves both balances alone. -/
theorem create_send_retains_receiver :
    seen (codeless.createSendAt ForkSpec.osaka () payee.address .nil (receive writes) sender) =
      some (false, some 0, 0, 10) := by decide +kernel

/-- Without installed recipient code, the typed world still refuses admission. -/
theorem codeless_exhausted (kind : StipendPayment) (entry : Entry R Unit) :
    codeless.stipendAt ForkSpec.osaka kind payee entry sender five = .error .exhausted := rfl

#print axioms storage_write_blocked
#print axioms empty_receive_paid
#print axioms no_stipend_refuses
#print axioms storage_write_transfer_rollback
#print axioms admitted_revert
#print axioms create_send_retains_receiver
#print axioms codeless_exhausted

end Solidity.Examples.RedTeam.Hunt.StipendPaymentWorld
