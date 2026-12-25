import Solidity.SolcValidation.IrHelperSteps

/-!
# Mutation kills: solc's IR helper functions

A theorem about a definition of `SolcValidation/IrHelperSteps.lean` that fails under a
one-change mutant of that definition, although the modules using the definition still
checked under it (mutation run of the protocol in `docs/audits/direction-tools/mutation-run/`).
-/

namespace Solidity.Examples.MutationKills.IrHelpers

open Solidity.SolcValidation Solidity.SolcValidation.IrSyntax

/-- The machine that answers every builtin by halting with `kind`, its state unchanged. -/
def haltWith (kind : HaltKind) : Machine Unit := ⟨fun _ _ s => .error (.halt s kind)⟩

/-- `RevertHalts` fixes the kind of the halt, not only that `revert` halts: a machine
whose `revert` stops, returns or fails in another way does not have it.
Mutant: `RevertHalts` asks for `HaltKind.stop`. -/
theorem revertHalts_haltWith_iff (kind : HaltKind) :
    RevertHalts (haltWith kind) ↔ kind = .revert := by
  constructor
  · intro h
    obtain ⟨_, hs⟩ := h (word2 0 0) ()
    exact (Fault.halt.inj (Except.error.inj hs)).2
  · rintro rfl _ s
    exact ⟨s, rfl⟩

/-- info: 'Solidity.Examples.MutationKills.IrHelpers.revertHalts_haltWith_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms revertHalts_haltWith_iff

end Solidity.Examples.MutationKills.IrHelpers
