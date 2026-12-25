import Solidity.SolcValidation.IrHelperSteps

/-!
# Mutation kills: solc's IR helper functions

A theorem about `RevertHalts` (`SolcValidation/IrHelperSteps.lean`) that fails under two
one-change mutants of that definition, although the modules using the definition still
checked under them (mutation run of the protocol in `docs/audits/direction-tools/mutation-run/`).
-/

namespace Solidity.Examples.MutationKills.IrHelpers

open Solidity.SolcValidation Solidity.SolcValidation.IrSyntax

/-- The machine that answers every builtin by halting with `kind` in the state `f s`,
where `s` is the state before the builtin. -/
def haltWith {σ : Type} (f : σ → σ) (kind : HaltKind) : Machine σ :=
  ⟨fun _ _ s => .error (.halt (f s) kind)⟩

/-- Among the machines `haltWith f kind`, `RevertHalts` holds for exactly those with
`kind = .revert`, whatever state `f` they halt in.  Mutants: `RevertHalts` asks for
`HaltKind.stop`; `RevertHalts` asks that the halt state is the state before `revert`. -/
theorem revertHalts_haltWith_iff {σ : Type} (s₀ : σ) (f : σ → σ) (kind : HaltKind) :
    RevertHalts (haltWith f kind) ↔ kind = .revert := by
  constructor
  · intro h
    obtain ⟨_, hs⟩ := h (word2 0 0) s₀
    exact (Fault.halt.inj (Except.error.inj hs)).2
  · rintro rfl _ s
    exact ⟨f s, rfl⟩

/-- info: 'Solidity.Examples.MutationKills.IrHelpers.revertHalts_haltWith_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms revertHalts_haltWith_iff

end Solidity.Examples.MutationKills.IrHelpers
