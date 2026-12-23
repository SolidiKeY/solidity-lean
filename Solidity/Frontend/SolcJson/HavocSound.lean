import Solidity.Goals.PartialVerificationSound

/-! The proof of `Solidity.Goals.partialVerificationSound`. -/

namespace Solidity.Frontend.Havoc

open Solidity

theorem partialVerificationSound_proof : Solidity.Goals.partialVerificationSound :=
  ⟨fun _ _ hI _ _ _ _ _ h => h.overapprox hI,
   fun _ _ hf _ _ p σ Q hrow => fill_transfers hf p σ Q hrow,
   fun _ _ _ P σ r => runs_prog_iff _ P σ r,
   fun _ _ _ _ σ st nt sb => Footprint.leaves_havoc _ rfl rfl σ st nt sb,
   fun _ _ _ _ _ hk => HavocKind.allows_denied hk (List.mem_singleton.mpr rfl)⟩

end Solidity.Frontend.Havoc
