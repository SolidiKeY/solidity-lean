import Solidity.Goals.TotalSpecs

/-! `Solidity.Goals.totalFunctionSpecs`, from `TotalSpec/Basic.lean`. -/

namespace Solidity.TotalSpec

open Solidity

theorem totalFunctionSpecs_proof : Solidity.Goals.totalFunctionSpecs :=
  fun _ _ _ _ _ _ _ _ _ _ _ =>
    ⟨⟨fun h => ⟨h.normal, h.revert⟩, fun ⟨hn, hr⟩ => ⟨hn, hr⟩⟩,
     fun h => ⟨fun f _ _ _ ha hq => h.revert.call_reverts f ha hq,
       fun _ _ _ _ _ _ _ _ _ hμ hw =>
         ⟨fun hp hq => useTotalC h hp hq hμ hw, fun hp hq => useTotalBoxC h hp hq hμ hw⟩⟩,
     fun h => h.box,
     fun h => ⟨FunContract.of_reverts h, fun ⟨σ, hq⟩ => TotalSpec.not_of_reverts σ hq (h σ)⟩⟩

end Solidity.TotalSpec
