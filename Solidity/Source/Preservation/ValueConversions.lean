import Solidity.Source.Preservation.Combinators

namespace Solidity.Source.Preservation
open EM
variable {E : Env}

theorem convRV_pres {Γ : RCtx} (F : Fr) (n : Nat) {σ τ : STy} (hc : Conv E.isBase E.mapFree σ τ)
    (hσ : σ.isValue = true ∨ (∃ q, σ = .rational q) ∨ (∃ q k, σ = .hexConst q k)) (v : RVal E.layout σ) :
    MemPres (convRV (Γ := Γ) F n τ v) := by
  have lifted (r : R (Val E.layout τ)) :
      MemPres (do return RVal.val (← lift r) : EM E Γ (RVal E.layout τ)) :=
    MemPres.bind (MemPres.lift' _) fun _ => MemPres.pure' _
  exact convRV_frag_cases MemPres F n hσ v (fun _ => MemPres.pure' _) (fun _ _ _ => lifted _)
    (fun _ _ _ _ _ => lifted _) (fun _ _ _ => lifted _)

#print axioms convRV_pres
end Solidity.Source.Preservation
