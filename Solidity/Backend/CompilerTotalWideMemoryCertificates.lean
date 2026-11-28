import Solidity.Backend.CompilerTotalWideMemoryCompound
import Solidity.Backend.CompilerTotalWideMemoryCaptures

/-! Certificate inversions and state identities for complete memory recognition. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm.Memory

theorem AliasEnv.ofFrag_restrict (Γ Δ : Ctx) (G : Evm.Frag Δ) :
    ofFrag (G.restrict Γ) = restrict Γ Δ (ofFrag G) := by
  have h := congrArg (ofFrag (Γ := Γ)) (toFrag_restrict Γ Δ (ofFrag G))
  simpa only [toFrag_ofFrag, ofFrag_toFrag] using h.symm

theorem AliasEnv.ofFrag_meet {Γ : Ctx} (F G : Evm.Frag Γ) :
    ofFrag (F.meet G) = (ofFrag F).meet (ofFrag G) := by
  have h := congrArg (ofFrag (Γ := Γ)) (toFrag_meet Γ (ofFrag F) (ofFrag G))
  simpa only [toFrag_ofFrag, ofFrag_toFrag] using h.symm

theorem memoryCaptureSyntax_of_cert {C : Contract} {Γ : Ctx} {b : Nat} {K : AliasEnv}
    {p : PrimTy} {dst : Idx Γ (.val p)} {op : IncDec} {hp : p.isNumeric = true}
    {l : OpLoc C Γ p} {hs : l.recvSimple = true} {G : Evm.Frag Γ} {code : List Evm.Instr}
    (h : StmtFrag b (AliasEnv.toFrag Γ K) G (.assignIncDec dst op hp l hs) code) :
    FiniteMemoryCaptureSyntax l := by
  cases h with
  | captureLocal F dst op hp src hs value step hv ht => exact .local src
  | captureMemory F dst op hp a src i hs value step hv ht =>
    have hl := memoryIncrementSyntax_of_cert op hp ht
    cases hl with | array hq hi =>
      cases hq with
      | «local» src hm => exact .array src hm hi
      | field parent hf hp => cases hs
  | captureField F dst op hp src f hf hs value step hv ht =>
    cases src with
    | var src hm => exact .field src hm f hf
    | loc l => cases hs

end Solidity.Backend.CompilerTotalWide.Structural
