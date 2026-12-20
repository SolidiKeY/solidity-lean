import Solidity.Backend.InternalDispatch.FrozenV3
import Solidity.Backend.InternalDispatch.FrozenV1Controls

/-! Frozen-V3 nonvacuity refusal. -/
namespace Solidity.Backend.InternalDispatch.FrozenV3Controls

/-- An empty claimed admission cannot manufacture a V3 producer, regardless
of its proposed code or execution claims. -/
theorem empty_domain_refused {C : Contract} {Γ Δ ps rs Γf : Ctx}
 (b : Nat) (F : Evm.Frag Γ)
 (approved : Solidity.Backend.InternalFlow.RuntimeFrame.InterfaceV3.Admission C Γ)
 (f : Name) (args : Args C Γ ps) (ret : CallRet Γ rs Δ)
 (body : Prog C (rs ++ ps) Γf) :
 ¬ Nonempty (Solidity.Backend.InternalFlow.RuntimeFrame.InterfaceV3.PendingCallProducer
  b F approved (fun _ _ _ _ _ _ => False) f args ret body) := by
 intro ⟨producer⟩
 obtain ⟨L,frame,caller,base,machine,start,out,member,entry,success⟩ :=
  producer.required_successful_entry
 exact member

end Solidity.Backend.InternalDispatch.FrozenV3Controls
