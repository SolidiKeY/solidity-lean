import Solidity.Backend.Passes.Cert.Chain

/-! Checks of the backend certificate chain: the composed certificate has the
type of a `Cert` of the composed pass, and the domain is inhabited. -/
namespace Solidity.Backend.Passes.Cert.Checks

open Solidity.Evm
open Solidity.Roadmap (Pass Cert)

theorem backend_certified {C : Contract} {Γ Δ : Ctx} :
    Nonempty (Cert (backendPass (C := C) (Γ := Γ) (Δ := Δ))) := ⟨backendCert⟩

theorem nil_refines {C : Contract} {Γ : Ctx} (b : Nat) (F : Frag Γ) (e : World C Γ MachineV2) :
    (backendPass (C := C) (Γ := Γ) (Δ := Γ)).run ⟨b, F, .nil⟩ (nil_compiles b F) =
      ⟨lift ((⟨b, F, .nil⟩ : Source C Γ Γ).result (nil_compiles b F)).code,
        Source.Admits ⟨b, F, .nil⟩⟩ ∧
    Solidity.Roadmap.RefinesUnder (fun _ : Unit => True) (fun _ : Unit => True)
      (fun _ => Source.Admits ⟨b, F, .nil⟩ e.toBase) (fun _ => True)
      (fun _ => Source.Admits ⟨b, F, .nil⟩ e.toBase)
      (fun _ => InternalFlow.RuntimeFrame.P1LangV2.sourcePrefix
        ((Solidity.Prog.nil : Solidity.Prog C Γ Γ).run e.state))
      (fun _ => InternalFlow.RuntimeFrame.P1LangV2.targetPrefix e.machine.base.self
        e.machine.calls.length
        (runV2 (lift ((⟨b, F, .nil⟩ : Source C Γ Γ).result (nil_compiles b F)).code) e.machine)) :=
  ⟨backend_run _ _, backend_refines _ _ e⟩

end Solidity.Backend.Passes.Cert.Checks
