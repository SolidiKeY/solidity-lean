import Solidity.Backend.Passes.Cert.Optimize
import Solidity.Backend.Passes.Cert.SessionGap

/-! Checks of the backend certificate chain: the composed certificate has the
type of a `Cert` of the composed pass, and the domain is inhabited. The
adapter's and the optimizer's lists have one entry per transformation. -/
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

/-- The adapter's certificate is the composed chain's. -/
theorem compilation_cert {I : Solidity.Roadmap.IntrinsicSpec} {C : Contract} {Γ Δ : Ctx}
    (s : FrameStep I C Γ Δ) :
    (FrameStep.compilation s).cert = Cert.comp s.cert backendCert s.closed ∧
      ∀ w, (FrameStep.compilation s).compile w =
        ⟨lift ((s.pass.run (I.ofWorld w) (s.dom w)).result (s.closed _ _)).code,
          (s.pass.run (I.ofWorld w) (s.dom w)).Admits⟩ :=
  ⟨rfl, FrameStep.compile_eq s⟩

/-- The step's certificate and the backend's two. -/
theorem compilation_length {I : Solidity.Roadmap.IntrinsicSpec} {C : Contract} {Γ Δ : Ctx}
    (s : FrameStep I C Γ Δ) : s.certs.length = 3 := rfl

/-- The optimizing chain is certified as a whole by its list's fold. -/
theorem optimize_certified {C : Contract} {Γ Δ : Ctx} (n : Nat) :
    (optimizeChain (C := C) (Γ := Γ) (Δ := Δ) n).certs.length = 11 * n + 2 ∧
      Nonempty (Cert (optimizeChain (C := C) (Γ := Γ) (Δ := Δ) n).pass) :=
  ⟨optimizeChain_length n, ⟨(optimizeChain n).certs.cert⟩⟩

end Solidity.Backend.Passes.Cert.Checks

#print axioms Solidity.Backend.Passes.Cert.compileOptimized_certified
#print axioms Solidity.Backend.Passes.Cert.Checks.optimize_certified
#print axioms Solidity.Backend.Passes.Cert.spec_no_compilation
