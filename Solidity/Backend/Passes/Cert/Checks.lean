import Solidity.Backend.Passes.Cert.Optimize
import Solidity.Backend.Passes.Cert.SessionGap
import Solidity.Roadmap.G49Final.CertPipeline

/-! Checks of the backend certificate chain: the composed certificate has the
type of a `Cert` of the composed pass, and the domain is inhabited. -/
namespace Solidity.Backend.Passes.Cert.Checks

open Solidity.Evm
open Solidity.Roadmap (Pass Cert)
open InternalFlow.RuntimeFrame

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

/-- The optimizing entry's certificates apply to every program the checked entry
accepts, if it and its optimized form have no `assert`. -/
theorem optimized_applies {C : Contract} {Γ Δ : Ctx} (n b : Nat) (F : Frag Γ)
    (P : Solidity.Prog C Γ Δ) (h : Source.Compiles ⟨b, F, P⟩) (free : (P.optimize n).asserts = false) :
    ∃ r, compileOptimized n b F P = some r ∧
      ∀ e : World C Γ MachineV2, r.result.Input e.L e.frame e.base e.state e.machine.base →
        (P1LangV2.targetPrefix e.machine.base.self e.machine.calls.length
          (runV2 (lift r.result.code) e.machine)).Le (P1LangV2.sourcePrefix (P.run e.state)) := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp h.1
  have accepted : ∃ r, compileOptimized n b F P = some r ∧ r.program.asserts = false := by
    unfold compileOptimized
    split
    · exact ⟨_, rfl, free⟩
    · exact ⟨_, congrArg (Option.map _) hq, h.2⟩
  exact accepted.imp fun _ ⟨hr, clean⟩ => ⟨hr, compileOptimized_refines n b F P hr clean⟩

/-- The empty program meets those premises after one round. -/
example {C : Contract} {Γ : Ctx} (b : Nat) (F : Frag Γ) :=
  optimized_applies (C := C) 1 b F .nil (nil_compiles b F) (by
    rw [show (.nil : Solidity.Prog C Γ Γ).optimize 1 = .nil by
      simp only [Solidity.Prog.optimize]; rfl]; rfl)

/-- The concrete sessions have no frame step. -/
example {F : Solidity.Roadmap.Fixed} {C Γ Δ} :
    FrameStep (Solidity.Semantics.IntrinsicSession.spec F) C Γ Δ → False := spec_no_frameStep F

open Solidity.Roadmap.G49Final in
/-- `certPipeline_fold` at the backend's own list, behind a frame step. -/
example {I S C Γ Δ V} (s : FrameStep I C Γ Δ) (lowering : Solidity.Roadmap.Lowering S I)
    (execution : Solidity.Roadmap.Execution (machineV2 C Γ) V) (source art artifact) (e r) :=
  certPipeline_fold lowering (.cons s.cert backendCerts s.closed) s.dom execution source art
    artifact e r

end Solidity.Backend.Passes.Cert.Checks
