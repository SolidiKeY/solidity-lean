import Solidity.Backend.Passes.Cert.Compile
import Solidity.Backend.Passes.Cert.Lift
import Solidity.Roadmap.G49Final.CertList

/-!
# The backend certificate chain

`backendPass` is `compilePass` followed by `liftPass` (`Pass.comp`; lifting
is total, so the closure obligation is trivial). `backendCerts` lists their
certificates and `backendCert` is the list's fold,
`Cert.comp compileCert liftCert`. Its type is
`Cert (backendPass : Pass (intrinsic C Γ Δ) (machineV2 C Γ))`.

This is **not** yet the pass `Roadmap.Compilation.cert` needs. That field
asks for `Pass I.lang Asm` with `I : IntrinsicSpec`, a total `dom`, and
session-level environments, resources and hash premises. `intrinsic` has
none of these: one world per environment, `Res := Unit`, every environment
allowed, and a partial domain (`Source.Compiles`). No `IntrinsicSpec` can
have it as its `lang`. `Adapter.lean` closes the gap given an explicit
session-to-frame step (`FrameStep`), and `SessionGap.lean` shows that the
concrete `IntrinsicSession.spec` has none. `Optimize.lean` puts the optimizer's
stages in front of this chain. `backend_run` shows the composed pass emits
the checked entry's own code, lifted. `backend_refines` is what the
certificate gives for one program (`Cert.refines`). `nil_compiles` shows the
domain is inhabited. No world satisfying `Admits` is exhibited here.
-/
namespace Solidity.Backend.Passes.Cert

open Solidity.Evm Solidity.Evm.Compiler
open Solidity.Roadmap (Event Outcome Prefix Lang Pass Cert RefinesUnder)
open Solidity.Roadmap.G49Final (CertList)
open Solidity.Backend.InternalFlow.RuntimeFrame

variable {C : Contract} {Γ Δ : Ctx}

/-- The checked entry, then lifting to the version-2 machine. -/
def backendPass : Pass (intrinsic C Γ Δ) (machineV2 C Γ) :=
  Pass.comp compilePass liftPass fun _ _ => trivial

/-- The backend's certificates: the checked entry (one entry for all of its
branches, as `correct_exact` covers them) and the lift. -/
noncomputable def backendCerts : CertList (backendPass (C := C) (Γ := Γ) (Δ := Δ)) :=
  .cons compileCert (.one liftCert) fun _ _ => trivial

/-- **The composed backend certificate**: `Cert.comp` of the per-pass ones. -/
def backendCert : Cert (backendPass (C := C) (Γ := Γ) (Δ := Δ)) :=
  Cert.comp compileCert liftCert fun _ _ => trivial

/-- It is the list's fold. -/
theorem backendCerts_cert :
    (backendCerts (C := C) (Γ := Γ) (Δ := Δ)).cert = backendCert := rfl

/-- The composed pass emits the accepted result's code, lifted, for the
worlds the entry admits. -/
theorem backend_run (p : Source C Γ Δ) (h : p.Compiles) :
    (backendPass (C := C) (Γ := Γ) (Δ := Δ)).run p h = ⟨lift (p.result h).code, p.Admits⟩ :=
  rfl

/-- What the chain gives for one compiled program and version-2 world. -/
theorem backend_refines (p : Source C Γ Δ) (h : p.Compiles) (e : World C Γ MachineV2) :
    RefinesUnder (fun _ : Unit => True) (fun _ : Unit => True) (fun _ => p.Admits e.toBase)
      (fun _ => True) (fun _ => p.Admits e.toBase)
      (fun _ => P1LangV2.sourcePrefix (p.prog.run e.state))
      (fun _ => P1LangV2.targetPrefix e.machine.base.self e.machine.calls.length
        (runV2 (lift (p.result h).code) e.machine)) :=
  backendCert.refines p h e trivial

/-- Control: the empty program is in the chain's domain at every base and
fragment. -/
theorem nil_compiles (b : Nat) (F : Frag Γ) : (⟨b, F, .nil⟩ : Source C Γ Γ).Compiles := by
  constructor <;> rfl

end Solidity.Backend.Passes.Cert
