import Solidity.Backend.Passes.Cert.Langs

/-!
# Lifting emitted code to the version-2 machine as a certified pass

`liftPass : Pass (machine C Γ) (machineV2 C Γ)` maps a code image to
`lift code` (each core instruction as its version-2 `base` instruction),
keeping the worlds it is emitted for. A version-2 world is read as a core
world through its machine's base. `liftCert` is derived from the existing
`lift_prefix_exact`: for every machine, the version-2 observation of the
lifted code is the core observation, with no new event or data.
-/
namespace Solidity.Backend.Passes.Cert

open Solidity.Evm
open Solidity.Roadmap (Event Outcome Prefix Lang Pass Cert)
open Solidity.Backend.InternalFlow.RuntimeFrame

variable {C : Contract} {Γ : Ctx}

/-- Lifting as a pass: total, the same admitted worlds. -/
def liftPass : Pass (machine C Γ) (machineV2 C Γ) where
  Dom _ := True
  run p _ := ⟨lift p.code, p.admits⟩
  envAbs := World.toBase

/-- **The lifting certificate**, from `lift_prefix_exact`. -/
def liftCert : Cert (liftPass (C := C) (Γ := Γ)) where
  envSound _ _ := trivial
  envOnto e _ := ⟨e.ofBase, trivial, rfl⟩
  need _ _ _ _ := ()
  need_ok p _ e _ _ _ _ admits := by
    refine ⟨trivial, trivial, admits, ?_⟩
    change (P1Lang.targetPrefix (Evm.run p.code e.machine.base)).Le
      (P1LangV2.targetPrefix e.machine.base.self e.machine.calls.length
        (runV2 (lift p.code) e.machine))
    rw [P1LangV2.lift_prefix_exact]
    exact Prefix.Le.refl _
  back p _ e _ _ _ admits := by
    refine ⟨(), trivial, admits, ?_⟩
    change (P1LangV2.targetPrefix e.machine.base.self e.machine.calls.length
        (runV2 (lift p.code) e.machine)).Le (P1Lang.targetPrefix (Evm.run p.code e.machine.base))
    rw [P1LangV2.lift_prefix_exact]
    exact Prefix.Le.refl _

end Solidity.Backend.Passes.Cert
