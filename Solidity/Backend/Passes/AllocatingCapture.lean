import Solidity.Backend.Passes.MappedTail
import Solidity.Backend.Passes.CaptureControls
import Solidity.Backend.Passes.AllocatingControls

/-! Actual allocation followed by capture and typed reference-context
extension. Both selected maps and allocator growth are uniform over tails. -/
namespace Solidity.Backend.Passes.AllocatingCapture
open Solidity.Evm Solidity.Evm.Memory Solidity.Evm.Compiler
open Solidity.Backend.Passes.Controls.Fixture
open Solidity.Backend.Passes.AllocatingControls

def captureAlias : Prog C Γ (.mem (.array (.prim .uint)) :: Γ) :=
  .cons CaptureControls.capture (.cons CaptureControls.aliasStmt .nil)

theorem capture_source : captureAlias.run σ =
    .ok ⟨CaptureControls.afterAlias, List.prefix_refl _⟩ := by
  have ha : CaptureControls.aliasStmt.run CaptureControls.afterCapture =
      .ok ⟨CaptureControls.afterAlias, List.prefix_refl _⟩ := by with_unfolding_all rfl
  rw [captureAlias, Prog.run_cons_ok CaptureControls.source_capture,
    Prog.run_cons_ok ha, Prog.run_nil]
  rfl






end Solidity.Backend.Passes.AllocatingCapture
