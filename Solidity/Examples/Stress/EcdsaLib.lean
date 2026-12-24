import Solidity.Examples.Stress.EcdsaLib.Forms
import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Closers

/-!
# Stress test: an ECDSA recovery contract (work in progress)
-/

namespace Solidity.Examples.Stress.EcdsaLib
local instance : InContract := ⟨EcdsaLib⟩
open scoped Scoped

theorem constructor_spec : ⊢ spec!{ constructor } := by sol_prove
theorem transferOwnership_spec : ⊢ spec!{ transferOwnership } := by sol_prove
theorem setAuthority_spec : ⊢ spec!{ setAuthority } := by sol_prove
theorem setPaused_spec : ⊢ spec!{ setPaused } := by sol_prove

end Solidity.Examples.Stress.EcdsaLib
