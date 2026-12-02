import Solidity.Tools.Goal
import Solidity.TrustSurface.Extract

/-! The plan goal `trustedSurfaceClosed` (`va1-trust-surface`), one module per goal. -/

namespace Solidity.Goals

open Solidity.Goal

@[goal Solidity.Main.trusted_surface_closed "ts1-trusted-surface-closed"]
def trustedSurfaceClosedV2 : Prop :=
  ∀ name : String,
    name ∈ Solidity.TrustSurface.mainTrustedSurfaceNames →
    name ∈ Solidity.TrustSurface.pinnedAllowedNamesV2

@[goal Solidity.Main.trusted_surface_closed "va1-trust-surface"]
def trustedSurfaceClosed : Prop := trustedSurfaceClosedV2

end Solidity.Goals
