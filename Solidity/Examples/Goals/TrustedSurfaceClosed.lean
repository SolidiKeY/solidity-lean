import Solidity.Goals.TrustedSurfaceClosed
import Solidity.TrustSurface.Closed

/-! Pin for the plan goal `trustedSurfaceClosed`. -/

namespace Solidity.Goals

/--
info: unstated Solidity.Goals.trustedSurfaceClosed ← Solidity.Main.trusted_surface_closed plan va1-trust-surface
-/
#guard_msgs in
#roadmap_goal trustedSurfaceClosed

/--
info: proved Solidity.Goals.trustedSurfaceClosedV2 ← Solidity.Main.trusted_surface_closed plan ts1-trusted-surface-closed
-/
#guard_msgs in
#roadmap_goal trustedSurfaceClosedV2

/--
info: 'Solidity.Main.trusted_surface_closed' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms Solidity.Main.trusted_surface_closed

end Solidity.Goals
