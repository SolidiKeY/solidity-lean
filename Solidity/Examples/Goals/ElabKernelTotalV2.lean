import Solidity.Goals.ElabKernelTotalV2

namespace Solidity.Goals

/--
info: open Solidity.Goals.elabKernelTotalV2 ← Solidity.elabKernel_totalV2 plan w1-kernel-total
-/
#guard_msgs in
#roadmap_goal elabKernelTotalV2

/-- Version 2 gives version 1: every consumer of `elabKernelTotal` still applies. -/
example (h : elabKernelTotalV2) : elabKernelTotal := h.1

end Solidity.Goals
