import Solidity.Site.Playground.LoopReturn
import Solidity.Site.Playground.LoopReturnUnroll

/-! # `HasLoopReturnEq`, discharged

`hasLoopReturn_eq` proves the hypothesis `HasLoopReturnEq`. The unroll
invariance of `hasLoopReturn` still takes `HasReturnEq`: `RawStmt.hasReturn` is
`RawStmt.anyDeep`, a `partial def`, so its equation is not provable here. -/

namespace Solidity.Site.Playground.LoopReturnProof

open Solidity Solidity.Frontend Solidity.Tools.DirectRuntime

/-- `Frontend.hasLoopReturn` meets its defining equation. -/
theorem hasLoopReturnEq : HasLoopReturnEq := hasLoopReturn_eq

/-- `unrollStmt` keeps `hasLoopReturn`, given the defining equation `HasReturnEq` as a named hypothesis. -/
theorem hasLoopReturn_unrollStmt (hR : HasReturnEq) (s : RawStmt) :
    hasLoopReturn (unrollStmt s) = hasLoopReturn s :=
  hasLoopReturn_unrollStmt_of_eq hasLoopReturnEq hR s

/-- List form of `hasLoopReturn_unrollStmt`. -/
theorem any_hasLoopReturn_unrollLoops (hR : HasReturnEq) (ss : List RawStmt) :
    (unrollLoops ss).any hasLoopReturn = ss.any hasLoopReturn :=
  any_hasLoopReturn_unrollLoops_of_eq hasLoopReturnEq hR ss

end Solidity.Site.Playground.LoopReturnProof
