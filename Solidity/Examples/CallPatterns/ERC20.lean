import Solidity.Calculus.CallPatterns.ERC20
import Solidity.Tools.Run
import Solidity.Calculus.Surface

namespace Solidity.Examples.CallPatterns.ERC20

open Solidity.CallPatterns Semantics

def Holder : Contract := contract!{ uint held; }

local instance : InContract := ⟨Holder⟩

open scoped Scoped

/-- The source spelling of `safeTransferFrom` is the pattern. -/
example : (sol{ uint a = 7;
    try I(a).transferFrom(1, 2, 3) returns (bool ok) { require(ok); } catch { revert(); } }
    : Prog Holder [] _) =
    .cons (.declLocal .uint (.user "a") (some (.simple (.lit 7 rfl))))
      (.cons (SafeCall.stmt ⟨.local .here, .transferFrom (.lit 1 rfl) (.lit 2 rfl) (.lit 3 rfl)⟩) .nil) :=
  rfl

end Solidity.Examples.CallPatterns.ERC20
