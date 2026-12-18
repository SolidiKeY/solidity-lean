import Solidity.Calculus.CallPatterns.Sound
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

/-- The pattern prints as its source. -/
example : Prog.toStr [] (.cons (.declLocal .uint (.user "a") (some (.simple (.lit 7 rfl))))
      (.cons (SafeCall.stmt ⟨.local .here, .transfer (.lit 2 rfl) (.lit 3 rfl)⟩) .nil) :
      Prog Holder [] _) =
    "uint a = 7; try address(a).transfer(2, 3) returns (bool ok) { require(ok); } \
      catch Error(string memory) { revert(); } catch Panic(uint) { revert(); } \
      catch { revert(); }" := rfl

/-! Runs against the transaction's outcomes: a `true` return passes, `false`
and an empty return revert in the model (SafeERC20 accepts the empty one:
the `standardERC20` premise rules it out). -/

private def transferCall : SafeCall Holder [.val .uint] :=
  ⟨.local .here, .transfer (.lit 2 rfl) (.lit 3 rfl)⟩

private def withOutcome (r : ExtResult) : State Holder [.val .uint] :=
  ({ State.init Holder with tx := { ext := [(⟨⟨7, rfl⟩, "transfer", [.uint ⟨2, rfl⟩, .uint ⟨3, rfl⟩]⟩, r)] } }
    : State Holder []).push (t := .val .uint) ⟨7, rfl⟩

example : strictAccepts (transferCall.outcome (withOutcome (.ok [⟨1, rfl⟩]))) = true := rfl
example : strictAccepts (transferCall.outcome (withOutcome (.ok [⟨0, rfl⟩]))) = false := rfl
example : strictAccepts (transferCall.outcome (withOutcome (.ok []))) = false := rfl
example : safeAccepts (transferCall.outcome (withOutcome (.ok []))) = true := rfl
example : transferCall.stmt.runR (withOutcome (.ok [])) ≠
    transferCall.safeResult (withOutcome (.ok [])) :=
  transferCall.run_ne_safe_of_empty _ rfl
example : ¬ transferCall.StandardReturn (withOutcome (.ok [])) := fun h => h rfl

/-- The keys each pattern names. -/
example (σ : State Holder [.val .uint]) :
    ProtocolPremise.reportKeys (transferCall.safePremises σ) = ["standardERC20"] := rfl

/-- `transfer(2, 3)` moves 3 tokens from this contract to address 2 on the
token's ledger; an `approve` moves none. -/
example (pre post : TokenLedger) :
    (transferCall.move (withOutcome (.ok [])) pre post 3).map (fun m => (m.dst, m.amount)) =
      some (2, 3) := rfl
example (σ : State Holder [.val .uint]) (pre post : TokenLedger) :
    (⟨.local .here, .approve (.lit 2 rfl) (.lit 3 rfl)⟩ : SafeCall Holder [.val .uint]).move
      σ pre post 0 = none := rfl

#print axioms Solidity.CallPatterns.SafeCall.callbackFree
#print axioms Solidity.CallPatterns.externalCallPatterns_sound

end Solidity.Examples.CallPatterns.ERC20
