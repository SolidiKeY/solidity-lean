import Solidity.Yul.Views.Generic.CheckedWrite

/-!
# How a family computes its live inventory

A `Traversal` is two partial computations of the same path list: from the actual typed
source state, and from a raw map. Its two laws say they agree on any viewed store. A
checked write needs nothing else about how a family finds its paths.
-/
namespace Solidity.Yul.Views.Generic

structure Traversal (E : Source.Env) (a : Roadmap.Address) where
  source? : ∀ {Γ}, Source.Fr → Source.EMState E Γ → Option (List (ScalarPath E.layout (E.lay a)))
  snapshot? : SlotView → Option (List (ScalarPath E.layout (E.lay a)))
  source_of_snapshot : ∀ {Γ} (F : Source.Fr) (s : Source.EMState E Γ) (m : SlotView) cs, F.this = a →
    snapshot? m = some cs → finiteView cs (s.2.ex.world.accounts a).storage m → source? F s = some cs
  snapshot_of_source : ∀ {Γ} (F : Source.Fr) (s : Source.EMState E Γ) (m : SlotView) cs, F.this = a →
    source? F s = some cs → finiteView cs (s.2.ex.world.accounts a).storage m → snapshot? m = some cs

end Solidity.Yul.Views.Generic
