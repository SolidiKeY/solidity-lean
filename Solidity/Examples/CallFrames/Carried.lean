import Solidity.Calculus.CallFrames.Contract
import Solidity.Calculus.WalkSyntax
import Solidity.Calculus.Close

/-!
# A fact carried over an effectful call

`deposit(4);` writes `total` only, so the caller still finds `fee == 3` past
it: by a frame fact, and by carrying `fee == 3`.  The callee's contract says
nothing of `fee`, and `useContract` would forget it with the rest of the
storage.
-/

namespace Solidity.Examples.CallFrames.Carried

open Solidity.CallFrames
open scoped Scoped

/-- A total and a fee. -/
def Pool : Contract := contract!{
  uint total;
  uint fee;
  function deposit(uint v) { total += v; }
}

local instance : InContract := ⟨Pool⟩

/-- `assignable total;`. -/
def totalSet : LocSet Pool [.val .uint] := [⟨_, .root "total" rfl⟩]

/-- `fee` is outside `total`, so it reads the same past the frame. -/
theorem fee_kept {σ : State Pool [.val .uint]} {st st' : Storage Pool}
    (h : FramedBy (totalSet.shapes σ) st st') {r : SRef Pool (.prim .uint)} (hr : r.root = "fee") :
    st'.obs.word (.ref r) = st.obs.word (.ref r) := by
  have hf : st'.find r = st.find r := h.find r fun s hs => .inl (by
    cases List.mem_singleton.1 hs
    exact hr ▸ show ("total" : Name) ≠ "fee" by decide)
  simp only [Storage.find, SVal.find_eq_findM] at hf
  exact congrArg SVal.wordOf hf

/-- By the frame fact `fee = \old(fee)`. -/
theorem deposit_fee : ⊨ᶠ dl!{ fee == 3 → [ deposit(4); ] fee == 3 } := by
  refine useContractFrame_of_valid (H := .pre .nil _) (A := totalSet)
    (F := cdlIn![uint v, old, oldNet]{ find(storage, fee) = find(old, fee) })
    (req := cdlIn![uint v]{ true }) (ens := cdlIn![uint v, old, oldNet]{ true })
    ?hF ?hc ?pre ?post (by rfl) (by rfl) (by rfl) (by rfl)
  case hF =>
    intro σ a _ st h
    exact congrArg some (fee_kept h rfl)
  case hc =>
    sol_symex
    sol_close
  case pre =>
    sol_symex
    sol_close
  case post =>
    sol_symex
    sol_close

/-- By carrying `fee == 3` itself; `χ` is `true`, as no key has to differ. -/
theorem deposit_fee_carried : ⊨ᶠ dl!{ fee == 3 → [ deposit(4); ] fee == 3 } := by
  refine useContractKeep (H := .pre .nil _) (A := totalSet) (χ := cdlIn![]{ true })
    (ψ := cdlIn![]{ fee == 3 }) (req := cdlIn![uint v]{ true })
    (ens := cdlIn![uint v, old, oldNet]{ true })
    ?hψ (FunContract.ofValid' (args := .snoc .nil .uint (.user "v") (.simple (.lit 4 rfl))) ?hc) ?pre ?keep ?post (by rfl) (by rfl) (by rfl) (by rfl)
  case hψ =>
    intro σ _ a _ st h hψ
    exact (congrArg some (fee_kept h rfl)).trans hψ
  case hc =>
    sol_symex
    sol_close
  case pre =>
    sol_symex
    sol_close
  case keep =>
    sol_symex
    sol_close
  case post =>
    sol_symex
    sol_close

end Solidity.Examples.CallFrames.Carried
