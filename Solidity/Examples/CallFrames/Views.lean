import Solidity.Calculus.CallFrames.Parting
import Solidity.Calculus.CallFrames.Reads
import Solidity.Calculus.WalkSyntax

/-! # A view past a write, and when two entries are apart

`getFee()` runs the same past a write of `total`; `balances[to]` and
`balances[c]` are apart where `c` and `to` differ. -/

namespace Solidity.Examples.CallFrames.Views

open Solidity.CallFrames

/-- A total, a fee and balances. -/
def Bank : Contract := contract!{ uint total; uint fee; mapping(address => uint) balances; }

/-- The body of `getFee() returns (uint r)`: `r = fee;`. -/
def getFee : Prog Bank ([.val .uint] ++ []) [.val .uint] :=
  .cons (.assignLocal .here (.read (.root "fee" rfl))) .nil

/-- **Entered past any change of `total` alone, `getFee` runs the same.** -/
theorem getFee_framed (x : Var) (σ : State Bank []) {st' : Storage Bank}
    (h : FramedBy (LocSet.shapes σ [⟨_, .root "total" rfl⟩]) σ.storage st') :
    let ret : CallRet [] [.val .uint] _ := .rets (.snoc .nil .uint x)
    Prog.run (ret.enterT (σ.withStorage st')).st getFee =
      (Prog.run (ret.enterT σ).st getFee).map (swap st') :=
  (reads_framed (R := [⟨_, .root "fee" rfl⟩]) (ret := .rets (Γ := []) (.snoc .nil .uint x))
    rfl rfl σ (LocSet.disjoint_sound (L := [⟨_, .root "total" rfl⟩]) rfl σ) h).2

/-- `balances[k]`, `k` a local. -/
def entry {Γ : Ctx} (k : Idx Γ (.val .uint)) : LocPat Bank Γ (.prim .uint) :=
  .index .map (.root "balances" rfl) (.local k)

/-- A callee's `balances[to]`, read with the caller's `c` around it, is apart
from what the term `balances[c]` denotes where `c` and `to` differ. -/
theorem entry_apart (σ : State Bank [.val .uint, .val .uint]) (hne : σ.env.2.1 ≠ σ.env.1)
    {r : SRef Bank (.prim .uint)}
    (hr : (entry (.there .here)).tm.map (·.denote σ) = some (.ref r)) :
    ∃ s, (entry .here).sym.shape (σ.thin (.keep (.drop .refl))) = some s ∧ s.Apart r := by
  obtain ⟨s, hs, hf⟩ := LocPat.tm_fits σ (entry (.there .here)) rfl r (Option.some.inj hr)
  refine ⟨_, rfl, (Sym.same_sound (d := (entry .here).sym.wk (.keep (.drop .refl)))
    (fun ⟨fs, h, hh⟩ => ?_) (Sym.shape_wk _ σ _) hs).apart hf⟩
  cases h
  exact hne (Option.some.inj (hh _ (.head _)))

end Solidity.Examples.CallFrames.Views
