import Solidity.Calculus.CallFrames.Agree
import Solidity.Calculus.CallFrames.Sound
import Solidity.Calculus.WalkSyntax

/-!
# Two callees, framed

`mint` and `count` are checked against their `assignable` sets, so every run
that ends keeps each location outside: `fee`, and what is disjoint from the set.
-/

namespace Solidity.Examples.CallFrames.Callees

open Solidity.CallFrames

/-- Balances, their total and a fee. -/
def Token : Contract := contract!{
  uint total;
  uint fee;
  mapping(address => uint) balances;
}

/-- `address to, uint v`, the innermost first; an address is a number. -/
abbrev Params : Ctx := [.val .uint, .val .uint]

/-- `v`. -/
def v : Val Token Params .uint := .simple (.local .here)

/-- `mint(to, v)`: `balances[to] = v; total += v;`. -/
def mint : Prog Token ([] ++ Params) Params :=
  .cons (.assign (.index .map (.loc (.root "balances" rfl)) (.simple (.local (.there .here))))
    (.val v)) (.cons (.opAssign .add rfl rfl (.root "total" rfl) v) .nil)

/-- `count(to, v)`: `while (v > 0) { v -= 1; total++; }`. -/
def count (a : LoopAnn Token Params) : Prog Token ([] ++ Params) Params :=
  .cons (.loop a (.binop .gt rfl rfl v (.simple (.lit 0 rfl)))
    (.cons (.opAssign .sub rfl rfl (.local .here) (.simple (.lit 1 rfl)))
      (.cons (.incDec .postInc rfl (.root "total" rfl)) .nil))) .nil

/-- `assignable balances[to], total;`. -/
def mintSet : LocSet Token Params :=
  [⟨_, .index .map (.root "balances" rfl) (.local (.there .here))⟩, ⟨_, .root "total" rfl⟩]

/-- `mint` is refused without `total`. -/
example : assigns (rs := []) mintSet mint = true := rfl
example : assigns (rs := []) (mintSet.take 1) mint = false := rfl

/-- **`mint` writes `balances[to]` and `total` only.** -/
theorem mint_kept (σ : State Token Params) {o : Out Token σ.H Params}
    (h : Prog.run σ mint = .ok o) : Kept (mintSet.shapes σ) σ o.st :=
  assigns_sound (ret := .none (Γ := [])) rfl rfl σ h

/-- So it keeps `fee`. -/
theorem mint_keeps_fee (σ : State Token Params) {o : Out Token σ.H Params}
    (h : Prog.run σ mint = .ok o) (r : SRef Token (.prim .uint)) (hr : r.root = "fee") :
    o.st.storage.find r = σ.storage.find r := by
  refine (mint_kept σ h).storage.find r fun s hs => .inl ?_
  rw [hr]
  simp only [LocSet.shapes, shapesOf, LocSet.syms, mintSet, List.map_cons, List.map_nil] at hs
  rcases List.mem_cons.1 hs with rfl | hs
  · exact show ("balances" : Name) ≠ "fee" by decide
  · rcases List.mem_cons.1 hs with rfl | hs
    · exact show ("total" : Name) ≠ "fee" by decide
    · cases hs

/-- **`count` writes `total` only**, however often its loop runs. -/
theorem count_kept (a : LoopAnn Token Params) (σ : State Token Params)
    {o : Out Token σ.H Params} (h : Prog.run σ (count a) = .ok o) :
    Kept (LocSet.shapes σ [⟨_, .root "total" rfl⟩]) σ o.st :=
  assigns_sound (A := [⟨_, .root "total" rfl⟩]) (ret := .none (Γ := [])) rfl rfl σ h

/-- Past `count`, the storage agrees with the one before on every set disjoint
from `total`: on `fee, balances[*]`. -/
theorem count_agrees (a : LoopAnn Token Params) (σ : State Token Params)
    {o : Out Token σ.H Params} (h : Prog.run σ (count a) = .ok o) :
    AgreeOn (LocSet.shapes σ [⟨_, .root "fee" rfl⟩, ⟨_, .all .map (.root "balances" rfl)⟩])
      σ.storage o.st.storage :=
  .ofFrame (LocSet.disjoint_sound (L := [⟨_, .root "total" rfl⟩]) rfl σ) (count_kept a σ h).storage

end Solidity.Examples.CallFrames.Callees
