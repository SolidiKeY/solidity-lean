import Solidity.Examples.SumInvariants.Operations

namespace Solidity.Examples.SumInvariants
open MappingSum

variable {C : Contract}

abbrev balances (hm : C.rootType "balanceOf" = some MapTy) : MapSlot C := ⟨_, hm⟩
abbrev supply (hp : C.rootType "totalSupply" = some (.prim .uint)) :
    SRef C (.prim .uint) := .ofRoot _ hp

variable {hm : C.rootType "balanceOf" = some MapTy}
  {hp : C.rootType "totalSupply" = some (.prim .uint)}
  {s t : Storage C} {k v a : Word}

attribute [local irreducible] bsum

/-- Any observed token amount is an unsigned word. -/
theorem bounds (s : Storage C) (p : SRef C (.prim .uint)) :
    0 ≤ readWord s p ∧ readWord s p < Semantics.uintBound := by
  unfold readWord
  split
  · exact word_bounds _
  · decide

/-- Intermediate accounting after one of two writes. -/
def Gap (hm : C.rootType "balanceOf" = some MapTy)
    (hp : C.rootType "totalSupply" = some (.prim .uint)) (s : Storage C) (d : Int) :=
  (balances hm).sum s = readWord s (supply hp) + d

/-- The accounting invariant holds before any calls. -/
theorem initial : conserved hm hp (Storage.init C) := by
  change (balances hm).sum (Storage.init C) = readWord (Storage.init C) (supply hp)
  rw [MapSlot.initial]
  unfold readWord Storage.find Storage.init
  dsimp only [supply, SRef.ofRoot]
  rw [SFields.dflt_get hp]
  rfl

/-- Allowance writes cannot change either side of the accounting invariant. -/
theorem allowance {p : SRef C (.prim .uint)} {x : SVal (.prim .uint)}
    (hi : conserved hm hp s) (e : p.root = "allowance") (hs : s.save p x = some t) :
    conserved hm hp t := by
  change (balances hm).sum t = readWord t (supply hp)
  rw [(balances hm).frame (by rw [e]; exact (by decide : "allowance" ≠ "balanceOf")) hs, read_frame _ hs]
  · exact hi
  · rw [SRef.labels_eq, SRef.labels_eq, e]; rfl

/-- A debit leaves exactly the amount available for credit or burning. -/
theorem debit (hi : conserved hm hp s)
    (hc : compoundT .sub .uint (readWord s ((balances hm).cell k)) a.val = some v)
    (hs : s.save ((balances hm).cell k) (.prim v) = some t) :
    Gap hm hp t (-a.val) := by
  change (balances hm).sum s = readWord s (supply hp) at hi
  have hv := checked (x := readWord s ((balances hm).cell k) - a.val) hc
  unfold Gap
  rw [MapSlot.sum_save _ _ _ _ _ hs, read_frame _ hs, hv, hi]
  · omega
  · rw [SRef.labels_eq, SRef.labels_eq]; rfl

/-- Checked minting of supply creates room for the balance credit. -/
theorem mintSupply (hi : conserved hm hp s)
    (hc : compoundT .add .uint (readWord s (supply hp)) a.val = some v)
    (hs : s.save (supply hp) (.prim v) = some t) :
    Gap hm hp t (-a.val) := by
  change (balances hm).sum s = readWord s (supply hp) at hi
  have hv := checked (x := readWord s (supply hp) + a.val) hc
  unfold Gap
  rw [(balances hm).frame (by change "totalSupply" ≠ "balanceOf"; decide) hs, read_save hs, hv, hi]
  omega

/-- ERC20 mints the balance before increasing supply. -/
theorem mintBalance (hi : conserved hm hp s)
    (hc : compoundT .add .uint (readWord s ((balances hm).cell k)) a.val = some v)
    (hs : s.save ((balances hm).cell k) (.prim v) = some t) :
    Gap hm hp t a.val := by
  change (balances hm).sum s = readWord s (supply hp) at hi
  have hv := checked (x := readWord s ((balances hm).cell k) + a.val) hc
  unfold Gap
  rw [MapSlot.sum_save _ _ _ _ _ hs, read_frame _ hs, hv, hi]
  · omega
  · rw [SRef.labels_eq, SRef.labels_eq]; rfl

/-- Closing a checked mint or burn with a supply write. -/
theorem finishSupply {d : Int} (hi : Gap hm hp s d)
    (hc : v.val = readWord s (supply hp) + d)
    (hs : s.save (supply hp) (.prim v) = some t) : conserved hm hp t := by
  change (balances hm).sum t = readWord t (supply hp)
  rw [(balances hm).frame (by change "totalSupply" ≠ "balanceOf"; decide) hs, read_save hs, hc]
  exact hi

/-- A wrapping supply subtraction following a debit cannot underflow. -/
theorem burn (hi : Gap hm hp s (-a.val))
    (hc : compoundT .subW .uint (readWord s (supply hp)) a.val = some v)
    (hs : s.save (supply hp) (.prim v) = some t) : conserved hm hp t := by
  apply finishSupply hi _ hs
  have hv := checked (x := (readWord s (supply hp) - a.val) % Semantics.uintBound) hc
  have hn := (balances hm).le_sum s a
  have := bounds s (supply hp)
  have := bounds s ((balances hm).cell a)
  have := PrimTy.uint_nonneg a
  unfold Gap at hi
  rw [hv, Int.emod_eq_of_lt (by omega) (by omega)]
  omega

/-- After a debit or checked supply increase, even the largest recipient
balance fits with the credit. This includes a transfer to oneself. -/
theorem credit (hi : Gap hm hp s (-a.val)) {op : BinOp}
    (hop : op = .add ∨ op = .addW)
    (hc : compoundT op .uint (readWord s ((balances hm).cell k)) a.val = some v)
    (hs : s.save ((balances hm).cell k) (.prim v) = some t) : conserved hm hp t := by
  unfold Gap at hi
  have hv : v.val = readWord s ((balances hm).cell k) + a.val := by
    rcases hop with rfl | rfl
    · exact checked hc
    · have h := checked (x := (readWord s ((balances hm).cell k) + a.val) % Semantics.uintBound) hc
      have := bounds s (supply hp)
      have := bounds s ((balances hm).cell k)
      have := PrimTy.uint_nonneg a
      have := (balances hm).le_sum s k
      rw [h, Int.emod_eq_of_lt (by omega) (by omega)]
  change (balances hm).sum t = readWord t (supply hp)
  rw [MapSlot.sum_save _ _ _ _ _ hs, read_frame _ hs, hv, hi]
  · omega
  · rw [SRef.labels_eq, SRef.labels_eq]; rfl

end Solidity.Examples.SumInvariants
