import Solidity.Examples.SumInvariants.Operations

namespace Solidity.Examples.SumInvariants.Accounting
open MappingSum
variable {C : Contract}
abbrev balances (hm : C.rootType "balanceOf" = some MapTy) : MapSlot C := ⟨_, hm⟩
abbrev supply (hp : C.rootType "totalSupply" = some (.prim .uint)) : SRef C (.prim .uint) := .ofRoot _ hp
variable {hm : C.rootType "balanceOf" = some MapTy} {hp : C.rootType "totalSupply" = some (.prim .uint)}
  {s t : Storage C} {k v a : Word}
attribute [local irreducible] bsum
/-- Checked uint conversion. -/ theorem checked {x : Int} (h : PrimTy.uint.ofInt? x = some v) : v.val = x := by
  simp only [PrimTy.ofInt?] at h; split at h <;> cases h; rfl
/-- Zero balances at deployment. -/ theorem initial : conserved hm hp (Storage.init C) := by
  unfold conserved equals; rw [MapSlot.initial]; unfold readWord Storage.find Storage.init
  dsimp only [SRef.ofRoot]; rw [SFields.dflt_get hp]; rfl
/-- Frame an allowance write. -/ theorem allowance {p : SRef C (.prim .uint)} {x : SVal (.prim .uint)}
    (hi : conserved hm hp s) (e : p.root = "allowance") (hs : s.save p x = some t) : conserved hm hp t := by
  unfold conserved equals
  rw [MapSlot.frame _ (by rw [e]; exact (by decide : "allowance" ≠ "balanceOf")) hs, read_frame _ hs]
  · exact hi
  · rw [SRef.labels_eq, SRef.labels_eq, e]; rfl
/-- Difference between the balance sum and supply between the two writes. -/
def Gap (hm : C.rootType "balanceOf" = some MapTy) (hp : C.rootType "totalSupply" = some (.prim .uint))
    (s : Storage C) (d : Int) := (balances hm).sum s = readWord s (supply hp) + d
/-- First write of mint or burn. -/ theorem balanceFirst {d : Int} (hi : conserved hm hp s)
    (hc : v.val = readWord s ((balances hm).cell k) + d)
    (hs : s.save ((balances hm).cell k) (.prim v) = some t) : Gap hm hp t d := by
  change (balances hm).sum s = readWord s (supply hp) at hi
  unfold Gap; rw [MapSlot.sum_save _ _ _ _ _ hs, read_frame _ hs, hc, hi]
  · omega
  · rw [SRef.labels_eq, SRef.labels_eq]; rfl
/-- Checked balance subtraction. -/ theorem debit (hi : conserved hm hp s)
    (hc : compoundT .sub .uint (readWord s ((balances hm).cell k)) a.val = some v)
    (hs : s.save ((balances hm).cell k) (.prim v) = some t) : Gap hm hp t (-a.val) := by
  apply balanceFirst hi _ hs; rw [← Int.sub_eq_add_neg]; exact checked hc
/-- Checked supply increase. -/ theorem mintSupply (hi : conserved hm hp s)
    (hc : compoundT .add .uint (readWord s (supply hp)) a.val = some v)
    (hs : s.save (supply hp) (.prim v) = some t) : Gap hm hp t (-a.val) := by
  change (balances hm).sum s = readWord s (supply hp) at hi
  have hv := checked (x := readWord s (supply hp) + a.val) hc
  unfold Gap; rw [MapSlot.frame _ (by exact (by decide : "totalSupply" ≠ "balanceOf")) hs, read_save hs, hv, hi]
  omega
/-- Final supply write. -/ theorem finishSupply {d : Int} (hi : Gap hm hp s d) (hc : v.val = readWord s (supply hp) + d)
    (hs : s.save (supply hp) (.prim v) = some t) : conserved hm hp t := by
  unfold conserved equals
  rw [MapSlot.frame _ (by exact (by decide : "totalSupply" ≠ "balanceOf")) hs, read_save hs, hc]; exact hi
/-- Unchecked supply decrease after debit. -/ theorem burn (hi : Gap hm hp s (-a.val))
    (hc : compoundT .subW .uint (readWord s (supply hp)) a.val = some v)
    (hs : s.save (supply hp) (.prim v) = some t) : conserved hm hp t := by
  apply finishSupply hi _ hs; unfold Gap at hi
  have hv := checked (x := (readWord s (supply hp) - a.val) % Semantics.uintBound) hc
  have := (balances hm).le_sum s a; have := bounds s (supply hp)
  have := bounds s ((balances hm).cell a); have := PrimTy.uint_nonneg a
  rw [hv, Int.emod_eq_of_lt (by omega) (by omega)]; omega
/-- The recipient's intermediate balance fits with the credit even on a self-transfer. -/
theorem credit (hi : Gap hm hp s (-a.val)) {op : BinOp} (hop : op = .add ∨ op = .addW)
    (hc : compoundT op .uint (readWord s ((balances hm).cell k)) a.val = some v)
    (hs : s.save ((balances hm).cell k) (.prim v) = some t) : conserved hm hp t := by
  unfold Gap at hi
  have hv : v.val = readWord s ((balances hm).cell k) + a.val := by
    rcases hop with rfl | rfl
    · exact checked hc
    · have h := checked (x := (readWord s ((balances hm).cell k) + a.val) % Semantics.uintBound) hc
      have := bounds s (supply hp); have := bounds s ((balances hm).cell k)
      have := PrimTy.uint_nonneg a; have := (balances hm).le_sum s k
      rw [h, Int.emod_eq_of_lt (by omega) (by omega)]
  change (balances hm).sum t = readWord t (supply hp)
  rw [MapSlot.sum_save _ _ _ _ _ hs, read_frame _ hs, hv, hi]
  · omega
  · rw [SRef.labels_eq, SRef.labels_eq]; rfl
end Solidity.Examples.SumInvariants.Accounting
