import Solidity.WordLevel.Extension.FixedArrayEvm
import Solidity.Examples.WordLevel.Extension.StoragePaths

/-! `uint[3] a;` at slot `5` through `Yul.Layout.view`, holding `[10, 20, 30]`, with a scalar
`2` at slot `0`: a read, writes of a literal and of an element, and two writes in sequence,
each as a word program and as EVM code. -/

namespace Solidity.Examples.WordLevel.Extension.FixedArrayEvm

open Solidity.WordLevel Solidity.Goals.Shrink
open Solidity.Examples.WordLevel.Extension.StoragePaths (u P a3)

abbrev G : Geometry := Yul.Layout.view.geometry

/-- The machine of `a`: one word already on the stack, zero memory cells. -/
def m0 : Evm.Machine := { Evm.Machine.init with
  stack := [ew 99]
  store := .ofFn fun s => if s = .root 5 then 10 else if s = .root 6 then 20 else
    if s = .root 7 then 30 else if s = .root 0 then 2 else 0 }
def ws0 : WState := ⟨fun _ => 0, physOf m0⟩

theorem sim0 : SimB ws0 m0 := ⟨rfl, fun _ => rfl, fun _ => Nat.pow_pos (by decide)⟩

theorem a3_at : FixedAt ws0.phys.storage (toWord 5) a3 := by
  intro i x hx
  simp only [a3, SVec.toList_cons, SVec.toList_nil] at hx
  rcases i with _ | _ | _ | i <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.getElem?_nil, Option.some.injEq, reduceCtorEq] at hx <;> subst hx <;> rfl

/-- The code of `a[2]` and of `a[1] = 25;`: literal slots, no bounds check. -/
example : (fixedLoad G P (toWord 5) 2).toEvm = [.push (.slot (.root 7)), .sload] ∧
    (fixedStore G P (toWord 5) 1 (.lit (p := .uint) (u 25))).toEvm =
      [.push (ew 25), .mstore 0, .mload 0, .push (.slot (.root 6)), .sstore] := by
  simp only [fixedLoad, fixedStore, WStmt.toEvm, WExpr.toEvm, FixedSrc.compile,
    fixedLoc_eq Yul.Layout.view_geometric]
  exact ⟨rfl, rfl⟩

/-- `a[2]` evaluates to `30`; its code pushes `30` on the kept stack. -/
example : (fixedLoad G P (toWord 5) 2).eval G P ws0 = some 30 ∧
    Evm.run (fixedLoad G P (toWord 5) 2).toEvm m0 = .ok { m0 with stack := [ew 30, ew 99] } 0 := by
  obtain ⟨x, hx, he, hc⟩ := fixedLoad_evm Yul.Layout.view_geometric P a3_at sim0 (u 2) (by decide)
  rw [find_fixed] at hx
  simp only [a3, SVec.toList_cons, SVec.toList_nil] at hx
  cases hx
  exact ⟨he, hc⟩

/-- `a[1] = 25;` holds `[10, 25, 30]`; the scalar at slot `0` keeps its `2`. -/
example : ∃ ws' m', (fixedStore G P (toWord 5) 1 (.lit (p := .uint) (u 25))).run G P ws0 = some ws' ∧
    Evm.run (fixedStore G P (toWord 5) 1 (.lit (p := .uint) (u 25))).toEvm m0 = .ok m' 0 ∧
    FixedAt ws'.phys.storage (toWord 5) (a3.set 1 (.prim (u 25))) ∧
    FixedAt (physOf m').storage (toWord 5) (a3.set 1 (.prim (u 25))) ∧
    (ws'.phys.storage (toWord 0)).val = 2 ∧ m'.stack = [ew 99] := by
  obtain ⟨x, ws', m', hx, _, hr, hc, hw, hf, hf', hk⟩ := fixedStore_evm Yul.Layout.view_geometric P
    (by decide) a3_at sim0 (u 1) (by decide) (.lit (u 25)) trivial
  cases hx
  refine ⟨ws', m', hr, hc, hf, hf', ?_, hk⟩
  rw [hw.frame.1 _ (fixedSlot_ne_scalar (n := 3) (by decide) (.inl (by decide)) (by decide))]
  rfl

/-- `a[0] = a[2];` holds `[30, 20, 30]`. -/
example : ∃ ws' m', (fixedStore G P (toWord 5) 0 (.elem (p := .uint) (u 2))).run G P ws0 = some ws' ∧
    Evm.run (fixedStore G P (toWord 5) 0 (.elem (p := .uint) (u 2))).toEvm m0 = .ok m' 0 ∧
    FixedAt (physOf m').storage (toWord 5) (a3.set 0 (.prim (u 30))) ∧ m'.stack = [ew 99] := by
  obtain ⟨x, ws', m', hx, _, hr, hc, _, _, hf, hk⟩ := fixedStore_evm Yul.Layout.view_geometric P
    (by decide) a3_at sim0 (u 0) (by decide) (.elem (u 2)) (by decide)
  rw [FixedSrc.value, find_fixed] at hx
  simp only [a3, SVec.toList_cons, SVec.toList_nil] at hx
  cases hx
  exact ⟨ws', m', hr, hc, hf, hk⟩

/-- `a[1] = 25; a[1] = 26;` holds `[10, 26, 30]`. -/
example : ∃ m', Evm.run (WStmt.seq (fixedStore G P (toWord 5) 1 (.lit (p := .uint) (u 25)))
      (fixedStore G P (toWord 5) 1 (.lit (p := .uint) (u 26)))).toEvm m0 = .ok m' 0 ∧
    FixedAt (physOf m').storage (toWord 5) (a3.set 1 (.prim (u 26))) ∧ m'.stack = [ew 99] := by
  obtain ⟨x, y, _, _, _, m', hx, hy, _, hc, _, _, _, hf, hk⟩ :=
    fixedStore_two Yul.Layout.view_geometric P (by decide) a3_at sim0 (u 1) (u 1) (by decide)
      (by decide) (.lit (u 25)) (.lit (u 26)) trivial trivial
  cases hx; cases hy
  exact ⟨m', hc, hf.set_same, hk⟩

/-- `a[1] = 25; a[0] = a[1];` holds `25` at slots `5` and `6`: the second write reads the first. -/
example : ∃ m', Evm.run (WStmt.seq (fixedStore G P (toWord 5) 1 (.lit (p := .uint) (u 25)))
      (fixedStore G P (toWord 5) 0 (.elem (p := .uint) (u 1)))).toEvm m0 = .ok m' 0 ∧
    ((physOf m').storage (toWord 6)).val = 25 ∧ ((physOf m').storage (toWord 5)).val = 25 ∧
    m'.stack = [ew 99] := by
  obtain ⟨x, y, _, _, _, m', hx, hy, _, hc, _, _, _, hf, hk⟩ :=
    fixedStore_two Yul.Layout.view_geometric P (by decide) a3_at sim0 (u 1) (u 0) (by decide)
      (by decide) (.lit (u 25)) (.elem (u 1)) trivial (by decide)
  cases hx
  rw [FixedSrc.value, find_fixed, SVec.toList_set] at hy
  simp only [a3, SVec.toList_cons, SVec.toList_nil] at hy
  cases hy
  obtain ⟨h1, h0⟩ := hf.set_ne (by decide) (by decide) (by decide)
  exact ⟨m', hc, h1, h0, hk⟩

/-- A second array `uint[3]` at slot `8` keeps its relation across a write to `a`. -/
example {e' : SVec (.prim .uint) 3} {w : Nat} {ws' : WState} {m' : Evm.Machine}
    (hw : CellWritten (toWord 5) 1 w ws0 ws' m0 m')
    (h : FixedAt ws0.phys.storage (toWord 8) e') : FixedAt ws'.phys.storage (toWord 8) e' :=
  hw.frame_fixed h fun _ hj => fixedSlot_ne (n := 3) (k := 3) (by decide) (by decide)
    (.inl (by decide)) (by decide) hj

/-- `a[3]` has no typed read or write. -/
example : (SVal.fixed a3).find (.atF (u 3) .nil) = none ∧
    ∀ y, (SVal.fixed a3).save (.atF (u 3) .nil) y = none := fixed_index_ge a3 (u 3) (by decide)

end Solidity.Examples.WordLevel.Extension.FixedArrayEvm
