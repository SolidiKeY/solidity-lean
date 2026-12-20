import Solidity.WordLevel.Extension.StoragePaths
import Solidity.WordLevel.Cert
import Solidity.Yul.Layout.View

/-!
# Word-level storage paths on concrete containers

`uint[3] a;` at slot `5`, `uint[] d;` at slot `0` and
`mapping(uint => uint) b;` at slot `1`, through the repository's layout view
(`Yul.Layout.view`): the view's leaf locations are the expected slots, a
typed read is the slot's word, a typed write is the slot's `saveSlot`, and
the failures (an index past the array, past the length word; a whole
mapping write) are the same on both sides.
-/

namespace Solidity.Examples.WordLevel.Extension.StoragePaths

open Solidity.WordLevel
open Solidity.Goals.Shrink
open Solidity.Yul.Views

/-- A `uint` literal. -/
def u (n : Int) (h : PrimTy.uint.inRange n = true := by decide) : PrimTy.uint.Denote := ⟨n, h⟩

/-- A test hash: data of slot `w` at `1000 + w`, key `k` at `2000 + k`. -/
def H : Solidity.Storage.Pre → Nat
  | .data w => 1000 + w
  | .entry k _ => 2000 + k

/-- The parameters with that hash. -/
def P : Params := ⟨H, false, .viaIR⟩

/-! ## The view's leaf locations -/

/-- `a[2]` of `uint[3] a;` at slot `5` is slot `7`. -/
example (m : Phys) : (LeafPath.fixed 3 2).loc Yul.Layout.view.geometry P (toWord 5) m =
    ⟨.storage, 7, 0⟩ := by
  rw [LeafPath.loc_eq Yul.Layout.view_geometric]; rfl

/-- `d[1]` of `uint[] d;` at slot `0` is slot `keccak(0) + 1`, here `1001`. -/
example (m : Phys) : (LeafPath.dyn 1).loc Yul.Layout.view.geometry P (toWord 0) m =
    ⟨.storage, 1001, 0⟩ := by
  rw [LeafPath.loc_eq Yul.Layout.view_geometric]; rfl

/-- `b[7]` of `mapping(uint => uint) b;` at slot `1` is slot `keccak(7 . 1)`, here `2007`. -/
example (m : Phys) : (LeafPath.key (toWord 7)).loc Yul.Layout.view.geometry P (toWord 1) m =
    ⟨.storage, 2007, 0⟩ := by
  rw [LeafPath.loc_eq Yul.Layout.view_geometric]; rfl

/-- With a degenerate hash (every pre-image to `0`) a dynamic array's first
element is its length slot: the separation premise of `DynAt.save` is not
vacuous. -/
example : dynSlot (fun _ => 0) (toWord 0) 0 = toWord 0 := rfl

/-! ## A fixed array -/

/-- `[10, 20, 30]`. -/
def a3 : SVec (.prim .uint) 3 :=
  .cons (.prim (u 10)) (.cons (.prim (u 20)) (.cons (.prim (u 30)) .nil))

/-- Slots `5, 6, 7` hold `10, 20, 30`. -/
def st : SlotView := fun s =>
  if s.val = 5 then toWord 10 else if s.val = 6 then toWord 20 else if s.val = 7 then toWord 30
  else toWord 0

theorem a3_list : a3.toList = [.prim (u 10), .prim (u 20), .prim (u 30)] := by
  simp only [a3, SVec.toList_cons, SVec.toList_nil]

theorem a3_at : FixedAt st (toWord 5) a3 := by
  intro i x hx
  rw [a3_list] at hx
  rcases i with _ | _ | _ | i <;>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
      Option.some.injEq, reduceCtorEq] at hx <;> subst hx <;> rfl

/-- The machine with those slots. -/
def m0 : Phys := ⟨st, fun _ => toWord 0, fun _ => 0⟩

/-- `a[1]` reads `20` intrinsically and through the view. -/
example : (SVal.fixed a3).find (.atF (u 1) .nil) = some (.prim (u 20)) ∧
    Yul.Layout.view.geometry.read P (.scalar 32)
      ((LeafPath.fixed 3 1).loc Yul.Layout.view.geometry P (toWord 5) m0) m0 =
      some (.leaf 20) :=
  have hx : (SVal.fixed a3).find (.atF (u 1) .nil) = some (.prim (u 20)) := by
    rw [find_fixed, a3_list]; rfl
  ⟨hx, FixedAt.read_view Yul.Layout.view_geometric P (m := m0) a3_at (u 1) hx⟩

/-- `a[3]` is past the array: nothing is found or saved. -/
example : (SVal.fixed a3).find (.atF (u 3) .nil) = none ∧
    (SVal.fixed a3).save (.atF (u 3) .nil) (.prim (u 1)) = none := by
  rw [find_fixed, save_fixed, a3_list]; exact ⟨rfl, rfl⟩

/-- `a[1] = 25;`: the view writes slot `6`, the relation holds of the saved
array, and every other slot is unchanged. -/
example : ∃ m', Yul.Layout.view.geometry.write P (.scalar 32)
      ((LeafPath.fixed 3 1).loc Yul.Layout.view.geometry P (toWord 5) m0) (.leaf 25) m0 = some m' ∧
    FixedAt m'.storage (toWord 5) (a3.set 1 (.prim (u 25))) ∧
    ∀ s, s ≠ toWord 6 → m'.storage s = m0.storage s := by
  have hs : (SVal.fixed a3).save (.atF (u 1) .nil) (.prim (u 25)) =
      some (.fixed (a3.set 1 (.prim (u 25)))) := by rw [save_fixed]; rfl
  obtain ⟨m', hw, -, hr, hf⟩ :=
    FixedAt.write_view Yul.Layout.view_geometric P (m := m0) a3_at (by decide) (u 1) _ hs
  exact ⟨m', hw, hr, hf⟩

/-- The whole array reads as the words of slots `5, 6, 7`. -/
example : Yul.Layout.view.geometry.read P (.fixedArray (.scalar 32) 3) ⟨.storage, 5, 0⟩ m0 =
    some (.node [.leaf 10, .leaf 20, .leaf 30]) := by
  rw [show (5 : Nat) = (toWord 5).val from rfl, readFixed Yul.Layout.view_geometric]; rfl

/-! ## A dynamic array -/

/-- `d = [7, 8]` with one stale slot `9` past its end. -/
def d2 : SVec (.prim .uint) 2 := .cons (.prim (u 7)) (.cons (.prim (u 8)) .nil)
def dsh : SList (.prim .uint) := .cons (.prim (u 9)) .nil

/-- Slot `0` holds the length `2`, slots `1000, 1001, 1002` the elements and
the stale word. -/
def sd : SlotView := fun s =>
  if s.val = 0 then toWord 2 else if s.val = 1000 then toWord 7 else if s.val = 1001 then toWord 8
  else if s.val = 1002 then toWord 9 else toWord 0

theorem d_list : d2.toList ++ dsh.toList = [.prim (u 7), .prim (u 8), .prim (u 9)] := by
  simp only [d2, dsh, SVec.toList_cons, SVec.toList_nil, SList.toList_cons, SList.toList_nil,
    List.cons_append, List.nil_append]

theorem d2_at : DynAt sd H (toWord 0) d2 dsh := by
  refine ⟨rfl, ?_⟩
  intro i x hx
  rw [d_list] at hx
  rcases i with _ | _ | _ | i <;>
    simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
      Option.some.injEq, reduceCtorEq] at hx <;> subst hx <;> rfl

/-- The machine with those slots. -/
def md : Phys := ⟨sd, fun _ => toWord 0, fun _ => 0⟩

/-- `d[1]` is below the length the view reads: `8`, intrinsically and
through the view. -/
example : ∃ x, (SVal.array d2 dsh (by decide)).findLive (.at (u 1) .nil) = some x ∧
    Yul.Layout.view.geometry.read P (.scalar 32)
      ((LeafPath.dyn 1).loc Yul.Layout.view.geometry P (toWord 0) md) md =
      some (.leaf (PrimTy.word .uint (SVal.prim! x))) :=
  DynAt.read_view Yul.Layout.view_geometric P (m := md) d2_at (by decide) (u 1)
    (by rw [((Yul.Layout.view_geometric).length P .storage (toWord 0).val 0 md).1]; decide)

/-- `d[2]` is at the length word: the checked read fails, while the
unchecked `find` reaches the stale slot `1002`. -/
example : (SVal.array d2 dsh (by decide)).findLive (.at (u 2) .nil) = none ∧
    (SVal.array d2 dsh (by decide)).find (.at (u 2) .nil) = some (.prim (u 9)) :=
  ⟨(d2_at.findLive_none (by decide) (u 2)).mpr (by decide), by rw [find_dyn, d_list]; rfl⟩

/-- `d[0] = 70;` writes slot `1000` and keeps the length slot. -/
example : ∃ m', Yul.Layout.view.geometry.write P (.scalar 32)
      ((LeafPath.dyn 0).loc Yul.Layout.view.geometry P (toWord 0) md) (.leaf 70) md = some m' ∧
    m'.storage (toWord 0) = toWord 2 ∧ m'.storage (toWord 1000) = toWord 70 := by
  have hs : (SVal.array d2 dsh (by decide)).save (.at (u 0) .nil) (.prim (u 70)) =
      some (.array (SVec.ofList ((([.prim (u 7), .prim (u 8), .prim (u 9)] :
        List (SVal (.prim .uint))).set 0 (.prim (u 70))).take 2))
        (.ofList ((([.prim (u 7), .prim (u 8), .prim (u 9)] :
        List (SVal (.prim .uint))).set 0 (.prim (u 70))).drop 2)) (by decide)) := by
    rw [save_dyn, d_list]; rfl
  obtain ⟨m', hw, ⟨_, _, _, _, -, hn, hlen, -⟩, -⟩ :=
    DynAt.write_view Yul.Layout.view_geometric P (m := md) d2_at (by decide)
      (by rw [d_list]; decide) (u 0) (by decide) _ hs
  refine ⟨m', hw, Fin.ext (by rw [hlen, hn]; rfl), ?_⟩
  exact (LeafPath.write_frame Yul.Layout.view_geometric P _ md m' (.dyn 0) 70 (by decide) hw).2.1

/-! ## A mapping -/

/-- Every slot `0`. -/
def mz : Phys := ⟨fun _ => toWord 0, fun _ => toWord 0, fun _ => 0⟩

/-- The empty mapping with default `0` is all zero slots. -/
theorem b_at : MapAt mz.storage H (toWord 1) (K := .uint) .nil (.prim (u 0)) := fun _ => by
  simp only [mapGet, SMap.toList_nil, Semantics.lookupBy, Option.getD_none]; rfl

/-- Distinct `uint` keys have distinct slots under the test hash. -/
theorem b_sep (k : PrimTy.uint.Denote) : ∀ k' : PrimTy.uint.Denote, k' ≠ k →
    keySlot H (toWord 1) (keyWord .uint k') ≠ keySlot H (toWord 1) (keyWord .uint k) := by
  intro k' hne c
  have c' := congrArg Fin.val c
  simp only [keySlot_eq, keyPre, H, Nat.add_zero] at c'
  have e := Solidity.Storage.Loc.off_eq_of_mod_eq (N := 2 ^ 256) (a := 2000) (by decide)
    (keyWord .uint k').isLt (keyWord .uint k).isLt c'
  exact hne (PrimTy.word_inj .uint _ _ (toWord_inj (PrimTy.word_lt _ _) (PrimTy.word_lt _ _)
    (Fin.ext e)))

/-- `b[7] = 42;` writes slot `2007` and nothing else; `b[7]` then reads `42`
intrinsically and through the view. -/
example : ∃ m', Yul.Layout.view.geometry.write P (.scalar 32)
      ((LeafPath.key (keyWord .uint (u 7))).loc Yul.Layout.view.geometry P (toWord 1) mz)
      (.leaf 42) mz = some m' ∧
    (∀ s, s ≠ toWord 2007 → m'.storage s = toWord 0) ∧
    ∃ x, (SVal.map (.ofList (Semantics.setBy (u 7) (.prim (u 42))
        (SMap.nil (K := .uint) (V := .prim .uint)).toList))
        (.prim (u 0))).find (.key (u 7) .nil) = some x ∧
      Yul.Layout.view.geometry.read P (.scalar 32)
        ((LeafPath.key (keyWord .uint (u 7))).loc Yul.Layout.view.geometry P (toWord 1) m') m' =
        some (.leaf (PrimTy.word .uint (SVal.prim! x))) := by
  obtain ⟨m', hw, -, hr, hf⟩ :=
    MapAt.write_view Yul.Layout.view_geometric P (m := mz) b_at (u 7) (.prim (u 42)) (b_sep (u 7))
  have hread := MapAt.read_view Yul.Layout.view_geometric P hr (u 7)
  exact ⟨m', hw, fun s hs => hf s hs, hread⟩

/-- The view refuses a whole mapping write. -/
example (t : Tree) : Yul.Layout.view.geometry.write P (.mapping (.scalar 32)) ⟨.storage, 1, 0⟩ t mz =
    none := write_mapping _ _ _ _ _ _

/-! The pilot's goal is unchanged by the extension. -/
example : Solidity.Goals.wordLevelPipeline := pipeline_correct

end Solidity.Examples.WordLevel.Extension.StoragePaths
