import Solidity.WordLevel.Extension.StoragePaths
import Solidity.Yul.Layout.View

/-! `uint[3] a;` at slot `5`, `uint[] d;` at `0`, `mapping(uint => uint) b;` at `1`, through
`Yul.Layout.view` with a test hash (`keccak(0) = 1000`, `keccak(k . 1) = 2000 + k`). -/

namespace Solidity.Examples.WordLevel.Extension.StoragePaths

open Solidity.WordLevel Solidity.Goals.Shrink Solidity.Yul.Views

def u (n : Int) (h : PrimTy.uint.inRange n = true := by decide) : PrimTy.uint.Denote := ⟨n, h⟩
def H : Solidity.Storage.Pre → Nat | .data w => 1000 + w | .entry k _ => 2000 + k
def P : Params := ⟨H, false, .viaIR⟩
def a3 : SVec (.prim .uint) 3 := .cons (.prim (u 10)) (.cons (.prim (u 20)) (.cons (.prim (u 30)) .nil))
def d2 : SVec (.prim .uint) 2 := .cons (.prim (u 7)) (.cons (.prim (u 8)) .nil)
/-- Slots `5, 6, 7` hold `a`; `0` the length `2` and `1000, 1001` the elements of `d`. -/
def m0 : Phys := ⟨fun s => toWord (if s.val = 5 then 10 else if s.val = 6 then 20 else
  if s.val = 7 then 30 else if s.val = 0 then 2 else if s.val = 1000 then 7 else
  if s.val = 1001 then 8 else 0), fun _ => toWord 0, fun _ => 0⟩

theorem a3_at : FixedAt m0.storage (toWord 5) a3 := by
  intro i x hx
  simp only [a3, SVec.toList_cons, SVec.toList_nil] at hx
  rcases i with _ | _ | _ | i <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.getElem?_nil, Option.some.injEq, reduceCtorEq] at hx <;> subst hx <;> rfl

theorem d2_at : DynAt m0.storage H (toWord 0) d2 .nil := by
  refine ⟨rfl, fun i x hx => ?_⟩
  simp only [d2, SVec.toList_cons, SVec.toList_nil, SList.toList_nil, List.cons_append,
    List.nil_append] at hx
  rcases i with _ | _ | i <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ,
    List.getElem?_nil, Option.some.injEq, reduceCtorEq] at hx <;> subst hx <;> rfl

/-- `a[2]` is slot `7`, `d[1]` slot `keccak(0) + 1`, `b[7]` slot `keccak(7 . 1)`. -/
example : (LeafPath.fixed 3 2).loc Yul.Layout.view.geometry P (toWord 5) m0 = ⟨.storage, 7, 0⟩ ∧
    (LeafPath.dyn 1).loc Yul.Layout.view.geometry P (toWord 0) m0 = ⟨.storage, 1001, 0⟩ ∧
    (LeafPath.key (toWord 7)).loc Yul.Layout.view.geometry P (toWord 1) m0 = ⟨.storage, 2007, 0⟩ := by
  simp only [LeafPath.loc_eq Yul.Layout.view_geometric]; exact ⟨rfl, rfl, rfl⟩

/-- `a` reads through the view as `[10, 20, 30]`, `d` as `[7, 8]`; `a[3]` finds and saves
nothing, `d[2]` is at the length word. -/
example : Yul.Layout.view.geometry.read P (.fixedArray (.scalar 32) 3) ⟨.storage, 5, 0⟩ m0 =
      some (.node [.leaf 10, .leaf 20, .leaf 30]) ∧
    Yul.Layout.view.geometry.read P (.dynArray (.scalar 32)) ⟨.storage, 0, 0⟩ m0 =
      some (.node [.leaf 7, .leaf 8]) ∧
    (SVal.fixed a3).find (.atF (u 3) .nil) = none ∧
    (SVal.fixed a3).save (.atF (u 3) .nil) (.prim (u 1)) = none ∧
    (SVal.array d2 .nil (by decide)).findLive (.at (u 2) .nil) = none := by
  refine ⟨?_, ?_, ?_, by rw [save_fixed]; rfl, ((d2_at.find (by decide) (u 2)).1).mpr (by decide)⟩
  · refine (a3_at.read Yul.Layout.view_geometric P).trans ?_
    simp only [a3, SVec.toList_cons, SVec.toList_nil, List.map]; rfl
  · refine (d2_at.read Yul.Layout.view_geometric P).trans ?_
    simp only [d2, SVec.toList_cons, SVec.toList_nil, List.map]; rfl
  · rw [find_fixed]; simp only [a3, SVec.toList_cons, SVec.toList_nil]; rfl

/-- `a[1] = 25;` lands and is slot `6`'s `saveSlot`. -/
example : ∃ v', (SVal.fixed a3).save (.atF (u 1) .nil) (.prim (u 25)) = some v' ∧
      ∃ e', v' = .fixed e' ∧ FixedAt (saveSlot m0.storage (toWord 6) (toWord 25)) (toWord 5) e' := by
  have hs : (SVal.fixed a3).save (.atF (u 1) .nil) (.prim (u 25)) =
      some (.fixed (a3.set 1 (.prim (u 25)))) := by rw [save_fixed]; rfl
  exact ⟨_, hs, _, (a3_at.save (by decide) (u 1) _ hs).2⟩

/-- `b[7] = 42;` on an all-zero `b` lands, keeps the relation, and `b[7]` then reads `42`. -/
example : ∃ x, (SVal.map (.ofList (Semantics.setBy (u 7) (.prim (u 42)) (SMap.nil (K := .uint)).toList))
      (.prim (u 0))).find (.key (u 7) .nil) = some x ∧ PrimTy.word .uint (SVal.prim! x) = 42 := by
  have h0 : MapAt (p := .uint) (K := .uint) [] (fun _ => toWord 0) H (toWord 1) .nil (.prim (u 0)) :=
    fun _ hk => by cases hk
  obtain ⟨-, hr⟩ := h0.save (u 7) (.prim (u 42)) (fun _ hk => by cases hk)
  obtain ⟨x, hx, hw⟩ := hr.find (List.mem_singleton_self _)
  exact ⟨x, hx, by rw [← hw]; rfl⟩

/-- The separation, untouched-storage, read and write lemmas later composition uses. -/
example : True := by
  have := @dynSlot_ne_root; have := @keySlot_ne_root; have := @keySlot_ne; have := @DynAt.save
  have := @WordsAt.saveSlot_ne; have := @MapAt.saveSlot_ne; have := @FixedAt.find; trivial

/-- The view refuses a whole mapping write. -/
example (t : Tree) : Yul.Layout.view.geometry.write P (.mapping (.scalar 32)) ⟨.storage, 1, 0⟩ t m0 =
    none := write_mapping _ _ _ _ _ _

end Solidity.Examples.WordLevel.Extension.StoragePaths
