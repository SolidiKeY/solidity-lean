import Solidity.Backend.CompilerTotalWideStructuralMemoryShapes
import Solidity.Evm.MemoryStructDefaultCode

/-! Independent finite-default grammar agrees with the existing layout traversal.
The internal depth is discharged by the rank theorem, never a domain premise. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm.Memory

theorem finiteDefaultSyntax_success {T : Ty} (h : FiniteDefaultSyntax T) :
    ∃ n, finiteDefaultCells T = some n := by
  induction h using FiniteDefaultSyntax.rec
      (motive_2 := fun fs _ => ∃ n, finiteDefaultFieldCells fs = some n) with
  | prim p => exact ⟨0, by rw [finiteDefaultCells]⟩
  | array p => exact ⟨1, by rw [finiteDefaultCells]⟩
  | struct s hs ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨_, by rw [finiteDefaultCells, hn]; rfl⟩
  | nil => exact ⟨0, by rw [finiteDefaultFieldCells]⟩
  | cons f ht hs iht ihs =>
    obtain ⟨n, hn⟩ := iht
    obtain ⟨m, hm⟩ := ihs
    exact ⟨n + m, by rw [finiteDefaultFieldCells, hn]; simp only [Option.bind_some, hm]; rfl⟩

theorem finiteDefaultFieldsSyntax_success {fs : List (Name × Ty)}
    (h : FiniteDefaultFieldsSyntax fs) : ∃ n, finiteDefaultFieldCells fs = some n := by
  induction fs with
  | nil => exact ⟨0, by rw [finiteDefaultFieldCells]⟩
  | cons ft fs ih =>
    cases h with
    | cons f ht hs =>
      obtain ⟨n, hn⟩ := finiteDefaultSyntax_success ht
      obtain ⟨m, hm⟩ := ih hs
      exact ⟨n + m, by rw [finiteDefaultFieldCells, hn]; simp only [Option.bind_some, hm]; rfl⟩

private theorem fieldsSyntax_of_success (child : Ty → Option Nat)
    (hc : ∀ T n, child T = some n → FiniteDefaultSyntax T)
    (fs : List (Name × Ty)) {n : Nat} (h : fieldCellsWith child fs = some n) :
    FiniteDefaultFieldsSyntax fs := by
  induction fs generalizing n with
  | nil => exact .nil
  | cons ft fs ih =>
    rcases ft with ⟨f, T⟩
    simp only [fieldCellsWith] at h
    cases ht : child T with
    | none => simp only [ht, Option.bind_eq_bind, Option.bind_none, reduceCtorEq] at h
    | some k =>
      cases hs : fieldCellsWith child fs with
      | none => simp only [ht, hs, Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq] at h
      | some m => exact .cons f (hc T k ht) (ih hs)

private theorem defaultSyntax_of_depth_success (depth : Nat) (T : Ty) {n : Nat}
    (h : finiteDefaultCellsAt depth T = some n) : FiniteDefaultSyntax T := by
  induction depth generalizing T n with
  | zero =>
    cases T with
    | prim p => exact .prim p
    | ref R =>
      cases R with
      | array E =>
        cases E with
        | prim p => exact .array p
        | ref R => simp only [finiteDefaultCellsAt, reduceCtorEq] at h
      | struct s => simp only [finiteDefaultCellsAt, reduceCtorEq] at h
      | fixed E k => simp only [finiteDefaultCellsAt, reduceCtorEq] at h
      | mapping K V => simp only [finiteDefaultCellsAt, reduceCtorEq] at h
  | succ depth ih =>
    cases T with
    | prim p => exact .prim p
    | ref R =>
      cases R with
      | array E =>
        cases E with
        | prim p => exact .array p
        | ref R => simp only [finiteDefaultCellsAt, reduceCtorEq] at h
      | fixed E k => simp only [finiteDefaultCellsAt, reduceCtorEq] at h
      | mapping K V => simp only [finiteDefaultCellsAt, reduceCtorEq] at h
      | struct s =>
        simp only [finiteDefaultCellsAt] at h
        cases hs : fieldCellsWith (finiteDefaultCellsAt depth) (Semantics.structDef s) with
        | none => simp only [hs, Option.map_none, reduceCtorEq] at h
        | some m => exact .struct s (fieldsSyntax_of_success _ (fun T n h => ih T h) _ hs)

theorem finiteDefaultSyntax_iff (T : Ty) :
    FiniteDefaultSyntax T ↔ ∃ n, finiteDefaultCells T = some n := by
  refine ⟨finiteDefaultSyntax_success, ?_⟩
  rintro ⟨n, hn⟩
  exact defaultSyntax_of_depth_success (Semantics.tyRank T) T
    ((finiteDefaultCellsAt_eq _ _ (Nat.le_refl _)).trans hn)

theorem finiteDefaultCode_iff (R : RefTy) :
    FiniteDefaultSyntax (.ref R) ↔ ∃ out, defaultCode? R = some out := by
  rw [finiteDefaultSyntax_iff, ← defaultCode_cost]
  cases defaultCode? R with
  | none => simp only [Option.map_none, reduceCtorEq, exists_false]
  | some out =>
    constructor
    · intro _; exact ⟨out, rfl⟩
    · intro _; exact ⟨out.cost, rfl⟩

end Solidity.Backend.CompilerTotalWide.Structural
