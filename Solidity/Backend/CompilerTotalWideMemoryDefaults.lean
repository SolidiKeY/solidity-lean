import Solidity.Backend.CompilerTotalWideMemoryShapes
import Solidity.Evm.MemoryStructDefaultCode

/-! Exact finite-default recognition for types and ordered field lists. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm Solidity.Evm.Memory Solidity.Semantics

mutual
theorem FiniteDefaultSyntax.accepts : {T : Ty} → FiniteDefaultSyntax T →
    ∃ n, finiteDefaultCells T = some n
  | _, .prim _ => ⟨0, by rw [finiteDefaultCells]⟩
  | _, .array _ => ⟨1, by rw [finiteDefaultCells]⟩
  | _, .struct s h => by
    obtain ⟨n, hn⟩ := h.accepts
    exact ⟨n + structAllocationSize s, by rw [finiteDefaultCells, hn]; rfl⟩
theorem FiniteDefaultFieldsSyntax.accepts : {fs : List (Name × Ty)} →
    FiniteDefaultFieldsSyntax fs → ∃ n, finiteDefaultFieldCells fs = some n
  | _, .nil => ⟨0, by rw [finiteDefaultFieldCells]⟩
  | _, .cons _ h hs => by
    obtain ⟨n, hn⟩ := h.accepts
    obtain ⟨m, hm⟩ := hs.accepts
    exact ⟨n + m, by rw [finiteDefaultFieldCells, hn, hm]; rfl⟩
end

mutual
theorem finiteDefaultSyntax_of (T : Ty) (n : Nat)
    (h : finiteDefaultCells T = some n) : FiniteDefaultSyntax T := by
  cases T with
  | prim p => exact .prim p
  | ref R =>
    cases R with
    | array E =>
      cases E with
      | prim p => exact .array p
      | ref R => simp only [finiteDefaultCells, reduceCtorEq] at h
    | fixed E k => simp only [finiteDefaultCells, reduceCtorEq] at h
    | mapping k v => simp only [finiteDefaultCells, reduceCtorEq] at h
    | struct s =>
      rw [finiteDefaultCells] at h
      cases he : finiteDefaultFieldCells (structDef s) with
      | none => rw [he] at h; cases h
      | some m => exact .struct s (finiteDefaultFieldsSyntax_of _ m he)
termination_by (tyRank T, sizeOf T)
decreasing_by
  subst_vars
  exact Prod.Lex.left _ _ (structDef_rank_lt _)

theorem finiteDefaultFieldsSyntax_of (fs : List (Name × Ty)) (n : Nat)
    (h : finiteDefaultFieldCells fs = some n) : FiniteDefaultFieldsSyntax fs := by
  cases fs with
  | nil => exact .nil
  | cons ft fs =>
    rw [finiteDefaultFieldCells] at h
    cases he : finiteDefaultCells ft.2 with
    | none => rw [he] at h; cases h
    | some a =>
      rw [he] at h
      cases ht : finiteDefaultFieldCells fs with
      | none => rw [ht] at h; cases h
      | some b => exact .cons ft.1 (finiteDefaultSyntax_of ft.2 a he) (finiteDefaultFieldsSyntax_of fs b ht)
termination_by (fieldsRank fs, sizeOf fs)
decreasing_by
  all_goals (subst_vars; apply lex_le_lt
             · simp only [fieldsRank]; omega
             · cases ft; simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec]; omega)
end

theorem finiteDefaultSyntax_iff (T : Ty) :
    FiniteDefaultSyntax T ↔ ∃ n, finiteDefaultCells T = some n :=
  ⟨FiniteDefaultSyntax.accepts, fun ⟨n, h⟩ => finiteDefaultSyntax_of T n h⟩
theorem finiteDefaultFieldsSyntax_iff (fs : List (Name × Ty)) :
    FiniteDefaultFieldsSyntax fs ↔ ∃ n, finiteDefaultFieldCells fs = some n :=
  ⟨FiniteDefaultFieldsSyntax.accepts, fun ⟨n, h⟩ => finiteDefaultFieldsSyntax_of fs n h⟩

/-- The executable default-code selector has exactly the same independent domain. -/
theorem finiteDefaultCodeSyntax_iff (R : RefTy) :
    FiniteDefaultSyntax (.ref R) ↔ ∃ code, defaultCode? R = some code := by
  rw [finiteDefaultSyntax_iff, ← defaultCode_cost]
  cases defaultCode? R with
  | none => simp only [Option.map_none, reduceCtorEq, exists_false]
  | some code => exact ⟨fun _ => ⟨code, rfl⟩, fun _ => ⟨code.cost, rfl⟩⟩

end Solidity.Backend.CompilerTotalWide.Structural
