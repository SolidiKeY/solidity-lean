import Solidity.Backend.CompilerTotalWideStructuralConstructionSyntax
import Solidity.Evm.MemoryDefaultCompile

/-! Independent default grammar is equivalent to actual reference-default selection.
Arbitrary semantic DefaultBuilder evidence is deliberately not a converse premise. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm.Memory

theorem primitiveFieldsSyntax_iff (fs : List (Name × Ty)) :
    PrimitiveFieldsSyntax fs ↔ primitiveMembers fs = true := by
  induction fs with
  | nil => exact ⟨fun _ => rfl, fun _ => .nil⟩
  | cons field fs ih =>
    rcases field with ⟨f, T⟩
    cases T with
    | prim p => exact ⟨fun | .cons _ _ h => ih.mp h, fun h => .cons f p (ih.mpr h)⟩
    | ref R => exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩

theorem ConstructionDefaultSyntax.accepts {R : RefTy} (h : ConstructionDefaultSyntax R)
    (hm : (Ty.ref R).mapFree = true) : ∃ out, ReferenceDefaults.compileDefault R hm = some out := by
  induction h with
  | array E => exact ⟨_, rfl⟩
  | struct s hs =>
    change ∃ out, (if h : primitiveMembers _ = true then some _ else none) = some out
    simp only [(primitiveFieldsSyntax_iff _).mp hs, dif_pos]
    exact ⟨_, rfl⟩
  | fixedPrimitive p n => exact ⟨_, rfl⟩
  | @fixedReference R n hs ih =>
    obtain ⟨out, ho⟩ := ih hm
    change ∃ result, Option.bind (ReferenceDefaults.compileDefault R hm) _ = some result
    rw [ho]
    exact ⟨_, rfl⟩

theorem constructionDefaultSyntax_of : (R : RefTy) → (hm : (Ty.ref R).mapFree = true) →
    (∃ out, ReferenceDefaults.compileDefault R hm = some out) → ConstructionDefaultSyntax R
  | .array E, _, _ => .array E
  | .struct s, hm, h => by
    change (∃ out, (if h : primitiveMembers _ = true then some _ else none) = some out) at h
    split at h
    · rename_i hp
      exact .struct s ((primitiveFieldsSyntax_iff _).mpr hp)
    · obtain ⟨out, ho⟩ := h; cases ho
  | .fixed (.prim p) n, _, _ => .fixedPrimitive p n
  | .fixed (.ref R) n, hm, h => by
    change (∃ out, Option.bind (ReferenceDefaults.compileDefault R hm) _ = some out) at h
    cases hc : ReferenceDefaults.compileDefault R hm with
    | none => simpa only [hc, Option.bind_none, reduceCtorEq, exists_false] using h
    | some child => exact .fixedReference n (constructionDefaultSyntax_of R hm ⟨child, hc⟩)
  | .mapping .., hm, _ => by cases hm
termination_by R => sizeOf R

theorem constructionDefaultSyntax_iff (R : RefTy) (hm : (Ty.ref R).mapFree = true) :
    ConstructionDefaultSyntax R ↔ ∃ out, ReferenceDefaults.compileDefault R hm = some out :=
  ⟨fun h => h.accepts hm, constructionDefaultSyntax_of R hm⟩

end Solidity.Backend.CompilerTotalWide.Structural
