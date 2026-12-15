import Solidity.Correctness.Lowering.Total.CalleeInference.Args

namespace Solidity.Correctness.Lowering.Total.CalleeInference

open Source (STy Syn Ctx Typed TypedArgs Decl Denot)

variable {Γ : Ctx} {n : Nat} {f : String} {args : Syn (.list .expr)}

structure NotOther (Γ : Ctx) (f : String) : Prop where
  conv : Γ.convTarget f = none
  struct : Γ.structOf f = none
  builtin : ∀ b, Γ.resolve f ≠ some (.builtin b)

theorem tryConst_call {c : Syn .expr} {a : Syn .callArgs} :
    Source.tryConst Γ (.call c a) = none := rfl

example (k : Unit → Option (Source.Inferred Γ (.call (.ident f) (.positional .nil)))) :
    Source.inferConv Γ f .nil [] .nil k = k () := by
  unfold Source.inferConv Source.inferConvAt
  split <;> rfl

theorem inferN_call_args_none (h : TypedArgs.inferN n Γ args = none) :
    Typed.inferN (n + 1) Γ (.call (.ident f) (.positional args)) = none := by
  rw [Typed.inferN]
  show (TypedArgs.inferN n Γ args >>= _) = _
  rw [h]; rfl


theorem inferN_call_dispatch {σs : List STy} {da : TypedArgs Γ args σs}
    (hargs : TypedArgs.inferN n Γ args = some ⟨σs, da⟩) (ho : NotOther Γ f) :
    Typed.inferN (n + 1) Γ (.call (.ident f) (.positional args)) =
      Source.inferCall Γ f args σs da := by
  rw [Typed.inferN]
  show (TypedArgs.inferN n Γ args >>= _) = _
  rw [hargs]
  dsimp only [bind, Option.bind]
  rw [Source.inferConv_none ho.conv]
  split
  · rename_i hs; rw [ho.struct] at hs; cases hs
  · split
    · rename_i b hr; exact absurd hr (ho.builtin b)
    · rfl

theorem notOther_of_function {ds : List Decl} {d : Decl}
    (hr : Γ.resolve f = some (.decls ds)) (hd : d ∈ ds) (hk : d.kind = .function) :
    NotOther Γ f := by
  refine ⟨?_, ?_, fun b h => by rw [hr] at h; cases h⟩
  · simp only [Ctx.convTarget, hr]
    split
    · rename_i d' h; cases h; simp at hd; subst hd; simp [hk]
    · rfl
  · simp only [Ctx.structOf, hr]
    split
    · rename_i d' h; cases h; simp at hd; subst hd; simp [hk]
    · rfl

theorem notOther_of_functions {d : Decl} (hd : d ∈ Γ.functions f) : NotOther Γ f := by
  unfold Ctx.functions at hd
  split at hd
  · rename_i ds hr
    obtain ⟨hm, hk⟩ := List.mem_filter.mp hd
    exact notOther_of_function hr hm (by simp at hk; exact hk.1)
  · cases hd

theorem notOther_local {i : Nat} (hloc : (Γ.locals.map Prod.fst).idxOf? f = some i) :
    NotOther Γ f := by
  have hr : Γ.resolve f = some (.loc i) := by
    simp [Ctx.resolve, Source.Env.resolve, hloc]
  exact ⟨by simp [Ctx.convTarget, hr], by simp [Ctx.structOf, hr],
    fun b h => by rw [hr] at h; cases h⟩

end Solidity.Correctness.Lowering.Total.CalleeInference
