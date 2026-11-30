import Solidity.Correctness.Lowering.Total.CalleeInference.Args

/-!
# The dispatch order of `f(args)` in `Typed.inferN`

`tryConst` never fires on a call; argument failure fails the call; then come
conversion, struct construction and builtins, and only then `inferCall`
(`inferN_call_dispatch`, under `NotOther`). `NotOther` is sufficient, not
necessary (conversion fires only on one argument). It holds when the name
denotes a declaration set with a function (`notOther_of_function`,
`notOther_of_functions`) and under a local (`notOther_local`); otherwise it is a
local fact the caller supplies.
-/
namespace Solidity.Correctness.Lowering.Total.CalleeInference

open Source (STy Syn Ctx Typed TypedArgs Decl Denot)

variable {Γ : Ctx} {n : Nat} {f : String} {args : Syn (.list .expr)}

universe u

private def callConversionMatch (Γ : Ctx)
    (motive : Option STy → (args : Syn (.list .expr)) → (σs : List STy) →
      TypedArgs Γ args σs → (Σ τs, TypedArgs Γ args τs) → Sort u)
    (x : Option STy) (args : Syn (.list .expr)) (σs : List STy)
    (da : TypedArgs Γ args σs) (discr : Σ τs, TypedArgs Γ args τs)
    (convert : ∀ (τ : STy) (a : Syn .expr) (σ : STy) (dx : Typed Γ a σ)
      (discr : Σ τs, TypedArgs Γ (.cons a .nil) τs),
      x = some τ → motive (some τ) (.cons a .nil) [σ] (.cons dx .nil) discr)
    (fallback : ∀ (x' : Option STy) (args : Syn (.list .expr)) (σs : List STy)
      (da : TypedArgs Γ args σs) (discr : Σ τs, TypedArgs Γ args τs),
      x = x' → motive x' args σs da discr) : motive x args σs da discr :=
  show motive (id x) args σs da discr from
    match h : id x, args, σs, da with
    | some τ, .cons _ .nil, [σ], .cons dx .nil => convert τ _ σ dx discr h
    | _, args, σs, da => fallback _ args σs da discr h

example : @callConversionMatch.{u} = @Typed.inferN.match_39.{u} := by
  rfl'

example : @callConversionMatch.match_1.{u} = @Typed.inferN.match_39.{u} := by
  rfl'

/-- The competing branches before `inferCall` do not apply to callee `f`. -/
structure NotOther (Γ : Ctx) (f : String) : Prop where
  conv : Γ.convTarget f = none
  struct : Γ.structOf f = none
  builtin : ∀ b, Γ.resolve f ≠ some (.builtin b)

/-- A call is never a constant. -/
theorem tryConst_call {c : Syn .expr} {a : Syn .callArgs} :
    Source.tryConst Γ (.call c a) = none := rfl

/-- Argument failure fails the call, before any branch is tried. -/
theorem inferN_call_args_none (h : TypedArgs.inferN n Γ args = none) :
    Typed.inferN (n + 1) Γ (.call (.ident f) (.positional args)) = none := by
  rw [Typed.inferN]
  show (TypedArgs.inferN n Γ args >>= _) = _
  rw [h]; rfl

/-- The conversion match of the call branch (Lean generates no equations for
it) takes its fallback alternative when no conversion target exists. -/
theorem convMatch_none {motive x args σs da discr h_1 h_2} (hx : x = none) :
    Typed.inferN.match_39 Γ motive x args σs da discr h_1 h_2 = h_2 x args σs da discr rfl := by
  subst hx; rfl

/-- **Dispatch**: past `tryConst` and successful argument inference, with the
conversion, struct and builtin branches excluded, the call branch is `inferCall`
on the inferred argument typing. -/
theorem inferN_call_dispatch {σs : List STy} {da : TypedArgs Γ args σs}
    (hargs : TypedArgs.inferN n Γ args = some ⟨σs, da⟩) (ho : NotOther Γ f) :
    Typed.inferN (n + 1) Γ (.call (.ident f) (.positional args)) =
      Source.inferCall Γ f args σs da := by
  rw [Typed.inferN]
  show (TypedArgs.inferN n Γ args >>= _) = _
  rw [hargs]
  show Typed.inferN.match_39 _ _ _ _ _ _ _ _ _ = _
  rw [convMatch_none ho.conv]
  split
  · rename_i hs; rw [ho.struct] at hs; cases hs
  · split
    · rename_i b hr; exact absurd hr (ho.builtin b)
    · rfl

/-- A function-kind declaration in the callee's denotation excludes the
conversion, struct and builtin branches. -/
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

/-- A callable function under the name excludes the competing branches. -/
theorem notOther_of_functions {d : Decl} (hd : d ∈ Γ.functions f) : NotOther Γ f := by
  unfold Ctx.functions at hd
  split at hd
  · rename_i ds hr
    obtain ⟨hm, hk⟩ := List.mem_filter.mp hd
    exact notOther_of_function hr hm (by simp at hk; exact hk.1)
  · cases hd

/-- A local of the name excludes the competing branches. -/
theorem notOther_local {i : Nat} (hloc : (Γ.locals.map Prod.fst).idxOf? f = some i) :
    NotOther Γ f := by
  have hr : Γ.resolve f = some (.loc i) := by
    simp [Ctx.resolve, Source.Env.resolve, hloc]
  exact ⟨by simp [Ctx.convTarget, hr], by simp [Ctx.structOf, hr],
    fun b h => by rw [hr] at h; cases h⟩

end Solidity.Correctness.Lowering.Total.CalleeInference
