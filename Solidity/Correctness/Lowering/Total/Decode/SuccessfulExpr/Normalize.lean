import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr
import Solidity.Correctness.Lowering.Total.CalleeInference.Dispatch

/-! Normalization equations for the actual producer and Source inference.
The child inference equations remain local obligations at the indicated fuel.
These facts do not assert value preservation of constant folding. -/
namespace Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Normalize

open Source (Syn STy Typed)
open CallSpellExt ElabControlProof

variable {T : Tables} {R : Registry} {Γ : Source.Ctx}

/-- Successful folding preserves canonical spelling, including registered calls. -/
theorem foldConst_spells (Γ : Source.Ctx) {e out s} (he : ExprX T R e s)
    (run : e.foldConst = .ok out) : ∃ t, ExprX T R out t := by
  rcases foldConst_infers (Γ := Γ) (T := T) (R := R) run with h | ⟨t, τ, d, ht, _⟩
  · exact ⟨s, h ▸ he⟩
  · exact ⟨t, ht⟩

/-- The unchanged branch uses its child's actual inference equation; a folded
literal is inferred at every positive fuel, without an assumed decoder result. -/
theorem foldConst_inferN {e out s τ} {d : Typed Γ s τ} (n : Nat)
    (he : ExprX T R e s) (hi : Typed.inferN (n + 1) Γ s = some ⟨τ, d⟩)
    (run : e.foldConst = .ok out) :
    ∃ t ρ, ∃ dt : Typed Γ t ρ,
      ExprX T R out t ∧ Typed.inferN (n + 1) Γ t = some ⟨ρ, dt⟩ := by
  rcases foldConst_infers (Γ := Γ) (T := T) (R := R) run with h | ⟨t, ρ, dt, ht, hi⟩
  · exact ⟨s, τ, d, h ▸ he, hi⟩
  · exact ⟨t, ρ, dt, ht, hi n⟩

/-- Folding also preserves the original-input carrier, retaining wrapping and
named annotations when unchanged; folded literals use its existing constructor. -/
theorem foldConst_input_inferN (C : Contract) {e out s τ}
    {d : Typed Γ s τ} (n : Nat) (he : Input T R C e s)
    (hi : Typed.inferN (n + 1) Γ s = some ⟨τ, d⟩)
    (run : e.foldConst = .ok out) :
    ∃ t ρ, ∃ dt : Typed Γ t ρ,
      Nonempty (Input T R C out t) ∧
        Typed.inferN (n + 1) Γ t = some ⟨ρ, dt⟩ := by
  rcases foldConst_infers (Γ := Γ) (T := T) (R := R) run with h | ⟨t, ρ, dt, ht, hi⟩
  · exact ⟨s, τ, d, h ▸ ⟨he⟩, hi⟩
  · exact ⟨t, ρ, dt, ⟨.existing ht⟩, hi n⟩

/-- Successful named preparation orders arguments by the contract declaration.
The callback's actual output carries its own spelling and inference equation;
neither the original order nor v1 spelling is imposed on that output. -/
theorem named_inferN (C : Contract) [FreshNames] (rc : ElabRec C)
    (f : String) (ns : List String) (args : List RawExpr) (n : Nat)
    (sc : ElabScope) (st st' : ECtx × Nat) (m m' : CallMemo)
    (out : SProg C × RawExpr)
    (run : hoistWith C rc (.named f ns args) sc st m = .ok ((out, st'), m'))
    (child : ∀ p st₁ m₁,
      rc.hoist (.call f (((C.structFields f).map (·.1)).map fun g =>
        (Semantics.lookupBy g (ns.zip args)).getD (.num 0))) sc st m =
          .ok ((p, st₁), m₁) →
      ∃ t τ, ∃ d : Typed Γ t τ,
        ExprX T R p.2 t ∧ Typed.inferN n Γ t = some ⟨τ, d⟩) :
    ∃ t τ, ∃ d : Typed Γ t τ,
      ExprX T R out.2 t ∧ Typed.inferN n Γ t = some ⟨τ, d⟩ := by
  exact child out st' m' ((named_run C rc f ns args sc st st' m m' out).mp run).2.2.2

/-- The positional Source struct constructor uses actual argument inference,
conversion resolution, declaration lookup, and member-fit guards. -/
theorem inferN_structNew {n : Nat} {f : String} {args : Syn (.list .expr)}
    {σs : List STy} {da : Source.TypedArgs Γ args σs} {dn : Source.DeclName}
    {fs : List (String × STy)}
    (ha : Source.TypedArgs.inferN n Γ args = some ⟨σs, da⟩)
    (hc : Γ.convTarget f = none) (hs : Γ.structOf f = some dn)
    (hf : Γ.env.structFields dn .memory = some fs)
    (hfit : Source.argsFit Γ.isBase Γ.mapFree σs (fs.map Prod.snd) = true) :
    Typed.inferN (n + 1) Γ (.call (.ident f) (.positional args)) =
      some ⟨_, .structNew hs hf da hfit⟩ := by
  show (Source.TypedArgs.inferN n Γ args >>= _) = _
  rw [ha]
  show Typed.inferN.match_39 _ _ _ _ _ _ _ _ _ = _
  rw [CalleeInference.convMatch_none hc]
  split <;> rename_i h <;> have he := h.symm.trans hs <;> cases he
  split <;> rename_i h <;> have he := h.symm.trans hf <;> cases he
  simp [hfit]

/-- Fractional constants are refused before typing or capture; no success
hypothesis can silently admit a nonintegral rational result. -/
theorem foldConst_fraction_refused {e : RawExpr} {a b : Int}
    (h : e.constRat? = some (a, b))
    (bad : (b == 0 || a % b != 0) = true) :
    e.foldConst = .error "a non-integral rational constant" := by
  simp [RawExpr.foldConst, h, bad]
  rfl

/-- Out-of-order effects cannot reach the struct callback. -/
theorem named_effect_refused (C : Contract) [FreshNames] (rc : ElabRec C)
    (f : String) (ns : List String) (args : List RawExpr)
    (bad : (ns != (C.structFields f).map (·.1) && args.any (·.hasIncDec)) = true)
    (sc : ElabScope) (st st' : ECtx × Nat) (m m' : CallMemo)
    (out : SProg C × RawExpr) :
    hoistWith C rc (.named f ns args) sc st m ≠ .ok ((out, st'), m') := by
  intro run
  have h := ((named_run C rc f ns args sc st st' m m' out).mp run).2.2.1
  rw [bad] at h
  cases h

end Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Normalize
