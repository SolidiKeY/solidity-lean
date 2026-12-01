import Solidity.Backend.CompilerTotalWideStructuralCallsSyntax

/-! Frame expansion preserves body call height, so each supported call consumes
one structural level. No numeric search bound or compilation premise is used. -/
namespace Solidity.Backend.CompilerTotalWide.Structural
open Solidity.Evm.Memory
variable {C : Contract}

theorem sourceCallHeight_wk {Γ Δ : Ctx} (P : Prog C Γ Δ) :
    ∀ {Θ : Ctx} (h : Thin Γ Θ), sourceCallHeight (P.wk h).2.2 = sourceCallHeight P := by
  induction P using Solidity.Prog.rec
    (motive_1 := fun Γ _ s => ∀ {Θ : Ctx} (h : Thin Γ Θ),
      sourceStatementCallHeight (s.wk h).2.2 = sourceStatementCallHeight s)
  all_goals try intro Θ h
  all_goals try rfl
  case block => rename_i body ih Θ h; exact ih h
  case ite => rename_i c t e iht ihe Θ h; exact congr (congrArg max (iht h)) (ihe h)
  case cons s P ihs ihp => rename_i Θ h; exact congr (congrArg max (ihs h)) (ihp (s.wk h).2.1)

theorem sourceCallHeight_declsThen {Γ Δ ps : Ctx} (args : Args C Γ ps) :
    ∀ rest : Prog C (ps ++ Γ) Δ, sourceCallHeight (args.declsThen rest) = sourceCallHeight rest := by
  induction args with
  | nil => intro rest; rfl
  | snoc args p x e ih =>
    intro rest
    change sourceCallHeight (args.declsThen (.cons (.declLocal p x (some _)) rest)) = _
    rw [ih]; exact Nat.zero_max _
  | snocStorage args R x e ih =>
    intro rest
    change sourceCallHeight (args.declsThen (.cons (.declStorage R x (some _)) rest)) = _
    rw [ih]; exact Nat.zero_max _
  | snocMemory args R x e ih =>
    intro rest
    change sourceCallHeight (args.declsThen (.cons (.declMem R x (some _) _ _) rest)) = _
    rw [ih]; exact Nat.zero_max _

theorem sourceCallHeight_expandNone {Γ ps Γf : Ctx} (args : Args C Γ ps) (body : Prog C ps Γf) :
    sourceCallHeight (Calls.expandNone args body) = sourceCallHeight body := by
  change max (sourceCallHeight (args.declsThen _)) 0 = _
  rw [sourceCallHeight_declsThen]
  change max (max (sourceCallHeight (body.wk (Thin.atop ps Γ)).2.2) 0) 0 = _
  rw [sourceCallHeight_wk]; omega

theorem sourceCallHeight_expandVal {Γ ps Γf : Ctx} (args : Args C Γ ps) (p : PrimTy) (r : Var)
    (res : Option (Idx Γ (.val p))) (body : Prog C (.val p :: ps) Γf) :
    sourceCallHeight (Calls.expandVal args p r res body) = sourceCallHeight body := by
  cases res <;>
    change max (sourceCallHeight (args.declsThen _)) 0 = _
  all_goals rw [sourceCallHeight_declsThen]
  all_goals change max (max 0 (max (sourceCallHeight (body.wk (Thin.atop (.val p :: ps) Γ)).2.2) 0)) 0 = _
  all_goals rw [sourceCallHeight_wk]; omega

theorem sourceCallHeight_expandMem {Γ ps Γf : Ctx} (args : Args C Γ ps) (R : RefTy) (r : Var)
    (hd : (Ty.ref R).defaultOkS = true) (hm : (Ty.ref R).mapFree = true)
    (body : Prog C (.mem R :: ps) Γf) :
    sourceCallHeight (Calls.expandMem args R r hd hm body) = sourceCallHeight body := by
  change sourceCallHeight (args.declsThen _) = _
  rw [sourceCallHeight_declsThen]
  change max 0 (max (sourceCallHeight (body.wk (Thin.atop (.mem R :: ps) Γ)).2.2) 0) = _
  rw [sourceCallHeight_wk]; omega

end Solidity.Backend.CompilerTotalWide.Structural
