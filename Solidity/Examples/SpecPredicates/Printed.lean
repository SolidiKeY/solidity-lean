import Solidity.Calculus.SpecPredicates.Print

/-! The rewrites on predicate calls and the notation, as they print. -/

namespace Solidity.Examples.SpecPredicates.Printed

open Solidity Solidity.SpecPred
open scoped Solidity.SpecPred

/--
info: @SpecTaclet.predUnfold : ∀ {C : Contract} {Γ Δ ps : Ctx} (K : Ctxt C Δ Γ) (P : Pred C ps) (θ : Binding C Δ ps),
  dl{ rewrite K⟪dl{ pred P under θ }⟫ ⇝ K⟪dl{ reveal P under θ }⟫ }
-/
#guard_msgs in
#check @SpecTaclet.predUnfold

/--
info: @SpecTaclet.predFold : ∀ {C : Contract} {Γ Δ ps : Ctx} (K : Ctxt C Δ Γ) (P : Pred C ps) (θ : Binding C Δ ps),
  dl{ rewrite K⟪dl{ reveal P under θ }⟫ ⇝ K⟪dl{ pred P under θ }⟫ }
-/
#guard_msgs in
#check @SpecTaclet.predFold

/--
info: @SpecTaclet.lemmaRewrite : ∀ {C : Contract} {Γ Δ ps : Ctx} (K : Ctxt C Δ Γ) (l r : Form C ps) (θ : Binding C Δ ps),
  (∀ (σ : State C ps), holds σ l.toFml ↔ holds σ r.toFml) →
    θ.returnsB = true → dl{ rewrite K⟪dl{ spec l under θ }⟫ ⇝ K⟪dl{ spec r under θ }⟫ }
-/
#guard_msgs in
#check @SpecTaclet.lemmaRewrite

variable {C : Contract} {Γ ps : Ctx} (P : Pred C [.val .uint]) (Q : Pred C ps) (v : Tm C Γ (.val .uint))
  (s : Idx Γ .old) (n : Idx Γ .oldNet) (φ : Form C ps) (θ : Binding C Γ ps)

/-- info: dl{ pred P(args![Arg.val v]) } : Form C Γ -/
#guard_msgs in
#check dl{ pred P(args![.val v]) }

/-- info: dl{ pred P(args![Arg.val v]) @ Tm.pvS s, Arg.oldNet n } : Form C Γ -/
#guard_msgs in
#check dl{ pred P(args![.val v]) @ .pvS s, .oldNet n }

/-- info: dl{ pred Q under θ } : Form C Γ -/
#guard_msgs in
#check dl{ pred Q under θ }

/-- info: dl{ reveal Q under θ } : Form C Γ -/
#guard_msgs in
#check dl{ reveal Q under θ }

/-- info: dl{ spec φ under θ } : Form C Γ -/
#guard_msgs in
#check dl{ spec φ under θ }

/-- The notation is the call's constructor. -/
example : dl{ pred P(args![.val v]) } = P.call { args := .cons (.val v) .nil } := rfl

end Solidity.Examples.SpecPredicates.Printed
