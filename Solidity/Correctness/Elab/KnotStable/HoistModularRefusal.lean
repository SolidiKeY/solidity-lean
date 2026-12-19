import Solidity.Correctness.Elab.KnotStable.HoistConditional
import Solidity.Syntax.Elab.CallMeasure

namespace Solidity.ElabKnotLaws.Hoist

open Semantics ElabAgree.HoistConditional

attribute [local irreducible] hoistWith

/-- A statically zero modulus refuses before any capture or callback, for
arbitrary (possibly recursive) operands. The literal is the actual selected
modulus: a zero numeral or an exact zero constant, as production checks it. -/
theorem zeroModulus_check {C : Contract} [FreshNames] (Γ : NCtx) (k : RawExpr)
    (zero : match k with
      | .num n => n = 0
      | .binop .. => ∃ d, k.constRat? = some (0, d) ∧ d ≠ 0
      | _ => False) :
    ∃ h, check C Γ .uint k = .ok (.simple (.lit 0 h)) := by
  cases k with
  | num n =>
    subst zero
    exact ⟨rfl, by rw [check]; rfl⟩
  | binop op a b =>
    obtain ⟨d, const, nonzero⟩ := zero
    refine ⟨rfl, ?_⟩
    rw [check]
    simp only [const, Int.zero_emod, bne_self_eq_false, Bool.or_false, beq_iff_eq, nonzero,
      ↓reduceIte, Int.zero_ediv, bind_pure_comp, pure_bind]
    rfl
  | _ => contradiction

/-- The production modular arm, at any two callback records, refuses a
statically zero modulus in the incoming context before any callback. -/
theorem zeroModulus_run {C : Contract} [FreshNames] (rc rd : ElabRec C)
    (op : ModOp) (a b k : RawExpr) (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo)
    (refused : ∃ h, check C (ECtx.toNCtx st.1) .uint k = .ok (.simple (.lit 0 h))) :
    hoistWith C rc (.modular op a b k) sc st memo =
      hoistWith C rd (.modular op a b k) sc st memo := by
  obtain ⟨_, refused⟩ := refused
  have hlift : (liftM (RawExpr.modular op a b k).foldConst : ElabM RawExpr) =
      pure (.modular op a b k) := rfl
  unfold hoistWith
  extract_lets
  rw [hlift]
  simp -zeta only [pure_bind]
  have readCtx (F : NCtx → ElabM (SProg C × RawExpr)) :
      ((nctx : ElabM NCtx) >>= F) sc st memo = F (ECtx.toNCtx st.1) sc st memo := rfl
  rw [readCtx, readCtx]
  simp -zeta only [refused]
  rfl

/-- Actual modular arithmetic with a statically zero modulus refuses in the
incoming context before hoisting any operand, so the measured knot and its
cutoff agree on the complete result without a callback or decrease premise.
Nonzero moduli and recursive operands remain obligations of the full arm. -/
theorem zeroModulus_dispatch {C : Contract} [FreshNames]
    {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))]
    (μ : ElabV2.Call → ElabScope → α) (e : RawExpr) (sc : ElabScope)
    (selected : match e.foldConst with
      | .ok (.modular _ _ _ k) => match k with
        | .num n => n = 0
        | .binop .. => ∃ d, k.constRat? = some (0, d) ∧ d ≠ 0
        | _ => False
      | _ => False) :
    (knotF C (ElabV2.cut μ (μ (.hoist e) sc) (knotWith μ C)) (.hoist e)).run sc =
      (knotF C (knotWith μ C) (.hoist e)).run sc := by
  cases folded_to : e.foldConst with
  | error err => simp only [folded_to] at selected
  | ok folded =>
    cases folded with
    | modular op a b k =>
      simp only [folded_to] at selected
      have original : RawExpr.modular op a b k = e := by
        rcases ElabHoist.foldConst_same_or_lit e (.modular op a b k) folded_to with same | lit
        · exact same
        · cases lit
      subst e
      funext st memo
      change hoistWith C
        (ElabAgree.callBodyRec C (ElabV2.cut μ (μ (.hoist (.modular op a b k)) sc) (knotWith μ C)))
        (.modular op a b k) sc st memo =
        hoistWith C (ElabAgree.callBodyRec C (knotWith μ C)) (.modular op a b k) sc st memo
      exact zeroModulus_run _ _ op a b k sc st memo
        (zeroModulus_check (ECtx.toNCtx st.1) k selected)
    | _ => simp only [folded_to] at selected

end Solidity.ElabKnotLaws.Hoist
