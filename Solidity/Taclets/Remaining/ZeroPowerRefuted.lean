import Solidity.Solkey.Taclets.Expressions
import Solidity.Tools.Counterexample

/-! `unprovableZeroPowerWideExponent` of `taclets/Expressions.sol` refuted: `0 ** 4294967296`
is `0`, so `assert(r == 1)` panics from every state.  `sol_refute` would unfold `Int.pow` once
per unit of the exponent; here the program is run statement by statement and the power is
rewritten by `Int.zero_pow`, so nothing evaluates the exponent. -/

open Solidity
open scoped Scoped

namespace Solidity.Taclets.ZeroPower

/-- `0 ** y` is `0` at `uint`, for every nonzero `y`. -/
theorem evalT_zero_pow (y : PrimTy.uint.Denote) (hy : y.1 ≠ 0) :
    BinOp.evalT .pow (p := .uint) rfl (PrimTy.dflt .uint) y = some (PrimTy.dflt .uint) := by
  have h0 : 0 ≤ y.1 := (of_decide_eq_true y.2).1
  have hp : BinOp.arithInt .pow 0 y.1 = some 0 := by
    rw [BinOp.arithInt, if_neg (by omega), Int.zero_pow (by omega)]
  exact (congrArg (·.bind (PrimTy.ofInt? .uint)) hp :)

/-- `uint e = 4294967296; uint r = 0 ** e; assert(r == 1);` -/
def prog : Prog Solkey.Taclets.Expressions [] [.val .uint, .val .uint] :=
  .cons (.declLocal .uint (.user "e") (some (.simple (.lit 4294967296 rfl)))) <|
  .cons (.declLocal .uint (.user "r")
    (some (.binop .pow rfl rfl (.simple (.lit 0 rfl)) (.simple (.local .here))))) <|
  .cons (.assert (.binop .eqB rfl rfl (.simple (.local .here)) (.simple (.lit 1 rfl)))) .nil

/-- The second statement, with `e` any nonzero `y`: `r` is `0`. -/
theorem run_pow (σ : State Solkey.Taclets.Expressions []) (y : PrimTy.uint.Denote) (hy : y.1 ≠ 0) :
    Stmt.run (σ.push (t := .val .uint) y) (.declLocal .uint (.user "r")
        (some (.binop .pow rfl rfl (.simple (.lit 0 rfl)) (.simple (.local .here))))) =
      .ok ⟨(σ.push (t := .val .uint) y).push (t := .val .uint) (PrimTy.dflt .uint),
        List.prefix_refl _⟩ :=
  congrArg (fun v => (TRes.ofOpt v).bind fun v => (.ok
      ⟨(σ.push (t := .val .uint) y).push (t := .val .uint) v, List.prefix_refl _⟩ :
    TRes (Out _ σ.H [.val .uint, .val .uint]))) (evalT_zero_pow y hy)

/-- The program panics from every state. -/
theorem run_prog (σ : State Solkey.Taclets.Expressions []) : prog.run σ = .error .panic := by
  have h₁ : Stmt.run σ (.declLocal .uint (.user "e") (some (.simple (.lit 4294967296 rfl)))) =
      .ok ⟨σ.push (t := .val .uint) (PrimTy.ofLit .uint 4294967296 rfl), List.prefix_refl _⟩ := rfl
  rw [prog, Prog.run_cons_ok h₁, Prog.run_cons_ok (run_pow σ _ (by decide))]
  rfl

end Solidity.Taclets.ZeroPower

open Solidity.Taclets.ZeroPower in
theorem Solkey.Taclets.Expressions.unprovableZeroPowerWideExponent.refuted : ¬ (⊢ Solkey.Taclets.Expressions.unprovableZeroPowerWideExponent.problem) := by
  refine Proves.not_of_not_valid fun hv => ?_
  let σ : State Solkey.Taclets.Expressions [] := Tools.Cand.tstate _ { st := SFields.dflt _, args := [] }
  -- the obligation is `callPre → wt(storage) → ⟨prog⟩ true`
  have h : _ → _ → Modality.afterRunTR .diamond (holds · .tt) (Prog.runFrames σ prog .nil) := hv σ
  have h' := h (Fml.eval3_tt (dom := fun _ => []) (by decide))
    (Fml.eval3_tt (dom := fun _ => []) (by decide +kernel))
  rw [Prog.runFrames, run_prog] at h'
  exact h'.2 rfl

/--
info: 'Solkey.Taclets.Expressions.unprovableZeroPowerWideExponent.refuted' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms Solkey.Taclets.Expressions.unprovableZeroPowerWideExponent.refuted
