import Solidity.Site.Playground.GoalProof.RenameUnroll

/-! # `unrollCommutes`, from the `anyDeep` equation

Toward `RetryAgreeProof.ObligationsAgree` (plan step `pg2-playground-proof`,
`Solidity.Goals.playground`). `LowerUnrollProof.unrollCommutes` asks, of each
`try`, that `unrollStmt` keep its `hasJump`. `RawStmt.hasJump` is
`RawStmt.anyDeep RawStmt.isJump`, and `anyDeep` is a `partial def`
(`Syntax/Elab/Context.lean`), so that conjunct needs the definition's
equation. `AnyDeepEq` is that equation, word for word, taken as a named
hypothesis. Given it:

- `hasReturnEq_of_anyDeepEq`: `LoopReturnProof.HasReturnEq` is its instance at `return`;
- `unrollCommutes_eq`: `unrollCommutes` is `effAnnFree`, a syntactic condition with
  no `partial def`: no annotated `while` with an effectful condition where
  lowering reaches. Such a `while` really is lowered differently once unrolled
  (`LowerUnrollProof.lowerStmt_unroll_effectful`); this file does not relate the two;
- `lowerBodyLoops_unrollLoops_erase`: the plain obligation's loop lowering of the
  unrolled body is the original's with every loop specification erased, on each
  prepared body with `effAnnFree`. -/

namespace Solidity.Site.Playground.GoalProof

open Solidity Solidity.Frontend Solidity.Tools.DirectRuntime
open Solidity.Site.Playground.LoopReturnProof Solidity.Site.Playground.LowerUnrollProof

/-- The defining equation of the `partial def` `RawStmt.anyDeep`, as written. -/
def AnyDeepEq : Prop :=
  ∀ (p : RawStmt → Bool) (s : RawStmt), s.anyDeep p = (p s || s.blocks.any (·.any (RawStmt.anyDeep p)))

/-- `HasReturnEq` is `AnyDeepEq` at `return`. -/
theorem hasReturnEq_of_anyDeepEq (hD : AnyDeepEq) : HasReturnEq := fun s => hD _ s

mutual

/-- `unrollStmt` keeps `anyDeep p` for a `p` it keeps. -/
theorem anyDeep_unrollStmt (hD : AnyDeepEq) (p : RawStmt → Bool)
    (hp : ∀ s, p (unrollStmt s) = p s) (s : RawStmt) :
    (unrollStmt s).anyDeep p = s.anyDeep p := by
  rw [hD p (unrollStmt s), hD p s, hp s]
  cases s <;> simp [unrollStmt, RawStmt.blocks, any_anyDeep_unrollLoops hD p hp]

/-- List form of `anyDeep_unrollStmt`. -/
theorem any_anyDeep_unrollLoops (hD : AnyDeepEq) (p : RawStmt → Bool)
    (hp : ∀ s, p (unrollStmt s) = p s) (ss : List RawStmt) :
    (unrollLoops ss).any (RawStmt.anyDeep p) = ss.any (RawStmt.anyDeep p) := by
  cases ss with
  | nil => rfl
  | cons s ss =>
    simp [unrollLoops, anyDeep_unrollStmt hD p hp s, any_anyDeep_unrollLoops hD p hp ss]

end

/-- `unrollStmt` keeps every `break`, `continue` and `return`. -/
theorem hasJump_unrollStmt (hD : AnyDeepEq) (s : RawStmt) :
    (unrollStmt s).hasJump = s.hasJump :=
  anyDeep_unrollStmt hD _ isJump_unrollStmt s

mutual

/-- No annotated `while` with an effectful condition, where lowering reaches
(`unrollCommutesStmt` without its `try` conjunct). -/
def effAnnFreeStmt : RawStmt → Bool
  | .ite _ t e => effAnnFree t && effAnnFree e
  | .unchecked b | .checked _ b | .block b => effAnnFree b
  | .tryCall _ _ _ _ ok err _ pnc other =>
    effAnnFree ok && effAnnFree err && effAnnFree pnc && effAnnFree other
  | .whileLoop a c b => !(c.hasIncDec && loopAnnotated (.whileLoop a c b)) && effAnnFree b
  | .forLoop _ _ _ _ b | .doWhile _ b _ | .loop _ _ b => effAnnFree b
  | _ => true

/-- `effAnnFreeStmt` on every statement. -/
def effAnnFree : List RawStmt → Bool
  | [] => true
  | s :: ss => effAnnFreeStmt s && effAnnFree ss

end

mutual

/-- Given `AnyDeepEq`, `unrollCommutesStmt` is `effAnnFreeStmt`. -/
theorem unrollCommutesStmt_eq (hD : AnyDeepEq) (s : RawStmt) :
    unrollCommutesStmt s = effAnnFreeStmt s := by
  cases s with
  | ite c t e => simp only [unrollCommutesStmt, effAnnFreeStmt, unrollCommutes_eq hD]
  | unchecked b => simp only [unrollCommutesStmt, effAnnFreeStmt, unrollCommutes_eq hD]
  | checked o b => simp only [unrollCommutesStmt, effAnnFreeStmt, unrollCommutes_eq hD]
  | block b => simp only [unrollCommutesStmt, effAnnFreeStmt, unrollCommutes_eq hD]
  | tryCall r g args rets ok err code pnc other =>
    simp only [unrollCommutesStmt, effAnnFreeStmt, unrollCommutes_eq hD, hasJump_unrollStmt hD,
      beq_self_eq_true, Bool.true_and]
  | whileLoop a c b => simp only [unrollCommutesStmt, effAnnFreeStmt, unrollCommutes_eq hD]
  | forLoop a i c u b => simp only [unrollCommutesStmt, effAnnFreeStmt, unrollCommutes_eq hD]
  | doWhile a b c => simp only [unrollCommutesStmt, effAnnFreeStmt, unrollCommutes_eq hD]
  | loop a c b => simp only [unrollCommutesStmt, effAnnFreeStmt, unrollCommutes_eq hD]
  | _ => rfl

/-- Given `AnyDeepEq`, `unrollCommutes` is `effAnnFree`. -/
theorem unrollCommutes_eq (hD : AnyDeepEq) (ss : List RawStmt) :
    unrollCommutes ss = effAnnFree ss := by
  cases ss with
  | nil => rfl
  | cons s ss =>
    simp only [unrollCommutes, effAnnFree, unrollCommutesStmt_eq hD s, unrollCommutes_eq hD ss]

end

/-- The plain obligation's loop lowering of the unrolled body, given
`AnyDeepEq`: the original body prepared (`prepBody`); then, on a prepared body
with `effAnnFree`, the original's lowering with its loop specifications
erased (`eraseSpecs`); on any other, the unrolled prepared body lowered. -/
theorem lowerBodyLoops_unrollLoops_erase (hD : AnyDeepEq) (rets : List String) (nRets : Nat)
    (raw : List RawStmt) :
    lowerBodyLoops rets nRets (unrollLoops raw) =
      prepBody nRets raw >>= fun r =>
        if effAnnFree r then eraseSpecs <$> lowerLoops (some rets) r
        else lowerLoops (some rets) (unrollLoops r) := by
  rw [lowerBodyLoops_unrollLoops (hasReturnEq_of_anyDeepEq hD)]
  congr 1
  funext r
  split
  · rename_i h
    exact lowerLoops_unrollLoops _ r ((unrollCommutes_eq hD r).trans h)
  · rfl

end Solidity.Site.Playground.GoalProof
