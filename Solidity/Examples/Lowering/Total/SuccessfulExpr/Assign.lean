import Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr.Assign
import Solidity.Source.SemanticsExamples

/-! Local Source checks and producer refusal boundaries, not external EVM tests. -/
namespace Solidity.Examples.Lowering.Total.SuccessfulExpr.Assign
open Source
open Solidity.Correctness.Lowering.Total.Decode.SuccessfulExpr

private def Γ : Source.Ctx :=
  { env := (Syn.unit .nil).env, scope := none,
    locals := [("x", .int IntTy.u256), ("b", .bool)] }
private def one : Syn .expr := .lit (.num (.dec 1 0 0))
private def two : Syn .expr := .lit (.num (.dec 2 0 0))
private def ty (e : Syn .expr) : Option STy := (Typed.infer Γ e).map (·.1)

-- All wrapping tags retain their canonical expanded assignment spelling.
#guard ty (WrapOp.add.assignSyntax (.ident "x") one) = some (.int IntTy.u256)
#guard ty (WrapOp.sub.assignSyntax (.ident "x") one) = some (.int IntTy.u256)
#guard ty (WrapOp.mul.assignSyntax (.ident "x") one) = some (.int IntTy.u256)
#guard ty (WrapOp.pow.assignSyntax (.ident "x") two) = some (.int IntTy.u256)
#guard ty (WrapOp.pow.syntax two two) = some (.rational (Q.ofInt 4))
#guard ty (WrapOp.pow.syntax (.ident "x") (.ident "b")) = none
#guard ty (WrapOp.pow.syntax (.ident "b") one) = none
#guard ty (WrapOp.add.assignSyntax one one) = none
#guard ty (.assign .add (.ident "x") (.ident "b")) = none
#guard ty (.exp two (.lit (.num (.dec 5 1 0)))) = none

/-- Wrapping power remains outside the frozen compound decoder. -/
example : Solidity.Correctness.Lowering.Total.Decode.assignOp .powW = none :=
  wrapping_assign_decoder_refused .pow
/-- Constant-first inference also covers wrapping addition. -/
example : ∃ d, Typed.inferN 3 Γ (.addSub .add two two) = some ⟨.rational (Q.ofInt 4), d⟩ :=
  inferN_wrappingConst .add rfl
/-- A fractional constant exponent is refused even when both children infer. -/
example : Typed.inferN 3 Γ (.exp two (.lit (.num (.dec 5 1 0)))) = none :=
  inferN_powW_unfolded rfl rfl rfl rfl rfl

/-- Operand equations compose through the actual addition inference branch. -/
example : ∃ d, Typed.inferN 3 Γ (.addSub .add (.ident "x") two) =
    some ⟨.int IntTy.u256, d⟩ :=
  inferN_wrappingArithmetic .add (by decide) rfl rfl rfl rfl rfl
/-- Multiplication uses the same common-type admission check. -/
example : ∃ d, Typed.inferN 3 Γ (.mulDivMod .mul (.ident "x") two) =
    some ⟨.int IntTy.u256, d⟩ :=
  inferN_wrappingArithmetic .mul (by decide) rfl rfl rfl rfl rfl
/-- Runtime power uses the exported actual-child inference step. -/
example : ∃ d, Typed.inferN 3 Γ (.exp (.ident "x") two) =
    some ⟨.int IntTy.u256, d⟩ :=
  ⟨_, inferN_powW (τ := .int IntTy.u256) (a := .ident "x") (b := two) rfl rfl rfl rfl rfl⟩
/-- Constant folding remains admitted instead of assuming nonconstant operands. -/
example : ∃ d, Typed.inferN 3 Γ (.exp two two) = some ⟨.rational (Q.ofInt 4), d⟩ :=
  ⟨_, inferN_powW_const rfl⟩
/-- Expanded power assignment composes actual recursive inference equations. -/
example : ∃ d, Typed.inferN 4 Γ (WrapOp.pow.assignSyntax (.ident "x") two) =
    some ⟨.int IntTy.u256, d⟩ :=
  ⟨_, inferN_powW_assign rfl rfl rfl rfl rfl rfl rfl rfl⟩
/-- Boolean compound RHS is refused despite successful inference of both children. -/
example : Typed.inferN 3 Γ (.assign .add (.ident "x") (.ident "b")) = none :=
  inferN_compound_refused .add (by decide) rfl rfl rfl

/-- Carriers admit wrapping nested in original operands without v1 decoding. -/
example {T R C a b c a' b' c'} (ha : Input T R C a a')
    (hb : Input T R C b b') (hc : Input T R C c c') :
    Input T R C (.assign a (.binop .powW a (.binop .addW b c)))
      (WrapOp.pow.assignSyntax a' (.addSub .add b' c')) :=
  (WrappingAssign.mk (op := .pow) ha (.wrapping .add hb hc)).expanded_input

open Source.SemanticsExamples (E0 F0 u8 intOf l255 revertOf)
local notation "srcGlob" => Source.SemanticsExamples.G0
private def smallOne : Locals E0.layout [u8] := .cons (.int 1 (by decide)) .nil
private def setTwo : RExpr E0 [u8] u8 :=
  .assign (.local .here) (.conv (.const (Q.ofInt 2)) (.inl (by decide)))
private def readAfterRhs : RExpr E0 [u8] u8 :=
  .compound .add (.local .here) setTwo (by decide)
private def powerWrite : RExpr E0 [u8] u8 :=
  .assign (.local .here) (.shiftLike .exp (.local .here) setTwo (by decide))
private def wrapPower : RExpr E0 [u8] u8 :=
  .assign (.local .here) (.shiftLike .exp (.local .here) (.const (Q.ofInt 2)) (by decide))

/-- The compound read sees the RHS write before reading the old target value. -/
example : intOf ((evalE (srcGlob .legacy) F0 12 readAfterRhs).run (smallOne, St.init E0)) = some 4 := by
  unfold readAfterRhs
  rw [eval_compound_order]
  decide
/-- Compound target read order is the same for the other pipeline. -/
example : intOf ((evalE (srcGlob .viaIR) F0 12 readAfterRhs).run (smallOne, St.init E0)) = some 4 := by decide
/-- Legacy power reads the base after the effectful exponent. -/
example : intOf ((evalE (srcGlob .legacy) {F0 with checked := false} 12 powerWrite).run
    (smallOne, St.init E0)) = some 4 := by
  unfold powerWrite
  rw [eval_assign_order, eval_power_order]
  decide
/-- Via-IR power holds the base before the effectful exponent. -/
example : intOf ((evalE (srcGlob .viaIR) {F0 with checked := false} 12 powerWrite).run
    (smallOne, St.init E0)) = some 1 := by decide
/-- Unchecked power wraps at the actual target width. -/
example : intOf ((evalE (srcGlob .legacy) {F0 with checked := false} 12 wrapPower).run
    (l255, St.init E0)) = some 1 := by decide
/-- The checked frame still refuses the same overflowing power. -/
example : revertOf ((evalE (srcGlob .legacy) F0 12 wrapPower).run (l255, St.init E0)) =
    some (panicData .arithmetic) := by decide

variable (C : Contract) [FreshNames]
/-- Successful production returns its target after the actual statement child. -/
example (rc : ElabRec C) (op : BinOp) (l r : RawExpr) (P : SProg C)
    (he : l.hasIncDec = false) (hf : (RawExpr.opAssign op l r).foldConst = .ok (.opAssign op l r))
    (sc : ElabScope) (st st' : ECtx × Nat) (m m' : CallMemo)
    (hq : rc.elabStmtsP [.opAssign op l r] sc st m = .ok ((P, st'), m')) :
    hoistWith C rc (.opAssign op l r) sc st m = .ok (((P, l), st'), m') :=
  (compound_run C rc _ l r op hf sc st st' m m' (P, l)).mpr ⟨he, rfl, hq⟩

/-- With an effect-free target the actual statement schedule still runs RHS
before target, retaining the independently supplied successful child transitions. -/
example (rc : ElabRec C) (op : BinOp) (l r r' l' : RawExpr)
    (P Q : SProg C) (he : l.hasIncDec = false) (sc : ElabScope)
    (s0 s1 s2 : ECtx × Nat) (m0 m1 m2 : CallMemo)
    (hr : rc.hoist r sc s0 m0 = .ok (((P, r'), s1), m1))
    (hl : rc.hoist l sc s1 m1 = .ok (((Q, l'), s2), m2)) :
    hoistStmtWith C rc (.opAssign op l r) sc s0 m0 =
      .ok (((P ++ [] ++ Q, .opAssign op l' r'), s2), m2) :=
  compound_stmt_of_runs C rc op l r r' r' l' P [] Q sc s0 s1 s1 s2 m0 m1 m1 m2
    hr (by simp [he]; rfl) hl

/-- An effectful statement target requires the actual RHS capture transition
before target hoisting; unlike the expression case it is not simply refused. -/
example (rc : ElabRec C) (op : BinOp) (l r r' r'' l' : RawExpr)
    (P Pc Q : SProg C) (he : l.hasIncDec = true) (sc : ElabScope)
    (s0 s1 s2 s3 : ECtx × Nat) (m0 m1 m2 m3 : CallMemo)
    (hr : rc.hoist r sc s0 m0 = .ok (((P, r'), s1), m1))
    (hc : captureExpr C r' sc s1 m1 = .ok (((Pc, r''), s2), m2))
    (hl : rc.hoist l sc s2 m2 = .ok (((Q, l'), s3), m3)) :
    hoistStmtWith C rc (.opAssign op l r) sc s0 m0 =
      .ok (((P ++ Pc ++ Q, .opAssign op l' r''), s3), m3) :=
  compound_stmt_of_runs C rc op l r r' r'' l' P Pc Q sc s0 s1 s2 s3 m0 m1 m2 m3
    hr (by simpa [he] using hc) hl

/-- Successful expression production cannot duplicate a target with increment effects. -/
example (rc : ElabRec C) (op : BinOp) (l r : RawExpr)
    (he : l.hasIncDec = true) (hf : (RawExpr.opAssign op l r).foldConst = .ok (.opAssign op l r))
    (sc : ElabScope) (st st' : ECtx × Nat) (m m' : CallMemo) (out : SProg C × RawExpr) :
    hoistWith C rc (.opAssign op l r) sc st m ≠ .ok ((out, st'), m') := by
  intro h
  have hx := (compound_run C rc _ l r op hf sc st st' m m' out).mp h
  simp [he] at hx

/-- Actual narrowed power production composes with the supplied child carrier,
including cast or mask results, rather than requiring a v1 power spelling. -/
example {T R} (rc : ElabRec C) {l r e : RawExpr} {l' e' : Syn .expr}
    {Γ : Source.Ctx} {n : Nat} {τ σ : STy}
    (sc : ElabScope) (ctx0 : ECtx) (k : Nat) (m m' : CallMemo)
    (out : SProg C) (st' : ECtx × Nat)
    (hn : narrowWrapNode C sc.unchecked ctx0 (.binop .powW l r) = .ok e)
    (hp : (if (match (generalizing := false) e with | .call .. => true | _ => false)
      then rc.elabStmtP (.assign l e) else rc.elabStmt1 (.assign l e))
      sc (ctx0, k) m = .ok ((out, st'), m'))
    (il : Input T R C l l') (ie : Input T R C e e')
    {lv : LVal Γ l' τ} {d : Typed Γ e' σ}
    (hl : LVal.inferN n Γ l' = some ⟨τ, lv⟩)
    (hr : Typed.inferN n Γ e' = some ⟨σ, d⟩)
    (hi : σ.implicit Γ.isBase Γ.mapFree τ = true)
    (hm : Γ.assignRefused τ l' = false) :
    elabStmt1With C rc (.opAssign .powW l r) sc (ctx0, k) m = .ok ((out, st'), m') ∧
      Nonempty (Input T R C (.assign l e) (.assign .assign l' e')) ∧
      Typed.inferN (n + 1) Γ (.assign .assign l' e') = some ⟨τ, .assign lv d hi hm⟩ :=
  wrapping_producer_infers C rc .pow sc ctx0 k m m' out st' hn hp il ie hl hr hi hm

end Solidity.Examples.Lowering.Total.SuccessfulExpr.Assign
