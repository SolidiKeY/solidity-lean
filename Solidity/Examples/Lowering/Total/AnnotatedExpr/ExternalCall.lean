import Solidity.Correctness.Lowering.Total.Decode.AnnotatedExpr.ExternalCall
import Solidity.Source.SemanticsExamples

namespace Solidity.Examples.Lowering.Total.AnnotatedExpr.ExternalCall
open Solidity.Source Solidity.Source.SemanticsExamples
open Solidity.Correctness.Lowering.Total.Decode.AnnotatedExpr
open Solidity.Roadmap (Pipeline Outcome)

private def params : Syn (.list .param) := .cons (.param (.elem (.int false 256 (by decide))) none none) pUint
private def decl : Decl := ⟨.function, "probe", some "I", false, fn "probe" params pUint .external⟩
private theorem signature : decl.fnSig E0 = some ([uint, uint], [uint]) := by decide
private abbrev Ctx : RCtx := [.contract ⟨none, "I"⟩, uint, u8]
private def receiver : Expr E0 Ctx (.contract ⟨none, "I"⟩) := ⟨.local .here, fun _ => true⟩
private def one : Expr E0 Ctx u8 := ⟨.conv (.const (Q.ofInt 1)) (.inl (by decide)), fun _ => true⟩
private def byte (checked : Bool) : Expr E0 Ctx u8 :=
  Expr.binary .add checked ⟨.local (.there (.there .here)), fun _ => true⟩ one
private def amount (checked : Bool) : Expr E0 Ctx uint :=
  Expr.binary .add checked ⟨.local (.there .here), fun _ => true⟩
    ⟨.conv (.const (Q.ofInt 1)) (.inl (by decide)), fun _ => true⟩
private def args (checked : Bool) : ConvArgs E0 Ctx [uint, uint] :=
  ConvArgs.cons one (by decide) (ConvArgs.cons (byte checked) (by decide) .nil)
private def call (valueChecked argChecked : Bool) : Expr E0 Ctx uint :=
  Expr.externalCall true receiver decl signature (amount valueChecked) (args argChecked)
private def locals : Locals E0.layout Ctx :=
  .cons (.contract ext) (.cons (.int 115792089237316195423570985008687907853269984665640564039457584007913129639935 (by decide)) (.cons (.int 255 (by decide)) .nil))
private def glob (pipeline : Pipeline) (out : Outcome) : Glob E0 :=
  { G0 pipeline with hasCode := fun _ _ => true, callee := fun _ => .answer out }
private def input : Solidity.Roadmap.Bytes := selOf "probe(uint256,uint256)" ++ wordBytes (word 1) ++ wordBytes (word 0)
private def resultState (out : Outcome) : St E0 :=
  { s0 with events := [.call ext (word 0) input false, .answer out none] }

/-- `probe(1, unchecked(uint8(255) + 1))`: the nested second argument keeps its annotation. -/
theorem nested_argument : (call false false).at [2, 1, 0] = some ⟨u8, byte false⟩ := by
  rw [call, Expr.externalCall_at]
  rfl
/-- The exported child equations retain the actual receiver and wrapped-value annotations. -/
theorem children : (call false false).at [0] = some ⟨.contract ⟨none, "I"⟩, receiver⟩ ∧
    (call false false).at [1] = some ⟨uint, amount false⟩ :=
  Expr.externalCall_children true receiver decl signature (amount false) (args false)
/-- The exported helper equation preserves the real converted arguments and their full mode. -/
theorem argument_helper :
    (Term.expr (call false false).term).at [2] = some (.convArgs (args false).term) ∧
    (call false false).mode.child 2 = (args false).mode :=
  Expr.externalCall_args true receiver decl signature (amount false) (args false)
/-- The second argument's checked literal survives below the wrapping binary. -/
theorem nested_literal : (call false false).at [2, 1, 0, 1] = some ⟨u8, one⟩ := rfl
/-- Mixed parent, value, argument and literal modes are genuinely independent. -/
theorem modes : (call false false).mode [] = true ∧
    (call false false).mode [1] = false ∧ (call false false).mode [2, 1, 0] = false ∧
    (call false false).mode [2, 1, 0, 1] = true := ⟨rfl, rfl, rfl, rfl⟩

/-- The actual uint256 return decoder produces seven without any assumed result. -/
theorem decode_return :
    (extReturn (E := E0) (Γ := Ctx) [uint] (.success (wordBytes (word 7)))) =
      pure (.val (.int 7 (by decide))) := rfl

private def voidDecl : Decl := ⟨.function, "probe", some "I", false, fn "probe" params .nil .external⟩
private theorem voidSignature : voidDecl.fnSig E0 = some ([uint, uint], []) := by decide
private def voidCall : Expr E0 Ctx (.tuple []) :=
  Expr.externalCall true receiver voidDecl voidSignature (amount false) (args false)

/-- Wrapping the amount and second argument reaches the real call and empty-return decoder. -/
theorem success (pipeline : Pipeline) :
    (voidCall.eval (glob pipeline (.success [])) F0 12).run (locals, s0) =
      (.ok RVal.unit, (locals, resultState (.success []))) := by
  rw [voidCall, Expr.eval_externalCall]
  cases pipeline <;> (apply Prod.ext <;> rfl)
/-- The nonempty return route also decodes seven after the actual mixed-mode external call. -/
theorem uint_success (pipeline : Pipeline) :
    ((call false false).eval (glob pipeline (.success (wordBytes (word 7)))) F0 7).run (locals, s0) =
      (.ok (.val (.int 7 (by decide))), (locals, resultState (.success (wordBytes (word 7))))) := by
  cases pipeline <;> (apply Prod.ext <;> rfl)
/-- Checking the amount instead panics before evaluating arguments or calling out. -/
theorem checked_value (pipeline : Pipeline) :
    ((call true false).eval (glob pipeline (.success [])) F0 12).run (locals, s0) =
      (.error (.revert (panicData .arithmetic)), (locals, s0)) := by
  cases pipeline <;> rfl
/-- Checking only the second argument panics after the wrapped amount, before external events. -/
theorem checked_argument (pipeline : Pipeline) :
    ((call false true).eval (glob pipeline (.success [])) F0 12).run (locals, s0) =
      (.error (.revert (panicData .arithmetic)), (locals, s0)) := by
  cases pipeline <;> rfl
/-- Missing code fails at the actual code-presence guard with the complete original state. -/
theorem missing_code :
    ((call false false).eval {glob .viaIR (.success []) with hasCode := fun _ _ => false} F0 12).run
      (locals, s0) = (.error (.revert []), (locals, s0)) := rfl
/-- A real external revert keeps the payload and ordered call/answer events. -/
theorem external_revert :
    ((call false false).eval (glob .viaIR (.revert [7])) F0 12).run (locals, s0) =
      (.error (.revert [7]), (locals, resultState (.revert [7]))) := rfl
/-- A successful call with a short return buffer fails in actual return decoding. -/
theorem short_return :
    ((call false false).eval (glob .viaIR (.success [])) F0 12).run (locals, s0) =
      (.error (.revert []), (locals, resultState (.success []))) := rfl
/-- No fuel executes no child or event. -/
theorem zero_fuel :
    ((call false false).eval (glob .viaIR (.success [])) F0 0).run (locals, s0) =
      (.error .timeout, (locals, s0)) := by
  rw [call, Expr.eval_externalCall_zero]
  rfl
/-- The deepest nested converted argument just fits at seven ticks in both pipelines. -/
theorem fuel_boundary_success (pipeline : Pipeline) :
    (voidCall.eval (glob pipeline (.success [])) F0 7).run (locals, s0) =
      (.ok RVal.unit, (locals, resultState (.success []))) := by
  cases pipeline <;> (apply Prod.ext <;> rfl)
/-- One fewer tick exhausts during argument evaluation, before any external event. -/
theorem fuel_boundary_timeout (pipeline : Pipeline) :
    (voidCall.eval (glob pipeline (.success [])) F0 6).run (locals, s0) =
      (.error .timeout, (locals, s0)) := by
  cases pipeline <;> rfl
end Solidity.Examples.Lowering.Total.AnnotatedExpr.ExternalCall
