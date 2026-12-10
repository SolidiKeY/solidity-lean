import Solidity.Syntax.Elab
import Solidity.Syntax.Quote
import Solidity.Semantics.RunFuel
import Solidity.Source.SemanticsExamples

/-! Actual-output diagnostic for the quotient/remainder producer binding.
Materialization executes the producer externally; the quoted program's shape
and behavior below are checked by the kernel. This is not a proof of the
opaque public elaborator's defining equation. -/
namespace Solidity.Examples.Lowering.Sim.UncheckedV2.ProducerQuotRem

def C : Contract := { vars := [] }
def Γ : Ctx := [.val .uint, .val .uint]
def locals : ECtx := [("a", .val .uint), ("b", .val .uint)]
def raw (rem : Bool) : List RawStmt :=
  [.assign (.name "a")
    (.binop (if rem then .mod else .div) (.name "a") (.name "b"))]
def scope : ElabScope := { funs := [], unchecked := true }

open Lean Elab Term in
elab "capture_quotrem%" rem:num : term => do
  let r := rem.getNat == 1
  let .ok ((lowered, st), memo) :=
      (((lowerLoops none (raw r)).run scope).run (locals, 0)).run {} |
    throwError "actual lowering refused quotient/remainder"
  let .ok ((ss, st'), memo') :=
      (((elabStmtsP C lowered).run scope).run st).run memo |
    throwError "actual elaboration refused quotient/remainder"
  unless st.2 == 0 && st'.2 == 0 && st.1 == locals && st'.1 == locals &&
      memo.starts.isEmpty && memo.bodies.isEmpty &&
      memo'.starts.isEmpty && memo'.bodies.isEmpty do
    throwError "unexpected producer state change"
  let .ok p := SProg.chain (ECtx.toNCtx locals).names Γ ss |
    throwError "actual placement refused quotient/remainder"
  let (pe, ge, de) := Prog.quoteShared (mkConst ``C) p.2
  let family := mkLambda `Δ BinderInfo.default (mkConst ``Ctx)
    (mkAppN (mkConst ``Prog) #[mkConst ``C, ge, mkBVar 0])
  return mkAppN (mkConst ``Sigma.mk [0,0]) #[mkConst ``Ctx, family, de, pe]

def quotient : Blk C Γ := capture_quotrem% 0
def remainder : Blk C Γ := capture_quotrem% 1

/-- `a = a / b;` under an unchecked caller emits no divisor guard at this site. -/
theorem quotient_shape : quotient = ⟨Γ, .cons (.assignLocal .here
    (.binop .div rfl rfl (.simple (.local .here))
      (.simple (.local (.there .here))))) .nil⟩ := rfl

/-- `a = a % b;` under an unchecked caller emits no divisor guard at this site. -/
theorem remainder_shape : remainder = ⟨Γ, .cons (.assignLocal .here
    (.binop .mod rfl rfl (.simple (.local .here))
      (.simple (.local (.there .here))))) .nil⟩ := rfl

def target : State C Γ :=
  ((State.init C).push (t := .val .uint) ⟨0, by decide⟩).push
    (t := .val .uint) ⟨17, by decide⟩

/-- Actual quotient output on `a = 17, b = 0` loses the panic payload. -/
theorem quotient_zero (fuel : Nat) : quotient.2.runF fuel target = .error .revert := rfl

/-- Actual remainder output on `a = 17, b = 0` loses the panic payload. -/
theorem remainder_zero (fuel : Nat) : remainder.2.runF fuel target = .error .revert := rfl

/-- Empty revert data differs from Solidity's division-by-zero panic bytes. -/
theorem failure_payload_mismatch :
    THalt.revert ≠ THalt.ofData (Source.panicData .divZero) := by decide

/-- Neither actual output returns the required division-by-zero payload at any fuel. -/
theorem exact_panic_not_returned (fuel : Nat) :
    quotient.2.runF fuel target ≠ .error (THalt.ofData (Source.panicData .divZero)) ∧
    remainder.2.runF fuel target ≠ .error (THalt.ofData (Source.panicData .divZero)) := by
  rw [quotient_zero, remainder_zero]
  constructor <;> intro h <;> exact failure_payload_mismatch (Except.error.inj h)

open Source.SemanticsExamples in
/-- The matching typed Source block retains all three identity conversions. -/
def sourceBlock (rem : Bool) :
    Source.RStmt E0 [] false .body [.int .u256, .int .u256] [.int .u256, .int .u256] :=
  .block (.unchecked (.stmt (.expr (.assign (.local .here)
    (.conv (.binary (if rem then .mod else .div)
      (.conv (.local .here) (Or.inr rfl))
      (.conv (.local (.there .here)) (Or.inr rfl))) (Or.inr rfl)))) .nil) .nil)

open Source.SemanticsExamples in
def source : Source.Locals E0.layout [.int .u256, .int .u256] × Source.St E0 :=
  (.cons (.int 17 (by decide)) (.cons (.int 0 (by decide)) .nil), s0)

open Source.SemanticsExamples in
def frame : Source.Fr := { F0 with this := addr 0, sender := addr 0 }

open Source.SemanticsExamples in
def sourceGlobals : Source.Glob E0 :=
  ⟨P0, .viaIR, toyFixed, fun _ => word 0, fun _ _ => false,
    fun _ => .answer (.success []), word 0⟩

open Source.SemanticsExamples in
/-- Source quotient and remainder both preserve their complete panic result. -/
theorem source_zero (rem : Bool) :
    (Source.execS sourceGlobals frame 20 0 none (sourceBlock rem) source.1).run
      (.nil, source.2) =
        (.error (.revert (Source.panicData .divZero)), (.nil, source.2)) := by
  cases rem <;> rfl

#print axioms exact_panic_not_returned
#print axioms source_zero
#print axioms quotient_shape
#print axioms remainder_shape
#print axioms quotient_zero
#print axioms remainder_zero
#print axioms failure_payload_mismatch
end Solidity.Examples.Lowering.Sim.UncheckedV2.ProducerQuotRem
