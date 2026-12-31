import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.EncodingRoute

/-!
# Encoder inputs at the reserved rank

`encoder_charges` gives the expression charges for the seven undeclared encoders.
`input_below` supplies the input comparison of `EncodingRoute.encoding_at_scope`
for every `EncodeInput` constructor, with arbitrary payment and trailing components.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EncoderReservedInputs
open Semantics ElabV2 ElabV3
open ElabAgree.HoistBuiltinDecreases.Encodings

variable {sc : ElabScope} {f : String}

/-- The reserved leading scheme still charges the selected undeclared encoder and
leaves `uint8` and `keccak256` free. -/
theorem encoder_charges (builtin : sc.funs.all (·.1 != f) = true)
    (selected : isEncoder f = true) : EncoderCodings.Charges (DispatchReserve.leading sc).w.call f := by
  have encoded : encodeBuiltin f = true := by
    simp only [isEncoder, Bool.or_eq_true, beq_iff_eq] at selected
    rcases selected with (((((rfl | rfl) | rfl) | rfl) | rfl) | rfl) | rfl <;> decide
  have base := LeadingCount.encoder_charges encoded builtin
  change EncoderCodings.Charges (DispatchReserve.charge (· = callValueName) 1 (LeadingCount.lead sc)) f
  exact ⟨(if_neg (by decide : "uint8" ≠ callValueName)).trans base.byte,
    (if_neg (by decide : "keccak256" ≠ callValueName)).trans base.hash,
    Nat.lt_of_lt_of_le base.call (DispatchReserve.charge_le (LeadingCount.lead sc) f).1⟩

/-- The input comparison at the call's own scope for `EncodingRoute.encoding_at_scope`. -/
theorem input_below (payment trailing : Call → ElabScope → Nat) {args : List RawExpr}
    (builtin : sc.funs.all (·.1 != f) = true) (selected : isEncoder f = true) :
    let rank := StatementLexLift.pair
      (CallLexLift.pair (DispatchReserve.value DispatchReserve.leading) payment) trailing
    ∀ a, EncodeInput (.call f args) a →
      WellFoundedRelation.rel (rank (.hoist a) sc) (rank (.hoist (.call f args)) sc) := by
  intro rank a h
  apply Prod.Lex.left
  apply Prod.Lex.left
  rw [DispatchReserve.value, DispatchReserve.value]
  exact EncodingRoute.input_count (encoder_charges builtin selected) h

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EncoderReservedInputs.encoder_charges' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms encoder_charges
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EncoderReservedInputs.input_below' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms input_below

end Solidity.ElabKnotLaws.RankClosed.EncoderReservedInputs
