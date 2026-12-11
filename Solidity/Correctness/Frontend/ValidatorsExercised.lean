import Solidity.Goals.FrontendValidation
import Solidity.Frontend.SolcJson.ConstValCanonical
import Solidity.Correctness.Frontend.ValidatorsExercised.CallChecks
import Solidity.Correctness.Frontend.ValidatorsExercised.IrAtoms
import Solidity.Correctness.Frontend.ValidatorsExercised.IrChecks
import Solidity.Correctness.Frontend.ValidatorsExercised.JsonFields
import Solidity.Correctness.Frontend.ValidatorsExercised.RationalArith
import Solidity.Correctness.Frontend.ValidatorsExercised.RationalParse
import Solidity.Correctness.Frontend.ValidatorsExercised.Reader
import Solidity.Correctness.Frontend.ValidatorsExercised.YulJsonText
import Solidity.Correctness.Frontend.ValidatorsExercised.YulStructural

/-!
# The frontend validators deliver their acceptance guarantees

`Solidity.Frontend.validators_exercised` closes `Goals.frontendValidatorsExercised`
by assembling the eight `Interfaces.FrontendValidation` conjuncts from the part
modules under `ValidatorsExercised/` and `Frontend.ConstVal.constVal_canonical`. Nothing is
re-proved here. The `Faithful` and `SelectedIr` hypotheses the goal names are
external assumptions; the conjuncts hold without them.
-/

namespace Solidity.Frontend
open Solidity.Interfaces.FrontendValidation ValidatorsExercised

/-- `RationalChecks`: clauses 1-6 and 8 from `RationalArith`, 7 from
`ConstVal.constVal_canonical`, 9 from `RationalParse`. -/
theorem ValidatorsExercised.rationalChecks : RationalChecks :=
  ⟨rational_make, rational_add, rational_sub, rational_mul, rational_div, rational_int,
    fun _ _ h => ConstVal.constVal_canonical h, rational_pow, parseRational_spec⟩

/-- `YulChecks`: clauses 2-8 from `YulJsonText`, 1 and 9-15 from `YulStructural`. -/
theorem ValidatorsExercised.yulChecks : YulChecks :=
  have ⟨h2, h3, h4, h5, h6, h7, h8⟩ := yulJsonText
  ⟨YulStructural.declarationTable, h2, h3, h4, h5, h6, h7, h8, YulStructural.scopedJson,
    YulStructural.forwardJson, YulStructural.checkedExpression, YulStructural.wordsChecked,
    YulStructural.scopedParse, YulStructural.builtinParsed, YulStructural.builtinJsonChecked,
    YulStructural.attachedUse⟩

theorem validators_exercised : Solidity.Goals.frontendValidatorsExercised :=
  fun _ _ _ _ _ _ _ _ => ⟨jsonFields, irAtoms, rationalChecks, sourceLiterals, readerChecks,
    callChecks, yulChecks, fun _ _ _ text _ => irChecks text⟩

end Solidity.Frontend
