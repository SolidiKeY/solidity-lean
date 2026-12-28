import Solidity.Goals.FrontendValidation

namespace Solidity.Goals.Stubs.FixLibraryAdmissionSourceProducer
open Solidity.Interfaces.FrontendExecution Solidity.Interfaces.FrontendValidation

theorem frontendValidatorsExercised :
    ∀ (env : Environment) (compiler : Solidity.Frontend.Source.Compiler) (artifact : ByteArray)
      (inputText outputText : String) (input output : Lean.Json),
      Faithful env compiler artifact inputText outputText input output →
      JsonFields ∧ IrAtoms ∧ RationalChecks ∧ SourceLiterals ∧ ReaderChecks ∧ CallChecks ∧ YulChecks ∧
      ∀ source contract mode text, SelectedIr output source contract mode text → IrChecks text := by
  sorry

end Solidity.Goals.Stubs.FixLibraryAdmissionSourceProducer
