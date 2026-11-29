import Solidity.Frontend.Source
import Solidity.Frontend.SolcJson.IrImport
namespace Solidity.Interfaces.FrontendExecution
open Lean
open Solidity.Frontend.Source (Compiler)
open Solidity.SolcValidation (IrMode)
structure Environment where
    pinnedArtifact : Compiler → ByteArray
  sha256 : ByteArray → String
  version : ByteArray → String
  completed : ByteArray → String → String → Prop
def Faithful (env : Environment) (compiler : Compiler) (artifact : ByteArray)
    (inputText outputText : String) (input output : Json) : Prop :=
  artifact = env.pinnedArtifact compiler ∧
  env.sha256 artifact = compiler.sha256 ∧ env.version artifact = compiler.version ∧
  env.completed artifact inputText outputText ∧
  Json.parse inputText = .ok input ∧ Json.parse outputText = .ok output ∧
  ((output.getObjVal? "errors").toOption = none ∨
    ∃ errors, output.getObjValAs? (Array Json) "errors" = .ok errors ∧
      ∀ diagnostic ∈ errors.toList, ∃ severity,
        diagnostic.getObjValAs? String "severity" = .ok severity ∧ severity ≠ "error")
def SelectedIr (output : Json) (source contract : String) (mode : IrMode)
    (text : String) : Prop :=
  Solidity.Frontend.SolcJson.Ir.lookup output source contract mode = .ok text
end Solidity.Interfaces.FrontendExecution
