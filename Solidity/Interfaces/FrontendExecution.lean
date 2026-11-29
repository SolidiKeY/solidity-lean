import Solidity.Frontend.Source
import Solidity.Frontend.SolcJson.IrImport
/-! Execution evidence is external; metadata-accepting predicates do not authenticate it. -/
namespace Solidity.Interfaces.FrontendExecution
open Lean
open Solidity.Frontend.Source (Compiler)
open Solidity.SolcValidation (IrMode)
/-- Observe loaded-byte SHA/version and successful standard-JSON input/output.
`completed` covers source resolution and callbacks with no unrecorded inputs;
this boundary assumes no compiler semantics. -/
structure Environment where
  /-- Exact release bytes must be established independently of hash metadata. -/
  pinnedArtifact : Compiler → ByteArray
  sha256 : ByteArray → String
  version : ByteArray → String
  completed : ByteArray → String → String → Prop
/-- Successful invocation still requires JSON error checks; decode its actual input/output. -/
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
/-- Select the exact IR channel from that same execution output. -/
def SelectedIr (output : Json) (source contract : String) (mode : IrMode)
    (text : String) : Prop :=
  Solidity.Frontend.SolcJson.Ir.lookup output source contract mode = .ok text
end Solidity.Interfaces.FrontendExecution
