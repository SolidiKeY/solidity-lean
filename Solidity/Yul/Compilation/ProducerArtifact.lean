import Solidity.Yul.Compilation.Artifact
import Solidity.Yul.Compilation.WordExecution

/-! Exact-code artifacts from successful producer emission and word selection. -/
namespace Solidity.Yul.Compilation.AcceptedArtifact

/-- A successful emitted and selected producer result already supplies both
artifact directions, without a new source or machine assumption. -/
def ofCompiled {c : Control} {n fuel : Nat} {stmt : Stmt [] [] c n}
    (compiled : ProducerStatements.Compiled fuel stmt) (depth : Nat)
    (p : Backend.Program) (code : List Evm.Instr)
    (emitted : compiled.lowered.code depth = some p)
    (selected : WordMachine.selectCode p = some code) : Artifact depth stmt :=
  Artifact.ofTotalRun compiled.profile code fuel compiled.update compiled.source
    (WordExecution.loweredStmt_machine compiled.lowered depth p code emitted selected)

end Solidity.Yul.Compilation.AcceptedArtifact
