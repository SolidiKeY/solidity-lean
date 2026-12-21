import Solidity.Lowering.V07.RecursiveGraphControls
import Solidity.Lowering.V07.LocationGraphInterface
/-! H15 location witnesses and actual Source declaration-admission gap.
This does not provide
an Admission inhabitant or complete Source/solc location adequacy. -/
namespace Solidity.Lowering.V07.LocationGraphLaws
open Solidity Solidity.Lowering.V07
open LocationGraphInterface
abbrev E := RecursiveGraphControls.mappingEnv
abbrev loop := GraphAdmissionBoundary.loopName
abbrev C : Source.Ctx := {env := E,scope := none,locals := []}



theorem struct_memory_bad : ¬ StructAdmissible E loop .memory := by decide

theorem user_type_memory :
    (Source.Syn.userType ⟨"Loop",[]⟩).ty E none .memory = some (.struct .memory loop) := by decide


def typed_local (k : Source.SCtx) :
    Source.StmtD C (k := k) []
      (.simpleStmt (.declVar (.varDecl (.userType ⟨"Loop",[]⟩) (some .memory) "x") .none))
      [("x",.struct .memory loop)] := by
  exact .declVar rfl rfl

theorem refusal_missing : ¬ SourceRefusesNonAdmissible E := by
  intro refuses
  have admitted := refuses C rfl .body [] [("x",.struct .memory loop)]
    (.userType ⟨"Loop",[]⟩) (.struct .memory loop) .memory "x" .none rfl (typed_local .body)
  exact struct_memory_bad admitted

-- Mixed-environment certificate attempts: automate before hand steps.
def plain : Source.Decl := GraphIdentityControls.declaration "Plain"
def mixed : Source.Env := ⟨[RecursiveGraphControls.mapDecl,plain]⟩



def storageResult :=
  (RecursiveGraph.produce "mapping-guard" E .storage).get RecursiveGraphControls.mapping_storage_success






end Solidity.Lowering.V07.LocationGraphLaws
