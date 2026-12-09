import Solidity.Tools.U01Telemetry
open Lean Elab Command
elab "u01_control" : command => liftCoreM do
  let n ← Solidity.U01Telemetry.withPhase "prepare" do pure (17 : Nat)
  unless n == 17 do throwError "changed return value"
  Solidity.U01Telemetry.withPhase "walk" do
    Solidity.U01Telemetry.withKernel <| addDecl <| .thmDecl {
      name := `u01_control_theorem, levelParams := [], type := mkConst ``True,
      value := mkConst ``True.intro }
  try
    Solidity.U01Telemetry.withPhase "close" do throwError "original-error"
    throwError "missing exception"
  catch error =>
    unless (← error.toMessageData.toString) == "original-error" do throw error
u01_control
#print axioms u01_control_theorem
#u01_telemetry_finish
