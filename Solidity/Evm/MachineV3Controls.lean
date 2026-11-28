import Solidity.Evm.MachineV3

/-! Kernel-checked boundary controls for the additive V3 byte instructions. -/
namespace Solidity.Evm.MachineV3Controls

example : byteWordV3 (wmod 0) (wmod (2^248)) = wmod 1 := by decide +kernel
example : byteWordV3 (wmod 31) (wmod 255) = wmod 255 := by decide +kernel
example : byteWordV3 (wmod 32) wMax = wmod 0 := by decide +kernel
example : byteWordV3 wMax wMax = wmod 0 := by decide +kernel
example : signextendWordV3 (wmod 0) (wmod 127) = wmod 127 := by decide +kernel
example : signextendWordV3 (wmod 0) (wmod 128) = wmod (W - 128) := by decide +kernel
example : signextendWordV3 (wmod 1) (wmod 32768) = wmod (W - 32768) := by decide +kernel
example : signextendWordV3 (wmod 31) wH = wH := by decide +kernel
example : signextendWordV3 (wmod 32) wMax = wMax := by decide +kernel
example : signextendWordV3 wMax wMax = wMax := by decide +kernel
example : calldataReadV3 [1, 2] 1 3 = [2, 0, 0] := by decide +kernel
example : calldataReadV3 [1, 2] W 0 = [] := by decide +kernel
example : ((memoryWriteV3 Machine.init.mem 31 [1, 2]).bind fun mem =>
    memoryReadV3 mem 30 4) = some [0, 1, 2, 0] := by decide +kernel
example : ((memoryWriteV3 Machine.init.mem 0 [255, 254, 253]).bind fun mem =>
    (memoryWriteV3 mem 1 [3]).bind fun mem' => memoryReadV3 mem' 0 4) =
    some [255, 3, 253, 0] := by decide +kernel
example : (InstrV3.ret.step { base := { Machine.init with stack :=
    [.val (wmod 0), .val (wmod 0), .val (wmod 9)] } } |> fun out => match out with
    | .halt false m [] => m.base.stack == [.val (wmod 9)]
    | _ => false) = true := by decide +kernel
example : (InstrV3.revert.step { base := { Machine.init with stack :=
    [.val (wmod 0), .val (wmod 0), .val (wmod 9)] } } |> fun out => match out with
    | .halt true m [] => m.base.stack == [.val (wmod 9)]
    | _ => false) = true := by decide +kernel

end Solidity.Evm.MachineV3Controls
