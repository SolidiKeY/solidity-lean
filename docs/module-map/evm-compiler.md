<!-- Generated from docs/module-map/evm-compiler.d/ by scripts/coord-tools/fragments.sh; edit the fragments there, not this file. -->
# evm compiler module index

Canonical descriptions and source links are in the linked fragments.

| Modules | Canonical fragment | Sources |
|---|---|---|
| `Evm/{Compile,Compiler,Correct,Examples,Exp,Expr,Interpreter,Layout,Machine,Memory,MemoryAlloc,MemoryAlloc*,MemoryCallExamples,MemoryCalls,MemoryCapture,MemoryCompile,MemoryCompileExamples,MemoryCompound,MemoryDefault*,MemoryDelete,MemoryDynamicFixedDefaultExamples,MemoryExamples,MemoryExpr,MemoryExprExamples,MemoryFixedChildArrayExamples,MemoryFixedDefaultExamples,MemoryFixedDynamicDefaultExamples,MemoryGrowResult,MemoryHeap,MemoryLocals,MemoryLoop,MemoryLoopAllocExamples,MemoryLoopCompile,MemoryLoopExamples,MemoryLoopScope,MemoryLoopScope*,MemoryLoopSourceExamples,MemoryNestedFixedDefaultExamples,MemoryObject*,MemoryPathExamples,MemoryPaths,MemoryPrimitiveStructArrayDefaultExamples,MemoryRef*,MemoryScope,MemorySource,MemoryStatements,MemoryStorageCopyCompile,MemoryStruct,MemoryStruct*,Repr,Signed,Sim,SimLemmas,Stmt,StorageLemmas,TryPanicCallMetadata}` | [00-base.md](evm-compiler.d/00-base.md) | [backend-assembler.md](../feature-work/backend-assembler.md) |
| `Backend/Opcode.lean` | [00-base.md](evm-compiler.d/00-base.md) |  |
| `Backend/Jumpdest.lean` | [00-base.md](evm-compiler.d/00-base.md) |  |
| `Backend/Assembler.lean` | [00-base.md](evm-compiler.d/00-base.md) |  |
| `Backend/Control.lean` | [00-base.md](evm-compiler.d/00-base.md) |  |
| `Backend/EvmVectors.lean` | [00-base.md](evm-compiler.d/00-base.md) |  |
| `Backend/Checks.lean` | [00-base.md](evm-compiler.d/00-base.md) |  |
| `Bridge/SolidityBridge/ExternalEvm/{TryPanicOperational,TryPanicRelative,TryPanicSourcePadding,TryPanicSourceScanner}` | [00-base.md](evm-compiler.d/00-base.md) |  |
| `Backend/PrimitivePackets/Bitwise/{Selected,Source}` | [00-base.md](evm-compiler.d/00-base.md) |  |
| `Frontend/SolcJson/TryPanicCallMetadata.lean` | [00-base.md](evm-compiler.d/00-base.md) |  |
| `Goals/TotalWide.lean` | [ac-accepted-coverage.md](evm-compiler.d/ac-accepted-coverage.md) |  |
| `Examples/Goals/TotalWide.lean` | [ac-accepted-coverage.md](evm-compiler.d/ac-accepted-coverage.md) |  |
| `Backend/{CompilerTotalWide,CompilerTotalWide*}` | [ac-accepted-coverage.md](evm-compiler.d/ac-accepted-coverage.md) |  |
| `Examples/Goals/StructuralTotalWide.lean` | [ac-accepted-coverage.md](evm-compiler.d/ac-accepted-coverage.md) |  |
| `Goals/StructuralTotalWide.lean` | [ac-accepted-coverage.md](evm-compiler.d/ac-accepted-coverage.md) |  |
| `Backend/Payments/EntrySuccess.lean` | [compiler-success-witnesses.md](evm-compiler.d/compiler-success-witnesses.md) |  |
| `Evm/MachineV2.lean` | [core-p1.md](evm-compiler.d/core-p1.md) |  |
| `Evm/MachineV2Controls.lean` | [core-p1.md](evm-compiler.d/core-p1.md) |  |
| `Evm/MachineV3.lean` | [df-evm-ops.md](evm-compiler.d/df-evm-ops.md) |  |
| `Backend/InternalFlow/{RuntimeFrameP1V2CallAgreement,RuntimeFrameP1V2CallAgreementControls,RuntimeFrameP1V2FramedRevert,RuntimeFrameP1V2FramedRevertControls,RuntimeFrameP1V2Lift,RuntimeFrameP1V2ReadAtBridge,RuntimeFrameP1V2ReadAtBridgeControls,RuntimeFrameP1V2Reference*,RuntimeFrameP1V2Value*}` | [mrs-p1-v2.md](evm-compiler.d/mrs-p1-v2.md) |  |
| `Evm/{MemoryLoopHorizonObjectCheckedNested,MemoryLoopHorizonObjectCheckedReads,MemoryLoopHorizonObjectHeap*,MemoryLoopHorizonObjectLiveCells,MemoryLoopHorizonObjectLocal*,MemoryLoopHorizonObjectNested*,MemoryLoopHorizonObjectNew*,MemoryLoopHorizonObjectOld*,MemoryLoopHorizonObjectRetainedNew,MemoryLoopHorizonObjectRetainedRefs}` | [nested-memory-horizon.md](evm-compiler.d/nested-memory-horizon.md) |  |
| `Backend/PrimitivePackets/PanicBytes.lean` | [packet-panic.md](evm-compiler.d/packet-panic.md) |  |
| `Backend/Payments/CoreExact.lean` | [paid-compilation-exactness.md](evm-compiler.d/paid-compilation-exactness.md) |  |
| `Backend/Payments/CompilerExact.lean` | [paid-compilation-exactness.md](evm-compiler.d/paid-compilation-exactness.md) |  |
| `Backend/Payments/Versioned.lean` | [paid-compilation-exactness.md](evm-compiler.d/paid-compilation-exactness.md) |  |
| `Backend/Payments/VersionedControls.lean` | [paid-compilation-exactness.md](evm-compiler.d/paid-compilation-exactness.md) |  |
| `Backend/Payments/Headlines.lean` | [paid-compilation-exactness.md](evm-compiler.d/paid-compilation-exactness.md) |  |
| `Evm/Transient.lean` | [transient-storage-bank.md](evm-compiler.d/transient-storage-bank.md) |  |
| `Evm/TransientExamples.lean` | [transient-storage-bank.md](evm-compiler.d/transient-storage-bank.md) |  |
| `Evm/WideStack.lean` | [wide-stack-emission.md](evm-compiler.d/wide-stack-emission.md) |  |
| `Evm/WideStackExamples.lean` | [wide-stack-emission.md](evm-compiler.d/wide-stack-emission.md) |  |
