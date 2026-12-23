import Solidity.Taclets.NestedArrays.Derived

/-! What is derived of `taclets/NestedArrays.sol`: a function counts derived only when
`f.proved : ⊢ f.problem` uses no axiom but Lean's three (`#solkey_obligations`). -/

/--
info: 19 functions: 5 derived, 12 pending, 2 other
unsupported fixedMatrixIntoDynamicMatrix
unsupported nestedFixedCopyClearsInnerAndOuterTails
pending:
fixedMatrixStorageToMemoryIsDeep fixedMatrixMemoryToStorageIsDeep fixedMatrixSharedMemoryRowsCopyApart fixedMemoryMatrixIntoDynamicRows cubeStorageCopyIsDeep cubeRowCopyIsDeep
cubeStorageToMemoryIsDeep cubeMemoryToStorageIsDeep dynamicCubeStorageToMemoryIsDeep dynamicCubeMemoryToStorageIsDeep dynamicCubeSharedMemoryRowsCopyApart dynamicCubePushCopiesNestedElement
-/
#guard_msgs in
#solkey_obligations Solkey.Taclets.NestedArrays
