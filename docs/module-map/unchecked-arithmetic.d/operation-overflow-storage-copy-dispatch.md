# Storage-copy data dispatch

| Module | Status |
| --- | --- |
| `Correctness/Lowering/Total/OperationOverflowStorageCopyDispatch.lean` | Relates all type branches of Source's storage-copy data operation on original states. Preserves fuel, the first failure, and both reached states. Array and struct cases consume the selected traversal correspondence. |
| `Examples/Lowering/Total/OperationOverflowStorageCopyDispatch.lean` | Checks fuel precedence for mapping refusal, a pending scalar value, staged byte payloads, and state retained on a failed field traversal. |
