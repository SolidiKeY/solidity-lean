# Length-prefixed storage bytes and strings

| Module | Status |
| --- | --- |
| `Correctness/Lowering/Total/OperationOverflowByteStringCopy.lean` | Composes the effective typed length read with the byte traversal. On original Source states it matches both `loadMem` branches, with the same fuel, result, failure and complete state. Unprojectable staged lengths remain a separate observation. |
| `Examples/Lowering/Total/OperationOverflowByteStringCopy.lean` | Checks a staged length update, an empty string, type-error precedence, and a pending length outside its declared type. |
