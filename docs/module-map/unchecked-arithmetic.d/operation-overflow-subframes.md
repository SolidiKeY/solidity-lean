### Staged lexical locals

[Subframes.lean (deleted; no longer checked)](../../../Solidity/Correctness/Lowering/Total/OperationOverflowReference/Subframes.lean)
installs the inner typed locals for a lexical subcomputation. On success it
returns the reached inner locals with the result. Both outcomes restore the
outer locals and retain the child's reached core and history. Actual capture
scope exit, invocation cleanup, and rollback use their own transitions.
