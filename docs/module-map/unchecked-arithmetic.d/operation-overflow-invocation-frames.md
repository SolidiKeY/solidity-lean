### Invocation frames

[InvocationFrames.lean (deleted; no longer checked)](../../../Solidity/Correctness/Lowering/Total/OperationOverflowReference/InvocationFrames.lean)
suspends the caller's typed locals and captures when a call installs a fresh
invocation. Explicit exit restores the actual saved caller and retains the
reached global state, history, and next invocation identifier. The bounds and
order of live invocation identifiers hold at entry and survive nested entry
and exit. Call dispatch, exit selection, and heap and resource cleanup have
their own rules.
