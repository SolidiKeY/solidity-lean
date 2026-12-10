### Resolved locations in the overflow evaluator candidate

`OperationOverflowLocationRead` implements reads from the active locals,
persistent/transient storage, active memory, and calldata. Its correspondence
compares the actual `Source.readLoc` outcome and both complete reached states
for every resolved location under ordinary field correspondence. The runtime
retains pending values and distinguishes an unavailable active heap from a
Source dangling address or bounds panic. Location evaluation, mutation, and the
full evaluator correspondence are separate obligations.
