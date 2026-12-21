### Ordinary aggregate projection

[AggregateProjection.lean (deleted; no longer checked)](../../../Solidity/Correctness/Lowering/Total/OperationOverflowReference/AggregateProjection.lean)
projects staged data to its original typed form exactly when the structural
representation relation holds. Arrays preserve every indexed child, and
structs preserve their typed field list. An out-of-range staged element makes
the entire projection absent. The projection feeds the ordinary state
correspondence while raw observations retain the complete staged value.
