### Resolved reference lengths and array locations

`OperationOverflowLocationIndex` implements and relates the staged length and
array-index operations to `Source.lengthOf` and `Source.indexLoc`. Fixed lengths
precede reference reads. Dynamic lengths use effective storage, active memory or
the calldata reference. Indexing preserves the exact bounds panic, storage path,
memory index and calldata offset on both successful and failing executions.
