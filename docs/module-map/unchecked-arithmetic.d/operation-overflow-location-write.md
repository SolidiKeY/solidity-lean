### Writes to resolved locations

`OperationOverflowLocationWrite` dispatches staged writes to typed locals,
scalar and recursive storage stores, and the active memory heap. It preserves
pending local and aggregate values and compares actual `Source.writeLoc`
outcomes, including errors and reached effective storage and heap. A separate
local law preserves the relation at every local index. Calldata writes retain
the original read-only error. Location evaluation and deletion remain separate.
