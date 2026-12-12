### Reached journal entry footprint

`OperationOverflowReference.JournalFootprint` relates an actual reached overlay
undo to a single persistent account or transient store. It identifies the exact
saved lookup, the unchanged effective cells, and the inherited journal boundary.
The invariant applies after each rollback prefix. Complete ordinary-state
projection still has to materialize the saved values without losing pending data.
