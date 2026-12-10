### Ordinary journal rollback projection

`OperationOverflowReference.JournalRollbackProjection` shows that projecting an
actual reached journal commutes with undo. The proof uses the saved entry at its
address and preserves every other effective lookup. It extends to the original
journal suffix and the exact journal and log subtraction rules. It does not
supply the separate restoration of memory or call frames.
