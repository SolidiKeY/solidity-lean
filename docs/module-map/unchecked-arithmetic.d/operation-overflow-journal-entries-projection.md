### Ordinary journal entries

`OperationOverflowReference.JournalEntriesProjection` reads the value each undo
entry would restore from its own saved table. It preserves the exact order and
the inherited Source journal. A pending saved value prevents projection even
when a later write cleared the current cell. Effective current-state projection
and correspondence of rollback remain separate obligations.
