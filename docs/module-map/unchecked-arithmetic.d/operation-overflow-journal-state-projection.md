### Effective ordinary journal state

`OperationOverflowReference.JournalStateProjection` materializes all current
effective accounts and transient stores together with the addressed saved undo
entries. Its exact relation includes every address and the inherited journal.
A visible pending account value prevents projection. Correspondence with the
staged rollback steps uses the separate reached-journal footprint laws.
