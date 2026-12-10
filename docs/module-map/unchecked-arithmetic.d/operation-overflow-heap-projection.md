### Effective heap projection

`OperationOverflowReference.HeapProjection` materializes the effective heap at its
exact allocation counter. At unpatched addresses it uses the original heap. At
patched addresses it projects the visible typed object. It checks bounds even for
raw views whose counter precedes the backing counter. A visible pending object
blocks projection. Shadowed objects remain in the staged value.
