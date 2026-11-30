# Frontend interface trust boundaries

These boundaries distinguish structural specifications from evidence about an external
compiler execution. They document the trust required to interpret the interface fields;
the Lean declarations remain the formal contracts.

## Execution evidence

Source: [FrontendExecution](../../Solidity/Interfaces/FrontendExecution.lean).

### Execution boundary

External execution boundary, separate from structural validator correctness.
`Environment` is interpreted by the caller against an actual execution record; choosing
predicates that merely accept metadata does not authenticate a run.

### Environment

External observations: SHA-256 of the bytes actually loaded, their reported version, and
the successfully completed standard-JSON invocation and returned text. `completed`
includes all source resolution (including callbacks), with no unrecorded inputs. These
fields specify the trusted boundary; they assert no compiler semantics.

### pinnedArtifact

Independently established exact release bytes, not untrusted hash metadata.

### Faithful

Authentic execution and faithful decoding. Compiler errors are checked in JSON, since
process success alone does not imply successful compilation.

### SelectedIr

The selected IR must be the exact channel of the same compiler output.

## Structural validation

Source: [FrontendValidation](../../Solidity/Interfaces/FrontendValidation.lean).

### Structural specifications

Fixed structural postconditions, separated from external compiler execution. These are
specification propositions, not proofs or execution assumptions.

### JsonFields

Typed JSON access preserves the original field and its value.

### DecodedBytes

Accepted byte spellings: printable ASCII or the explicit supported escapes; surrogates
are not excluded.

### IrAtoms

Scalar decoding and binder admission retain exact values and freshness.

### Canonical and RationalChecks

Reduced fractions and exact cross-multiplied arithmetic, with no claim about malformed
input denominators being positive.

### SourceLiterals

Independent literal adapters preserve numeric shape, spelling and decoded value.

### ReaderRetainsChecks

Whole-reader preservation of recorded refusals and declaration identities.

### CallChecks

Metadata is tied to the supplied declaration table and, when provided, AST paths.

### YulChecks

Independent checked roots retain their distinct static/safety boundaries. Only PROVIDED
references receive forward accounting; completeness is separate.

### IrChecks

Full IR admission checks exact tokens/well-formedness; partial renaming preserves
tokens. Data lookup retains its actual bounded artifact interval.
