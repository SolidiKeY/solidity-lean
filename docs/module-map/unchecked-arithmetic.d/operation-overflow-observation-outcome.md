### Raw staged observation and ordinary outcome

`OperationOverflowReference.ObservationOutcome` retains the exact outcome and
reached state. It projects matching control tags through typed locals, preserves
ordinary halt payloads, and identifies exactly finite-horizon Source timeout.
A pending out-of-range local prevents outcome projection. The whole-result
projection still requires separate proofs for effective state, even on an
ordinary revert.
