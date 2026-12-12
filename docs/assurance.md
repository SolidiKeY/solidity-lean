# Assurance boundary

Code and tests define the available checks. Run the verification commands in
[contributing.md](contributing.md#checks); the declared model assumptions are
[correctness.md](correctness.md) and [options.md](options.md).

A source proof, successful admission check, native verifier result and
executable-EVM correspondence are different results. Keep the theorem's exact
hypotheses and trust assumptions when reporting any of them. A green component
check does not discharge the full-pipeline obligations in
[coverage-plan.md](coverage-plan.md).

The program logic is a SolKey-inspired calculus, proved sound, with documented
deviations; it does not prove SolKey or its taclets sound. The soundness theorem is about the Lean rules. `taclets_partitioned` and
`storageMemoryTacletsClaimed` check a hand-written table of taclet names; no
check compares a taclet's `find`/`replacewith` text with the Lean rule.
See [solkey-migration.md](solkey-migration.md) for the pinned snapshot.
