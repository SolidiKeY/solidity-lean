// CLI documentation, kept alongside the harness.
export const usage = `# EVM opcode differential harness

The runner compares concrete short programs executed by the Lean model and the
reference EVM loaded through \`scripts/evm-reference/replay.mjs\`. It does not edit
that loader or implement a second JavaScript model.

## Model boundary

\`Driver.lean\` executes \`Solidity.Evm.MachineV3\`, an additive versioned extension
of the existing model. Embedded \`InstrV3.base\` instructions delegate to unchanged
\`Instr.step\`; byte-addressed memory and terminal operations use additive V3
instructions. The kernel-checked \`InstrV3.base_step_preserved\` and
\`OutV3.forget_ofBase\` establish this delegation. The extension supplies byte
memory, calldata, BYTE, SIGNEXTEND and terminal observations needed for the
requested opcode families. Existing V1/V2 definitions and statements are kept
unchanged. Review of the extension and differential testing are separate checks.

The observations are the final top-first stack, 256 zero-extended memory bytes,
exact return/revert bytes and success/revert/fault status. The reference adapter
reads its final interpreter state, including on REVERT. The Lean terminal outcome
likewise retains execution-local stack and memory: these observations are not a
claim about transaction rollback state. Gas usage, allocation length, calls,
backward jumps and a full EVM bytecode decoder are outside this comparison.

The seeded generator uses short, forward, symbolically labelled jumps. Admission
checks both reachable branch paths for stack and memory bounds. A reserved
memory word distinguishes taken JUMPI, fallthrough and an incorrectly ignored
JUMP, so control-flow mistakes affect an observation. Memory windows are bounded
to 256 bytes and EXP exponents to eight. These are generator restrictions, not
changes to existing instruction semantics.

## Run

Use the repository-pinned Lean/Lake toolchain and Node. Install the reference
package dependencies using its existing lockfile if they are not installed.
Run Lean work under the repository writer lock and its resource policy.

\`\`\`sh
node --test scripts/differential-evm/*.test.mjs
EVM_LEAN_TEST=1 node --test scripts/differential-evm/*.test.mjs
node scripts/differential-evm/run.mjs --seed 1128 --count 20000 --out /absolute/path/outside-checkout
\`\`\`

The output directory must be new and outside the checkout. The campaign builds
the model, checks \`ModelChecks.lean\`, records input identities before and after
execution, and fails if they change. A host/reference failure aborts the run;
it cannot count as an agreement. The optional Lean integration test requires
\`EVM_LEAN_TEST=1\`; the campaign always runs its Lean checks.

## Findings and triage

A mismatch invokes delta debugging, preserving an admitted mismatch while
removing instructions. Minimality means deletion-1-minimal within this admitted
grammar; operands and calldata are fixed, and a different mismatch can survive
shrinking. Invalid or blocked candidates never count as reproductions.

Findings default to the external output directory. To prepare checker-readable
regressions, pass \`--findings scripts/differential-evm/findings\`; each generated
\`<hash>.json\` contains the minimized program, both observations, differing fields
and an initial \`untriaged\` label. Reproduce and classify each actual mismatch as
model wrong, reference wrong or generator invalid before accepting that finding.
Only minimized mismatch fixtures belong in this directory. An agreement-only
campaign creates no finding files; an absent findings directory is valid.

Campaign reports, coverage, timings, checksums and logs are external evidence,
not committed fixtures. Preserve the actual execution head when citing a run;
source identity across a merge does not turn it into a run at the merged head.
Differential sampling and the finite kernel checks do not prove universal
\`Solidity.Goals.differentialAgreement\`.
`;
