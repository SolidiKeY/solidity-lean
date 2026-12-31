import Solidity.Backend.Environment.Frames

/-!
# Mutation kills: compiled environment reads

Each theorem states a property of a definition of `Backend/Environment/Frames.lean`,
`Backend/Environment/Metadata.lean` or `Backend/Environment/Crypto.lean` that fails under
a one-change mutant of that definition, although the core modules using the definition
still checked under it (mutation run of the protocol in
`docs/audits/direction-tools/mutation-run/`). No mutant of `Backend/StructuredFlow/`
needed one: each was killed by an existing theorem or is equivalent.
-/

namespace Solidity.Examples.MutationKills.BackendFlowEnvironment

open Solidity.Backend Solidity.Backend.Environment

/-- `admittedOp` is exact: it accepts an opcode iff the environment evaluator runs it on
a one-word stack. Mutant: `admittedOp` also accepts `ORIGIN`. -/
theorem admittedOp_eq_isSome (f : Frame) (w : Environment.Word) (op : Op) :
    admittedOp op = (step f (.op op) [w]).isSome := by
  cases op <;> rfl

/-- `sliceOpSupported` is exact: it accepts an opcode iff the composed evaluator runs it
on a two-word stack. Mutant: `sliceOpSupported` also accepts `NUMBER`. -/
theorem sliceOpSupported_eq_isSome (f : Frame) (a b : Environment.Word) (m : Memory) (op : Op) :
    sliceOpSupported op = (sliceStep f (.op op) ⟨[a, b], m⟩).isSome := by
  cases op <;> rfl

/-- The declaration code of a getter pushes the getter's own selector.
Mutant: `metadataSelector` refuses getters. -/
theorem declarationCode_getter (d : SourceFunction) (s : Fin (2 ^ 32))
    (getter : d.callable = .getter s) : declarationCode d = some (selectorCode s) :=
  (declaration_correct d s (by simp only [metadataSelector, getter]) []).1

/-- The SHA-256 precompile answers the FIPS 180-4 digest of `"abc"`.
Mutant: `precompileResult` answers `.sha256` with RIPEMD-160. -/
theorem precompileResult_sha256_abc :
    precompileResult .sha256 [0x61, 0x62, 0x63] = some
      [0xba, 0x78, 0x16, 0xbf, 0x8f, 0x01, 0xcf, 0xea, 0x41, 0x41, 0x40, 0xde, 0x5d, 0xae, 0x22, 0x23,
       0xb0, 0x03, 0x61, 0xa3, 0x96, 0x17, 0x7a, 0x9c, 0xb4, 0x10, 0xff, 0x61, 0xf2, 0x00, 0x15, 0xad] := by
  decide +kernel

/-- info: 'Solidity.Examples.MutationKills.BackendFlowEnvironment.admittedOp_eq_isSome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms admittedOp_eq_isSome
/-- info: 'Solidity.Examples.MutationKills.BackendFlowEnvironment.sliceOpSupported_eq_isSome' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms sliceOpSupported_eq_isSome
/-- info: 'Solidity.Examples.MutationKills.BackendFlowEnvironment.declarationCode_getter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms declarationCode_getter
/-- info: 'Solidity.Examples.MutationKills.BackendFlowEnvironment.precompileResult_sha256_abc' depends on axioms: [propext] -/
#guard_msgs in #print axioms precompileResult_sha256_abc

end Solidity.Examples.MutationKills.BackendFlowEnvironment
