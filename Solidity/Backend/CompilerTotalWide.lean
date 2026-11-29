import Solidity.Backend.CompilerTotalWideCore
import Solidity.Backend.CompilerTotalWideMemory
import Solidity.Backend.CompilerTotalWideReferenceArrays
import Solidity.Backend.CompilerTotalWideObjects
import Solidity.Backend.CompilerTotalWideConstruction
import Solidity.Backend.CompilerTotalWideMemoryLoops
import Solidity.Backend.CompilerTotalWideMemoryLoopScopes
import Solidity.Backend.CompilerTotalWideMemoryCalls
import Solidity.Backend.CompilerTotalWideMemoryCopy
import Solidity.Backend.CompilerTotalWideFixedMemory
import Solidity.Backend.CompilerTotalWideCopyConstruction

/-!
# Accepted-language boundary and composition inputs

The domains are the actual branch-recognizer preimages, not all programs for
which someone can manually construct a correctness certificate. Their union
is proved equal to public acceptance. The base remains a parameter because
allocation recognizers can reject base zero. Earlier-branch overlap is allowed;
the selected result, rather than a later candidate, determines public frame bounds.
The constructor-name pin counts supported shapes, not every operand shape or
every mixture of the listed constructors. Name resolution, uniqueness and the
36-constructor denominator are checked; the list is maintained from recognizers.

Two existing refusals are inputs to a compositional per-statement design:

* `Passes.Controls.mixed`: a core assertion followed by populated-memory
  writes/reads. `whole_program_refused` proves cascade refusal;
  `mixed_success_tail` proves the staged code preserves the full represented
  memory output for arbitrary saved operand tails.
* `Passes.LoopCallControls`: `prepare.join (wrapped.join call)` combines
  memory preparation, an enclosing scoped loop, and a memory-return call.
  `whole_recognizer_refused` proves cascade refusal. `receiving` passes the
  actual rebound alias, selected map, allocator and expanded call frame onward.

A statement selector must preserve these representation transitions and both
forward/backward pass obligations; concatenating independently correct code
is insufficient. This coverage theorem neither adds a compositional compiler
nor claims SourceSpec admission, assembled-byte correctness or external EVM tests.
The existing additive `Passes.CompilerV2` selector does not change the frozen
`Evm.Compiler.compile` endpoint characterized here.
-/

namespace Solidity.Backend
open Solidity.Evm Solidity.Goals.AcceptedCoverage CompilerTotalWide

/-- Exact coverage of all eleven recognizers and the selected numeric refusal
boundary. Static refusal does not change the public compiler's return value. -/
theorem compiler_total_wide : Solidity.Goals.compilerTotalWide := by
  constructor
  · intro family
    cases family with
    | core => exact core_total
    | memory => exact memory_total
    | referenceArrays => exact referenceArrays_total
    | objects => exact objects_total
    | construction => exact construction_total
    | memoryLoops => exact memoryLoops_total
    | memoryLoopScopes => exact memoryLoopScopes_total
    | memoryCalls => exact memoryCalls_total
    | memoryCopy => exact memoryCopy_total
    | fixedMemory => exact fixedMemory_total
    | copyConstruction => exact copyConstruction_total
  · intro C Γ Δ b P
    constructor
    · intro h
      obtain ⟨result, hr⟩ := Option.isSome_iff_exists.mp ((domain_iff b P).mp h)
      exact ⟨result, hr, static_iff result⟩
    · rintro ⟨result, hr, _⟩
      exact (domain_iff b P).mpr (Option.isSome_iff_exists.mpr ⟨result, hr⟩)

end Solidity.Backend
