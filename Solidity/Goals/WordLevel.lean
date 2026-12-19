import Solidity.WordLevel.Langs
import Solidity.Tools.Goal

/-!
# The word-level pipeline goal

A pilot of a word-level language between typed programs and the EVM
(`Solidity/WordLevel/`) for storage scalars and structs of scalars, splitting
`Evm/Sim.lean`'s direct typed-state-to-machine relation into two passes.
Pass A (`WordLevel.passA`) takes the pilot's own typed programs
(`WordLevel.TStmt`, not yet linked to `Semantics/Run.lean`) to words over
`Shrink.Phys` with named locals: a typed path is a location of the recursive
view and a read or write is `Geometry.read`/`write` there; its relation
`WordLevel.Rel` is that a typed read equals the tree read at its layout, with
no stack.  Pass B (`WordLevel.passB`) takes words to `Evm/Machine.lean` code;
`WordLevel/PassB.lean` says why the Yul `Artifact` is not reused.

Every layer observes the state variables' trees (the EVM one through
`WordLevel.physOf`, root slots only: writes to other slots, memory or
balances are not observed).  Every primitive takes a full slot, as in
`Evm/Layout.lean`, not solc's packing.  The view is any with the existing
placements (`LayoutView.Geometric`); views and passes are explicit records.
-/

namespace Solidity.Goals

open Solidity.Goal

/-- The certificates of Pass A and Pass B on the storage-scalar and struct
pilot, and of their composition: Pass B is defined on every output of Pass A,
and the composed pass has a `Roadmap.Cert`. -/
@[goal Solidity.WordLevel.pipeline_correct "ab11-word-level-ir-pilot"]
def wordLevelPipeline : Prop :=
  ∀ (V : Shrink.LayoutView), V.Geometric →
    ∀ (P : Shrink.Params) (C : Contract), WordLevel.Frag C →
      Nonempty (Roadmap.Cert (WordLevel.passA V.geometry P C)) ∧
      Nonempty (Roadmap.Cert (WordLevel.passB V.geometry P C)) ∧
      ∃ closed : ∀ p h, (WordLevel.passB V.geometry P C).Dom
          ((WordLevel.passA V.geometry P C).run p h),
        Nonempty (Roadmap.Cert
          ((WordLevel.passA V.geometry P C).comp (WordLevel.passB V.geometry P C) closed))

end Solidity.Goals
