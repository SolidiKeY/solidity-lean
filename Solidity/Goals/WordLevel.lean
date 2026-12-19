import Solidity.WordLevel.Langs
import Solidity.Tools.Goal

/-!
# The word-level pipeline goal

A pilot of a word-level intermediate language between typed programs and
the EVM (`Solidity/WordLevel/`), for storage scalars and structs of
scalars.  `Evm/Sim.lean` relates a typed state directly to the machine
(storage, ledger, transaction and the locals on the stack); here two passes
split that relation:

* Pass A (`WordLevel.passA`): typed programs (`WordLevel.TStmt`) to the word
  language over `Shrink.Phys` with named word locals (`WordLevel.WStmt`).
  Types are read through layouts (`Ty.layout?`), a typed path is a location
  of the recursive view (`TPath.loc`, `Geometry.field`) and a read or write
  is `Geometry.read`/`Geometry.write` there.  Its relation `WordLevel.Rel`
  is: a typed read equals the tree read at its layout; no stack.
* Pass B (`WordLevel.passB`): the word language to `Evm/Machine.lean`'s
  code.  The Yul statement compiler and its `Artifact` are not reused: their
  semantics carries locals only (`WordLevel/PassB.lean` says why).

The goal is the composed certificate, for every layout view with the general
laws and the existing placements (`Shrink.LayoutView.Laws`, `.Geometric`),
every parameter set and every contract of the fragment
(`WordLevel.Frag`).  The view and the passes are explicit records
(`Shrink.Geometry`, `Roadmap.Pass`); no typeclass.
-/

namespace Solidity.Goals

open Solidity.Goal

/-- The composed certificate of Pass A and Pass B on the storage-scalar and
struct pilot: Pass B is defined on every output of Pass A, and the composed
pass has a `Roadmap.Cert`. -/
@[goal Solidity.WordLevel.pipeline_correct "ab11-word-level-ir-pilot"]
def wordLevelPipeline : Prop :=
  ∀ (V : Shrink.LayoutView), V.Laws → V.Geometric →
    ∀ (P : Shrink.Params) (C : Contract), WordLevel.Frag C →
      ∃ closed : ∀ p h, (WordLevel.passB V.geometry P C).Dom
          ((WordLevel.passA V.geometry P C).run p h),
        Nonempty (Roadmap.Cert
          ((WordLevel.passA V.geometry P C).comp (WordLevel.passB V.geometry P C) closed))

end Solidity.Goals
