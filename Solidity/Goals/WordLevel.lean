import Solidity.WordLevel.Langs
import Solidity.Tools.Goal

/-!
# The word-level pipeline goal

A pilot of a word-level intermediate language between typed programs and
the EVM (`Solidity/WordLevel/`), for storage scalars and structs of
scalars.  `Evm/Sim.lean` relates a typed state directly to the machine
(storage, ledger, transaction and the locals on the stack); here two passes
split that relation:

* Pass A (`WordLevel.passA`): the pilot's own typed programs (`WordLevel.TStmt`,
  not yet linked to `Semantics/Run.lean`) to the word
  language over `Shrink.Phys` with named word locals (`WordLevel.WStmt`).
  Types are read through layouts (`Ty.layout?`), a typed path is a location
  of the recursive view (`TPath.loc`, `Geometry.field`) and a read or write
  is `Geometry.read`/`Geometry.write` there.  Its relation `WordLevel.Rel`
  is: a typed read equals the tree read at its layout; no stack.
* Pass B (`WordLevel.passB`): the word language to `Evm/Machine.lean`'s
  code.  The Yul statement compiler and its `Artifact` are not reused: their
  semantics carries locals only (`WordLevel/PassB.lean` says why).

The goal is a `Roadmap.Cert` of each pass and of their composition, for
every layout view with the existing placements (`Shrink.LayoutView.Geometric`;
the general `Laws` are not needed), every parameter set and every contract of
the fragment (`WordLevel.Frag`).  Each layer observes the state variables'
trees: the typed one its storage, the word and EVM ones the view's read of
the state variables' slots (the EVM one through `WordLevel.physOf`, root
slots only), so a write elsewhere (other slots, memory, balances) is not
observed.  The layout puts every primitive in a full slot and struct members
one per slot, as `Evm/Layout.lean` does; solc packs narrow members (e.g.
adjacent `bool`s), which this pilot does not model.  The view and the passes are explicit records
(`Shrink.Geometry`, `Roadmap.Pass`); no typeclass.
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
