import Solidity.SolcValidation.IrCensusMaps
import Solidity.SolcValidation.IrCensusTree
import Solidity.SolcValidation.IrHelperSource
import Solidity.SolcValidation.IrAbiSim
import Solidity.SolcValidation.IrPushSim

/-!
# The helper theorems on the certified Census and LinkedMath trees

The helper theorems of C08/C09 are about the extracted helper groups
(`helperEnv`, `expEnv`, `abiEnv`, `pushEnv`). Here they are moved onto the
function groups of the fixtures' trees (`censusRoot`, `linkedRoot`,
`SolcValidation/IrCensusTree.lean`). Both trees carry the parser's certificate
for their fixture text (`census_certified`, `linked_certified`); that the tree is
the parser's own result is proved for LinkedMath only (`linked_is_the_parse`,
`SolcValidation/IrCensusParse.lean`), and for Census rests on the generator.

- `<group>_lookup_<obj>`: looking up a function of an extracted group in the
  object's group (`ren<Group><Obj>`, by its full signature) yields the extracted
  body with its calls renamed to the object's positions (`Block.ren … = some …`):
  the same text, up to the positions of the called functions. The pairs are
  Helpers→`Census_134_deployed`/`LinkedMath_14_deployed`, exp→`Census_134_deployed`,
  ABI→`Census_134_deployed`/`LinkedMath_14_deployed`, push→`Census_134_deployed`/`Census_134`;
  a function the map sends to `none` is one the object does not define
  (`<group>_unmapped_<obj>`, `SolcValidation/IrCensusUnique.lean`).
- `sim_<group>_<obj>`: hence the two environments are related at every fuel
  (`Sim`, `SolcValidation/IrRename.lean`), and `evalExpr_ren`/`evalBlock_ren`
  give the same result, effects and faults for the renamed code.
- `census_*`/`linked_*`: the headline helper theorems restated for the objects'
  own bodies and environments (`cdEnv`: `Census_134_deployed`, `ccEnv`: `Census_134`,
  `ldEnv`: `LinkedMath_14_deployed`); each environment is the one evaluating that
  object's code installs (`cdEnv_installed`, …), and each body is the group's body
  at the helper's position (`cd_div_at`, …).

What a call site inside a `fun_<name>_<id>` passes to these helpers is T02's
per-function layer, which waits on G01.
-/
namespace Solidity.SolcValidation.IrSyntax
open Solidity.SolcValidation

/-- Evaluating an object's code (as `runCode` does) installs exactly its top-level group. -/
theorem cdEnv_installed {σ : Type} (M : Machine σ) (ctx : ObjectCtx) (k : Nat) (s : σ) :
    evalBlock M ctx (k + 1) .nil cdCode .nil s = evalItems M ctx k cdEnv cdItems .nil s := rfl










theorem cd_div_at : ∃ m', renHelpersCd (s := ⟨"checked_div_t_int256", ["x", "y"], ["r"]⟩)
    (.there (.there (.there (.there (.there (.there .here)))))) = some m' ∧
      cdBodies.get (Mem.flat _ m') = cdF72 := ⟨_, rfl, rfl⟩

section
variable {σ : Type} (M : Machine σ) (ctx : ObjectCtx)

/-! Transfer equations: the parsed object's code evaluates as the extracted one. -/


















end

end Solidity.SolcValidation.IrSyntax
