import Solidity.Semantics.Run
import Solidity.Syntax.Splice
import Solidity.Examples.RedTeam.Source.Run

/-!
# Narrow widths the elaborator loses, and an implicit conversion solc has not

solc 0.8.38 computes `+` at the common type of its operands
(`docs/types/operators.rst`) and `<<` at the type of its left operand
(`docs/types/value-types.rst`, "Shifts"), and truncates or range-checks the
result there. The elaborator recovers that type with `intTyOf`
(`Solidity/Syntax/Elab/Values.lean:1745`). Where it gives the wrong width, the
run below differs from the bytecode. On functions with the bodies of
`assign_shl`, `assign_add`, `fnValue_shl`, `inline_shl` and `mod_wraps`,
`scripts/test-solidity.mjs` reports `proved` (the `decode_shl` one timed out).

Every solc value below was observed with the pinned solc 0.8.38 and EthereumJS
(`scripts/differential/run.mjs`, `prepareFuzz` and `referenceFuzz`), legacy and
`viaIR`, optimizer off and on. "Panic" is `Panic(0x11)`; the typed run writes
it as `revert`.

| witness | expression at `a = b = 200` | solc | model |
|---|---|---|---|
| `assign_shl` | `(a = b) << 1` | 144 | 400 |
| `assign_add` | `(a = b) + b`, `unchecked` | 144 | 400 |
| `fnValue_shl` | `g(200) << 1`, `g` a function value | 144 | 400 |
| `decode_shl` | `abi.decode(…, (uint8)) << 1` | 144 | 400 |
| `inline_shl` | `[200, 100][i] << 1` | 144 | 400 |
| `mod_wraps` | `(a % 256) + b`, `unchecked` | 400 | 144 |
| `mod_reverts` | `(a % 256) + b` | 400 | panic |
| `power_literal` | `a * 2 ** 4` at `a = 16` | panic | 256 |
| `mixed_signs` | `c ? -100 : 1` | type error | runs |
| `source_implicit` | `int16 x = y` at `uint8 y` | type error | accepted |
-/

namespace Solidity.Examples.RedTeam.Hunt.CalculusArithmetic
open Solidity

def C : Contract := contract!{
  function f(uint8 x) internal returns (uint8) { return x; }
}

/-- How the block `P` ends from the initial state. -/
def ends {Δ : Ctx} (P : Prog C [] Δ) : Option THalt :=
  (Prog.run (State.ofStorage (Storage.init C)) P).halt?

/-! ## A width that defaults to 256

`intTyOf` answers `uint256` where it does not know the type: its last arm (an
assignment), a call that is no cast and no declared function (a function value,
`abi.decode`), an index with no recorded width (an inline array). -/

/-- An assignment has its left side's type (`TypeChecker::visit(Assignment)`,
`libsolidity/analysis/TypeChecker.cpp:1466`), so `<<` truncates to `uint8`:
solc gives 144. -/
def assignShl := sol[C]{ uint8 a = 0; uint8 b = 200; uint r = (a = b) << 1; assert(r == 400); }

theorem assign_shl : ends assignShl = none := by decide +kernel

/-- The same at a wrapping sum: solc gives 144. -/
def assignAdd := sol[C]{
  uint8 a = 0; uint8 b = 200; uint r; unchecked { r = (a = b) + b; } assert(r == 400); }

theorem assign_add : ends assignAdd = none := by decide +kernel

/-- `g` returns a `uint8`: solc gives 144. -/
def fnValueShl := sol[C]{
  function (uint8) internal returns (uint8) g = f; uint r = g(200) << 1; assert(r == 400); }

theorem fnValue_shl : ends fnValueShl = none := by decide +kernel

/-- `abi.decode` at `uint8`: solc gives 144. -/
def decodeShl := sol[C]{
  uint r = abi.decode(abi.encode(uint(200)), (uint8)) << 1; assert(r == 400); }

theorem decode_shl : ends decodeShl = none := by decide +kernel

/-- The array is a `uint8[2]` (the mobile type of its literals): solc gives 144. -/
def inlineShl := sol[C]{ uint i = 0; uint r = [200, 100][i] << 1; assert(r == 400); }

theorem inline_shl : ends inlineShl = none := by decide +kernel

/-! ## A literal wider than the other operand

A literal takes the other operand's type only where it fits it. `256` does
not fit a `uint8`, so `a % 256` is a `uint16` in solc. `joinIT` gives it
`uint8`, and `narrowWrapNode` exempts `%` from the check that refuses such a
literal under `+`, `/` and `&`. -/

/-- solc gives 400. -/
def modWraps := sol[C]{
  uint8 a = 200; uint8 b = 200; uint r; unchecked { r = (a % 256) + b; } assert(r == 144); }

theorem mod_wraps : ends modWraps = none := by decide +kernel

/-- solc gives 400 here too, with no panic. -/
def modReverts := sol[C]{ uint8 a = 200; uint8 b = 200; uint r = (a % 256) + b; }

theorem mod_reverts : ends modReverts = some .revert := by decide +kernel

/-! ## A literal power is 256 bits wide

The cause is `RedTeam/Syntax/LiteralFolding.lean`'s (`constRat?` does not fold
`**`); there the literal's own value is wrong, here the operation it meets loses
its overflow check. `contract!{ … }` only: the solc import folds the literal. -/

/-- `2 ** 4` is the constant 16, which fits a `uint8`: solc panics. -/
def powerLiteral := sol[C]{ uint8 a = 16; uint r = a * 2 ** 4; assert(r == 256); }

theorem power_literal : ends powerLiteral = none := by decide +kernel

/-! ## Types solc refuses -/

/-- solc: "True expression's type int8 does not match false expression's type
uint8." `mobileTy` joins the two at `int8`. `contract!{ … }` only: the import
starts from solc's own output. -/
def mixedSigns := sol[C]{ bool c = true; int r = c ? -100 : 1; assert(r == -100); }

theorem mixed_signs : ends mixedSigns = none := by decide +kernel

/-- solc converts no unsigned type to a signed one implicitly
(`IntegerType::isImplicitlyConvertibleTo`, `libsolidity/ast/Types.cpp:602`:
"disallowing unsigned to signed conversion of different bits"). The source
semantics does (`Solidity/Source/Types.lean:41`). -/
theorem source_implicit :
    Source.IntTy.implicit ⟨false, 8, by decide⟩ ⟨true, 16, by decide⟩ = true := by decide

/-- solc: "Type uint8 is not implicitly convertible to expected type int16." (and
it refuses `x + y` at `int16` and `uint8`). -/
def sourceText : String := "contract T {
  function t() public returns (int16) { uint8 y = 5; int16 x = y; return x + y; }
}"

/-- The checked frontend's syntax profile admits the text (it types nothing; the
run below is what shows the source semantics accepts it). -/
def inProfile (s : String) : Bool :=
  match Solidity.Frontend.Checked.parseInProfile s.toUTF8.toList with
  | .ok _ => true
  | .error _ => false

#guard inProfile sourceText
#guard Source.run .legacy sourceText "T" [⟨"t()", 0, []⟩] == some [.success [], Source.ret 10]

/-! ## The two semantics of the model disagree

On the texts of `assign_shl` and `mod_wraps` the source semantics agrees with
solc, so the elaborator is the side to repair. -/

def shlText : String := "contract T {
  function t() public returns (uint) { uint8 a = 0; uint8 b = 200; return (a = b) << 1; }
}"

def modText : String := "contract T {
  function t() public returns (uint) {
    uint8 a = 200; uint8 b = 200; unchecked { return (a % 256) + b; }
  }
}"

#guard Source.run .legacy shlText "T" [⟨"t()", 0, []⟩] == some [.success [], Source.ret 144]
#guard Source.run .legacy modText "T" [⟨"t()", 0, []⟩] == some [.success [], Source.ret 400]

/-! ## Axioms -/

/--
info: 'Solidity.Examples.RedTeam.Hunt.CalculusArithmetic.assign_shl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms assign_shl
/--
info: 'Solidity.Examples.RedTeam.Hunt.CalculusArithmetic.assign_add' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms assign_add
/--
info: 'Solidity.Examples.RedTeam.Hunt.CalculusArithmetic.fnValue_shl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms fnValue_shl
/--
info: 'Solidity.Examples.RedTeam.Hunt.CalculusArithmetic.decode_shl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms decode_shl
/--
info: 'Solidity.Examples.RedTeam.Hunt.CalculusArithmetic.inline_shl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms inline_shl
/--
info: 'Solidity.Examples.RedTeam.Hunt.CalculusArithmetic.mod_wraps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms mod_wraps
/--
info: 'Solidity.Examples.RedTeam.Hunt.CalculusArithmetic.mod_reverts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms mod_reverts
/--
info: 'Solidity.Examples.RedTeam.Hunt.CalculusArithmetic.power_literal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms power_literal
/--
info: 'Solidity.Examples.RedTeam.Hunt.CalculusArithmetic.mixed_signs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms mixed_signs
/--
info: 'Solidity.Examples.RedTeam.Hunt.CalculusArithmetic.source_implicit' does not depend on any axioms
-/
#guard_msgs in #print axioms source_implicit

end Solidity.Examples.RedTeam.Hunt.CalculusArithmetic
