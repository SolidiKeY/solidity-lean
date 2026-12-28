import Solidity.Calculus.Closers
import Solidity.Calculus.Surface
import Solidity.Examples.RedTeam.Source.Run
import Solidity.Semantics.Run
import Solidity.Syntax.Splice

/-!
# Hunt: numeric literals and constant expressions

Two elaborators give a literal its value and type: that of `sol{ … }` and `contract!{ … }`
(`Syntax/Elab`) and that of source text (`Source/Const.lean`, `Source/Infer.lean`). Each was compared with solc on
the same programs, `contract T { function f() public pure returns (T) { PRE return EXPR; } }`.

**Expected values.** Recorded runs of solc 0.8.38+commit.1835d247 (legacy and via-IR, optimizer off;
the two agree), the code run on `@ethereumjs/evm` 10.1.3 (Osaka). The rules are in the Solidity
documentation: `types/value-types.rst` ("Address Literals", "Rational and Integer Literals"),
`types/conversion.rst` ("Conversions between Literals and Elementary Types"), `types/operators.rst`.

## Findings

1. **A joined constant loses its width** (`Width`; `sol{ … }` only). solc evaluates `128 + 128` to
   the constant `256`, a `uint16`; the elaborator types it like a literal that fits the other operand.

   | witness | expression | solc | model |
   |---|---|---|---|
   | `add_reverts` | `x + (128 + 128)` at `uint8 x = 1` | 257 | revert |
   | `not_wrong` | `~(x & (128 * 2))` at `uint8 x = 200` | 65535 | 255 |
   | `neg_loses_panic` | `-(true ? 0 - 128 : 0 - 1)` | panic 0x11 | 128 |
   | `sub_accepted` | `x - (100 + 28)` at `int8 x = 2` | type error | -126 |

   `not_wrong_calculus` derives the false `r == 255`. Culprit: `Solidity/Syntax/Elab/Values.lean`,
   `intTyOf` (`joinIT none none` is `none` for an operation on two literals) and the fit check of
   `narrowWrapNode`, which reads its operands with `litVal?`, `none` on an operation. The literal
   `256` itself is refused there, wrongly too: solc accepts `x + 256` (257; refused by
   the `#guard_msgs` example in `Width`), `256 - x` and, at `int8 x`, `x + -129` (solc's outcomes
   are in `commons`). Suggested fix, not tried: apply
   `foldConst` at every node before the width pass, as `RawExpr.uncheck` does, and join a literal at
   its `mobileTy`, as the conditional does; folding alone turns the first two into refusals.
   `RedTeam/Syntax/LiteralFolding.lean` has another cause, the operators other than `+ - * /`.
2. **Two new effects of that known cause** (`Folding`; `sol{ … }` only): `uint8(2 ** 8)` is `0`, where
   solc refuses the conversion of the constant `256`; `~(x | 2 ** 3)` at `uint8 x = 3` is
   `2^256 - 12`, where solc gives `244`.
3. **The source semantics accepts constants solc refuses** (`SourceText`): a comparison of any two
   constants, though they have no common type (`5 / 2 == 2`, `-1 < 1`, `2 ** 256 > 1`); a shift of a
   variable by a constant above every integer type (`x << (2 ** 256)` and `>>`, which run to `0`); the
   conversion `E(2)` for an enum of two members (which runs to a revert); and `1 << 4096`, one bit past
   solc's limit. It refuses `0 ** -1`, which solc takes as `0`. Culprits: `Typed.compareConst`
   (`Source/ExpressionTyping.lean`), `STy.isAmount`, the enum conversion, the bound `maxBits + 1` in
   `Syn.const` and the case `r.num = 0` of `Q.pow` (`Source/Const.lean`). No program that solc accepts
   was found to get another value; besides `0 ** -1` it refuses `type(T).min` and `.max`, and a
   division or remainder of a variable by the literal `0`, which solc accepts.
4. **An address literal's checksum is not checked** (`Hexadecimal.checksum_ignored`; `sol{ … }` only).
   Cause: a literal keeps its value alone (`RawExpr.num`). Suggested fix: keep its digits.

Already recorded, not findings here: `%`, `**` and `<<` of literals at run time
(`RedTeam/Syntax/LiteralFolding.lean`), the digit count of a `bytesN` literal
(`RedTeam/Typing/BytesIntMix.lean`), and `E(5)` in `contract!{ … }` (`EnumConversions.lean`).

## The seven points

For each, a theorem on the typed run of `sol{ … }` (all values are solc's) and a table on which the
source semantics gives solc's value, revert or refusal (`#guard`: its elaborator does not reduce in
the kernel): `Rational`, `Spelling`, `Smallest`, `Unfit`, `Variable`, `Hexadecimal`, `Common`.
-/

namespace Solidity.Examples.RedTeam.Hunt.NumericLiterals
open Solidity

def C : Contract := contract!{ }

/-- How the block `P` ends from the initial state: `none` when it runs to its end, so that
every `assert` of its own that the run reaches holds. -/
def ends {Δ : Ctx} (P : Prog C [] Δ) : Option THalt :=
  (Prog.run (State.ofStorage (Storage.init C)) P).halt?

/-- The return type, the declarations, the returned expression, and solc's outcome. -/
abbrev Row := String × String × String × Option (Option Int)

/-- solc rejects the program. -/
def refused : Option (Option Int) := none
/-- The call reverts. -/
def reverts : Option (Option Int) := some none
/-- The call returns the word of `v`. -/
def word (v : Int) : Option (Option Int) := some (some v)

/-- The text parses and elaborates. -/
def elaborates (text : String) : Bool :=
  match Frontend.Checked.parse text.toUTF8.toList with
  | .error _ => false
  | .ok u => (Source.elaborate (Source.resolveUnit { pipeline := .legacy } u)).isSome

/-- What the source semantics does with the program of a row, as solc's outcome is written; the outer
`none` when neither: the run does not complete, or the deployment fails. -/
def source (decl ret pre e : String) : Option (Option (Option Nat)) :=
  let text := s!"contract T \{ {decl} function f() public pure returns ({ret}) \{ {pre} return {e}; } }"
  if !elaborates text then some none else
  match Source.run .legacy text "T" [⟨"f()", 0, []⟩] with
  | some [.success _, .success b] => some (some (some (b.foldl (fun n x => 256 * n + x.toNat) 0)))
  | some [.success _, .revert _] => some (some none)
  | _ => none

def agrees : Row → Bool
  | (ret, pre, e, o) => source "" ret pre e == some (o.map (·.map fun v => (v % 2 ^ 256).toNat))

/-! ## Finding 1 -/

namespace Width

/-- solc: `r` is 257. -/
theorem add_reverts : ends (sol[C]{ uint8 x = 1; uint r = x + (128 + 128); }) = some .revert := by
  decide +kernel

/-- solc: `r` is 65535. -/
theorem not_wrong :
    ends (sol[C]{ uint8 x = 200; uint r = ~(x & (128 * 2)); assert(r == 255); }) = none := by
  decide +kernel

/-- solc: the negation of the `int8` `-128` panics. -/
theorem neg_loses_panic :
    ends (sol[C]{ int r = -(true ? 0 - 128 : 0 - 1); assert(r == 128); }) = none := by
  decide +kernel

/-- solc: "Built-in binary operator - cannot be applied to types int8 and int_const 128." -/
theorem sub_accepted :
    ends (sol[C]{ int8 x = 2; int r = x - (100 + 28); assert(r == -126); }) = none := by
  decide +kernel

local instance : InContract := ⟨C⟩
open scoped Scoped in
/-- The calculus derives the wrong value too. -/
theorem not_wrong_calculus :
    ⊢ dl!{ ⟨ uint8 x = 200; uint r = ~(x & (128 * 2)); ⟩ r == 255 } := by sol_prove

/-- error: Solidity elaboration failed: 256 does not fit uint8 -/
#guard_msgs in -- solc accepts it: `r` is 257
example := sol[C]{ uint8 x = 1; uint r = x + 256; }

/-- The source semantics gives solc's outcome on the four. -/
def rows : List Row := [
  ("uint", "uint8 x = 1;", "x + (128 + 128)", word 257),
  ("uint", "uint8 x = 200;", "~(x & (128 * 2))", word 65535),
  ("int", "", "-(true ? 0 - 128 : 0 - 1)", reverts),
  ("int", "int8 x = 2;", "x - (100 + 28)", refused)]

#guard rows.all agrees

end Width

/-! ## Finding 2 -/

namespace Folding

/-- solc: "Explicit type conversion not allowed from "int_const 256" to "uint8"." -/
theorem cast_truncates : ends (sol[C]{ uint8 x = uint8(2 ** 8); assert(x == 0); }) = none := by
  decide +kernel

/-- solc: `r` is 244. -/
theorem not_wide :
    ends (sol[C]{ uint8 x = 3; uint r = ~(x | 2 ** 3); assert(r == type(uint).max - 11); }) = none := by
  decide +kernel

#guard agrees ("uint", "uint8 x = 3;", "~(x | 2 ** 3)", word 244)

end Folding

/-! ## Finding 3 -/

namespace SourceText
open Solidity.Source

def num (n : Nat) : Syn .expr := .lit (.num (.dec n 0 0))

/-- solc: "Built-in binary operator == cannot be applied to types rational_const 5 / 2 and
int_const 2. …" Here it has type `bool` in every context. -/
theorem compare_typed (Γ : Source.Ctx) :
    Nonempty (Typed Γ (.equality .eq (.mulDivMod .div (num 5) (num 2)) (num 2)) .bool) :=
  ⟨.compareConst rfl (.inr rfl) rfl rfl⟩

/-- solc: "Built-in binary operator << cannot be applied to types int_const 1 and int_const 4096." -/
theorem shift_limit : (Syn.shift .shl (num 1) (num 4096)).const = some (Q.ofInt (2 ^ 4096)) := by
  decide +kernel

/-- solc takes `0 ** -1` as the constant `0`. -/
theorem zero_power : (Syn.exp (num 0) (.unaryPrefix .neg (num 1))).const = none := by
  decide +kernel

/-- solc refuses each of these programs; the last column is what the source semantics does. -/
def accepted : List (String × Row) := [
  ("", "bool", "", "5 / 2 == 2", word 0), ("", "bool", "", "-1 < 1", word 1),
  ("", "bool", "", "2 ** 256 > 1", word 1), ("", "uint", "uint x = 1;", "x << (2 ** 256)", word 0),
  ("", "uint", "uint x = 1;", "x >> (2 ** 256)", word 0),
  ("", "uint", "", "1 << 4096 >> 4096", word 1), ("enum E { A, B }", "uint", "", "uint(E(2))", reverts)]

#guard accepted.all fun (d, ret, pre, e, o) => source d ret pre e == some (o.map (·.map Int.toNat))

-- solc returns 0.
#guard source "" "uint" "" "0 ** -1" == some none

end SourceText

/-! ## 1. Constants are exact rationals -/

namespace Rational

theorem values : ends (sol[C]{
    uint a = 5 / 2 * 2; assert(a == 5);
    uint b = 1 / 3 * 3; assert(b == 1);
    uint c = 7 / 2 + 1 / 2; assert(c == 4);
    int d = -7 / 2 * 2; assert(d == -7);
    uint e = 3 / (1 / 2); assert(e == 6);
    uint8 f = 1000 / 4; assert(f == 250);
    int g = -2 ** 2; assert(g == 4);
    uint h = 2 ** 3 ** 2; assert(h == 512); }) = none := by decide +kernel

/-- error: Solidity elaboration failed: a non-integral rational constant -/
#guard_msgs in
example := sol[C]{ uint a = 5 / 2; }

/-- solc's outcomes. -/
def rationals : List Row := [
  ("uint", "", "5 / 2 * 2", word 5), ("uint", "", "5 / 2", refused),
  ("uint", "", "1 / 3 * 3", word 1), ("int", "", "-7 / 2 * 2", word (-7)),
  ("uint", "", "(2 ** 800 + 1) - 2 ** 800", word 1), ("uint", "", "5 / 2 % 2 * 2", word 1),
  ("int", "", "-5.5 % 2 * 2", word (-3)), ("int", "", "-8 % 3", word (-2)),
  ("int", "", "-7 >> 1", word (-4)), ("int", "", "-1 & 255", word 255),
  ("int", "", "-2 ** 2", word 4), ("uint", "", "2 ** 3 ** 2", word 512),
  ("uint", "", "4 ** -1 * 4", word 1), ("uint", "", "(3 / 2) ** -1 * 3", word 2),
  ("uint", "", "1 / 0", refused), ("uint", "", "2 ** (1 / 2)", refused),
  ("uint", "", "1 << (1 / 2)", refused), ("uint", "", "2 ** 5000", refused),
  ("uint", "", "1 << 4095 >> 4095", word 1)]

#guard rationals.all agrees
end Rational

/-! ## 2. Exponents, underscores, hexadecimal digits and units

`contract!{ … }` has no fraction or exponent (`1e3` and `1.5 ether` do not parse), and reads some
spellings solc's scanner refuses, such as `010`, `0b101` and `1__000`: the tokens are Lean's. -/

namespace Spelling

theorem values : ends (sol[C]{
    uint a = 1_000; assert(a == 1000);
    uint b = 0xff_ff; assert(b == 65535);
    uint c = 0x1e2; assert(c == 482);
    uint d = 1 gwei; assert(d == 1000000000);
    uint e = 1 ether / 3 * 3; assert(e == 1000000000000000000);
    uint f = 1 weeks / 7; assert(f == 86400);
    uint g = 1 days / 1 hours; assert(g == 24);
    uint h = 1 minutes + 1 seconds; assert(h == 61); }) = none := by decide +kernel

/-- Not a finding: the token is Lean's. solc: "Octal numbers not allowed." -/
theorem leading_zero : ends (sol[C]{ uint a = 010; assert(a == 10); }) = none := by decide +kernel

/-- solc's outcomes. -/
def spellings : List Row := [
  ("uint", "", "1_000", word 1000), ("uint", "", "1__000", refused),
  ("uint", "", "1000_", refused), ("uint", "", "0xff_ff", word 65535),
  ("uint", "", "0x1e2", word 482), ("uint", "", "0XFF", refused), ("uint", "", "010", refused),
  ("uint", "", "0b101", refused), ("uint", "", "1e3", word 1000),
  ("uint", "", "1e1_0", word 10000000000), ("uint", "", "2.5e1", word 25),
  ("uint", "", "1e-1 * 10", word 1), ("uint", "", ".5 * 2", word 1),
  ("uint", "", "1.5 ether", word 1500000000000000000), ("uint", "", "1e-18 ether", word 1),
  ("uint", "", "1e-19 ether", refused), ("uint", "", "1 ether / 3 * 3", word 1000000000000000000),
  ("uint", "", "1 days / 1 hours", word 24), ("uint", "", "0x10 wei", refused),
  ("uint", "", "1.1 seconds", refused)]

#guard spellings.all agrees
end Spelling

/-! ## 3. Negative literals and the smallest value of each signed type -/

namespace Smallest

/-- The source semantics converts the smallest value of a type to it, and not the next one down. -/
theorem each (t : Source.IntTy) :
    (Source.Q.ofInt t.lo).FitsInt t ∧ ¬ (Source.Q.ofInt (t.lo - 1)).FitsInt t := by
  have h : t.lo ≤ t.hi := by
    have h1 := Nat.two_pow_pos (t.bits - 1)
    have h2 := Nat.two_pow_pos t.bits
    unfold Source.IntTy.lo Source.IntTy.hi
    split <;> omega
  refine ⟨⟨Source.Q.ofInt_isInt _, ?_, ?_⟩, fun hf => ?_⟩
  · rw [Source.Q.ofInt_toInt]; exact Int.le_refl _
  · rw [Source.Q.ofInt_toInt]; exact h
  · have := hf.2.1
    rw [Source.Q.ofInt_toInt] at this
    omega

/-- The two literals at each of the 32 widths, as source text; solc agrees on the 64 programs. -/
def widths : List Row := (List.range 32).flatMap fun i =>
  let n := 8 * i + 8
  let m : Int := -2 ^ (n - 1)
  [(s!"int{n}", "", s!"{m}", word m), (s!"int{n}", "", s!"{m - 1}", refused)]

#guard widths.all agrees

theorem values : ends (sol[C]{
    int8 a = -128; int16 b = -32768; assert(b / 256 == a);
    int128 c = -170141183460469231731687303715884105728; assert(c == type(int128).min);
    int d = -57896044618658097711785492504343953926634992332820282019728792003956564819968;
    assert(d == type(int).min); assert(d < c); }) = none := by decide +kernel

/-- `-x` at the smallest value: solc panics. -/
theorem negated : ends (sol[C]{ int8 a = -128; int r = -a; }) = some .revert := by decide +kernel

/-- error: Solidity elaboration failed: -129 does not fit int8 -/
#guard_msgs in
example := sol[C]{ int8 a = -129; }

end Smallest

/-! ## 4. A literal that does not fit its target -/

namespace Unfit

/-- error: Solidity elaboration failed: 256 does not fit uint8 -/
#guard_msgs in
example := sol[C]{ uint8 a = 256; }

/-- error: Solidity elaboration failed: 128 does not fit int8 -/
#guard_msgs in
example := sol[C]{ int8 a = 128; }

theorem values : ends (sol[C]{
    uint8 a = 255 + 1 - 1; assert(a == 255);
    uint8 b = uint8(300 - 45); assert(b == 255);
    uint c = -5 + 6; assert(c == 1); }) = none := by decide +kernel

/-- solc's outcomes. -/
def fits : List Row := [
  ("int8", "", "-128", word (-128)), ("int8", "", "-129", refused), ("int8", "", "127", word 127),
  ("int8", "", "128", refused), ("int8", "", "-(-128)", refused),
  ("int", "", s!"-{2 ^ 255}", word (-2 ^ 255)),
  ("int", "", s!"-{2 ^ 255 + 1}", refused),
  ("int", "", s!"{2 ^ 255}", refused),
  ("int8", "", "int8(-128)", word (-128)), ("int8", "", "-int8(-128)", reverts),
  ("int8", "", "int8(128)", refused), ("int8", "", "-2 ** 7", word (-128)),
  ("uint8", "", "255 + 1 - 1", word 255), ("uint8", "", "256", refused),
  ("uint8", "", "-1", refused), ("uint8", "", "2 ** 8 - 1", word 255),
  ("uint8", "", "uint8(256)", refused), ("uint8", "", "uint8(2 ** 8)", refused),
  ("uint", "", "~0", refused), ("int", "", "~0", word (-1)),
  ("uint", "", "2 ** 256 - 1", word (-1)), ("uint", "", "2 ** 256", refused)]

#guard fits.all agrees
end Unfit

/-! ## 5. A literal base with a variable exponent or shift amount

The base is a `uint256`, or an `int256` when negative, whatever the exponent's width. -/

namespace Variable

theorem values : ends (sol[C]{
    uint8 x = 8; uint8 y = 3; uint z = 256;
    uint a = 2 ** x; assert(a == 256);
    uint b = 1 << x; assert(b == 256);
    uint c = 300 ** y; assert(c == 27000000);
    int d = (-2) ** y; assert(d == -8);
    int e = -1 << x; assert(e == -256);
    int f = -256 >> y; assert(f == -32);
    uint g = 1 << z; assert(g == 0);
    int h = -1 >> z; assert(h == -1);
    uint i = (5 / 2 * 2) ** y; assert(i == 125); }) = none := by decide +kernel

/-- `2 ** 256` at run time: solc panics. -/
theorem overflows : ends (sol[C]{ uint z = 256; uint r = 2 ** z; }) = some .revert := by
  decide +kernel

/-- solc's outcomes. -/
def variables : List Row := [
  ("uint", "uint8 x = 8;", "2 ** x", word 256), ("uint", "uint x = 256;", "2 ** x", reverts),
  ("uint", "uint8 x = 2;", "300 ** x", word 90000),
  ("int", "uint8 x = 3;", "(-2) ** x", word (-8)), ("int", "uint8 x = 2;", "-2 ** x", word 4),
  ("int", "uint x = 255;", "(-2) ** x", word (-2 ^ 255)),
  ("int", "uint x = 256;", "(-2) ** x", reverts), ("uint", "uint8 x = 8;", "1 << x", word 256),
  ("uint", "uint x = 256;", "1 << x", word 0), ("int", "uint8 x = 8;", "-1 << x", word (-256)),
  ("int", "uint x = 256;", "-1 >> x", word (-1)), ("int", "uint8 x = 4;", "-256 >> x", word (-16)),
  ("int", "uint x = 3;", "(~1) ** x", word (-8)),
  ("uint", "uint x = 2;", "(5 / 2 * 2) ** x", word 25),
  ("uint", "uint x = 2;", "(5 / 2) ** x", refused),
  ("uint", "uint x = 8;", "(2 ** 256) >> x", refused), ("uint", "int8 x = 2;", "2 ** x", refused),
  ("uint", "uint8 x = 8;", "uint8(2) ** x", reverts),
  ("uint", "uint8 x = 8;", "(true ? 2 : 3) ** x", reverts),
  ("uint8", "uint8 x = 2;", "2 ** x", refused)]

#guard variables.all agrees
end Variable

/-! ## 6. Hexadecimal literals that look like an address or a `bytesN` -/

namespace Hexadecimal

theorem values : ends (sol[C]{
    address a = 0x5aAeb6053F3E94C9b9A09f33669435E7Ef1BeAed;
    assert(uint160(a) == 517705355260207604495801938720638392742277016301);
    bytes4 b = 0x12345678; assert(uint32(b) == 305419896);
    bytes4 c = 0x00000012; assert(uint32(c) == 18);
    bytes2 d = 0x1234; assert(d & 0xff00 == 0x1200); assert(d[1] == 0x34); }) = none := by
  decide +kernel

/-- solc: "This looks like an address but has an invalid checksum." -/
theorem checksum_ignored : ends (sol[C]{ address a = 0x5aaeb6053f3e94c9b9a09f33669435e7ef1beaed;
    assert(uint160(a) > 0); }) = none := by decide +kernel

/-- Recorded in `RedTeam/Typing/BytesIntMix.lean`. solc refuses the seven digits: "Type int_const
19088743 is not implicitly convertible to expected type bytes4." -/
theorem digits_ignored :
    ends (sol[C]{ bytes4 b = 0x1234567; assert(uint32(b) == 19088743); }) = none := by decide +kernel

/-- solc's outcomes. -/
def hexes : List Row := [
  
  ("address", "", "0x5aAeb6053F3E94C9b9A09f33669435E7Ef1BeAed", word 517705355260207604495801938720638392742277016301),
  ("address", "", "0x5aaeb6053f3e94c9b9a09f33669435e7ef1beaed", refused),
  ("uint", "", "0x0000000000000000000000000000000000000000", refused),
  ("uint", "", "0x000000000000000000000000000000000000001", refused),
  ("uint", "", "0x00000000000000000000000000000000000001", word 1),
  ("uint", "", "0x000000000000000000000000000000000000000001", word 1),
  ("address", "", "0x0", refused), ("address", "", "address(0x1)", word 1),
  ("address", "", "address(2 ** 160)", refused),
  ("bytes4", "", "0x12345678", word (0x12345678 * 2 ^ 224)),
  ("bytes4", "", "0x1234567", refused),
  ("bytes4", "", "0x00000012", word (18 * 2 ^ 224)),
  ("bytes4", "", "0x0012", refused), ("bytes4", "", "0", word 0), ("bytes4", "", "0x00", word 0),
  ("bytes4", "", "305419896", refused), ("bytes4", "", "bytes4(1)", refused),
  ("bytes32", "", "bytes32(uint(1))", word 1),
  ("bytes2", "", "0x1234 + 0", refused),
  ("bytes2", "bytes2 b = 0x1234;", "b & 0xff00", word (0x1200 * 2 ^ 240)),
  ("bool", "bytes2 b = 0x1234;", "b == 4660", refused)]

#guard hexes.all agrees
end Hexadecimal

/-! ## 7. A literal with a narrow variable -/

namespace Common

theorem values : ends (sol[C]{
    uint8 x = 2; int8 y = -128; int16 z = 1; uint r = 0;
    r = x + 253; assert(r == 255);
    r = x * 5 / 2; assert(r == 5);
    assert(x < 1000);
    int s = z + 200; assert(s == 201);
    s = y + 127; assert(s == -1);
    r = true ? x : 300; assert(r == 2); }) = none := by decide +kernel

/-- `255` is a `uint8`: solc panics. -/
theorem narrow_sum : ends (sol[C]{ uint8 x = 1; uint r = x + 255; }) = some .revert := by
  decide +kernel

/-- `256` makes the conditional a `uint16`: solc gives 256. -/
theorem conditional :
    ends (sol[C]{ uint8 x = 255; uint r = (true ? x : 256) + 1; assert(r == 256); }) = none := by
  decide +kernel

/-- solc's outcomes. -/
def commons : List Row := [
  ("uint", "uint8 x = 1;", "x + 255", reverts), ("uint", "uint8 x = 1;", "x + 256", word 257),
  ("uint", "uint8 x = 0;", "x - 1", reverts), ("uint", "uint8 x = 0;", "x - 256", reverts),
  ("uint", "uint8 x = 1;", "256 - x", word 255),
  ("uint", "uint8 x = 200;", "~(x & 256)", word 65535),
  ("uint", "uint8 x = 1;", "x + (255 + 1)", word 257),
  ("uint", "uint8 x = 0;", "x + 255 + 1", reverts),
  ("uint", "uint8 x = 0;", "1 + 255 + x", word 256), ("uint", "uint8 x = 2;", "x * 5 / 2", word 5),
  ("uint", "uint8 x = 2;", "5 / 2 * x", refused),
  ("uint", "uint8 x = 250;", "x + (2 ** 3)", reverts), ("int", "int8 x = 1;", "x + 127", reverts),
  ("int", "int8 x = 1;", "x + 128", refused), ("int", "int8 x = 1;", "x + -129", word (-128)),
  ("int", "int8 x = -128;", "x * -1", reverts), ("bool", "int8 x = 1;", "x == 128", refused),
  ("int", "int16 x = 1;", "x + 200", word 201), ("uint", "uint8 x = 5;", "x + -1", refused),
  ("uint", "uint8 x = 255;", "(true ? x : 255) + 1", reverts),
  ("uint", "uint8 x = 255;", "(true ? x : 256) + 1", word 256),
  ("uint", "uint8 x = 0;", "[255, 1][x] + 1", reverts)]

#guard commons.all agrees
end Common

/-! ## Axioms: every theorem depends on the three standard ones at most -/

open Lean Elab Command in
run_elab do
  for target in [``Width.add_reverts, ``Width.not_wrong, ``Width.neg_loses_panic,
      ``Width.sub_accepted, ``Width.not_wrong_calculus, ``Folding.cast_truncates,
      ``Folding.not_wide, ``SourceText.compare_typed, ``SourceText.shift_limit,
      ``SourceText.zero_power, ``Rational.values, ``Spelling.values, ``Spelling.leading_zero,
      ``Smallest.each, ``Smallest.values, ``Smallest.negated, ``Unfit.values, ``Variable.values,
      ``Variable.overflows, ``Hexadecimal.values, ``Hexadecimal.checksum_ignored,
      ``Hexadecimal.digits_ignored, ``Common.values,
      ``Common.narrow_sum, ``Common.conditional] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.Examples.RedTeam.Hunt.NumericLiterals
