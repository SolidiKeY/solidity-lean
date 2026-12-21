import Solidity.Calculus.Close
import Solidity.Evm.Examples
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers
import Solidity.Tools.Inspect

/-!
# Operators: bitwise, shifts, `unchecked`

The `uint` operators solkey has no taclet for, and the wrapping arithmetic of
an `unchecked { … }` block.  None needs a rule of its own: each is a `BinOp`
(or `UnOp`) constructor, so `binopAssignment`, `binopUnfoldLeft`/`Right` and
`unopAssignment` cover it at `op := .band` and so on, and the typed
operator `BinOp.evalT` gives its meaning, solc's at `uint256`.

* `&`, `|`, `^`, `~`, `<<`, `>>` at `uint` only (`BinOp.accepts`): at `int`
  solc reads them in two's complement, which is left out.  Their precedence is
  solc's: `+ -` > `<< >>` > `&` > `^` > `|` > comparisons.  `&= |= ^= <<= >>=`
  are `x = x & e;` and so on, the target's effects captured first.
* `unchecked { … }` is not a statement: the elaborator writes its `+ - * **`
  as the wrapping `+% -% *% **%` (Zig's spelling, which the printers write
  and `sol{ … }` reads back), `x += e;` as `x = x +% e;`, `x++;` as
  `x = x +% 1;`.  A called function stays checked, as in solc.

Every obligation is proved by the strategy: `sol_symex` runs the rules,
`sol_close` the arithmetic.  The last section compiles the same operators to
`AND`/`OR`/`XOR`/`NOT`/`SHL`/`SHR`/`EXP` and runs them on the machine.
-/

namespace Solidity.Examples.Tactics.Operators


local instance : InContract := ⟨StandardExample⟩

open scoped Scoped

/-! ## Bitwise and shifts -/

/-- `12 & 10` is `8`, `12 | 10` is `14`, `12 ^ 10` is `6`. -/
theorem bitwise :
    ⊨ᶠ dl!{ ⟨ uint a = 12; uint b = 10; uint x = a & b; uint y = a | b; uint z = a ^ b; ⟩
      x == 8 && y == 14 && z == 6 } := by
  sol_symex
  sol_close

/-- `~0` is `2^256 - 1`, and `~x` of it is `0` again. -/
theorem complement :
    ⊨ᶠ dl!{ ⟨ uint a = 0; uint x = ~a; uint y = ~x; ⟩
      x == 115792089237316195423570985008687907853269984665640564039457584007913129639935 &&
      y == 0 } := by
  sol_symex
  sol_close

/-- `1 << 255` is `2^255`; one more shift wraps it to `0`, and a shift by `256`
or more is `0`; `x >> 3` divides by `8`. -/
theorem shifts :
    ⊨ᶠ dl!{ ⟨ uint a = 1; uint n = 255; uint x = a << n; uint y = x << a; uint z = a << 300;
             uint w = 100 >> 3; ⟩
      x == 57896044618658097711785492504343953926634992332820282019728792003956564819968 &&
      y == 0 && z == 0 && w == 12 } := by
  sol_symex
  sol_close

/-- solc's precedence: `1 + 2 << 3` is `(1 + 2) << 3`, `1 | 6 & 3` is
`1 | (6 & 3)`, `5 ^ 3 & 1` is `5 ^ (3 & 1)`, and `a & 1 == 0` compares
`a & 1`. -/
theorem precedence :
    ⊨ᶠ dl!{ ⟨ uint a = 1; uint b = 2; uint x = a + b << 3; uint y = a | 6 & 3;
             uint z = 5 ^ 3 & a; bool c = b & a == 0; ⟩
      x == 24 && y == 3 && z == 4 && c == true } := by
  sol_symex
  sol_close

/-- The compound forms: `x &= 6; x |= 1; x ^= 3; x <<= 2; x >>= 1;` from `13`. -/
theorem compound :
    ⊨ᶠ dl!{ ⟨ uint x = 13; x &= 6; x |= 1; x ^= 3; x <<= 2; x >>= 1; ⟩ x == 12 } := by
  sol_symex
  sol_close

/-- A compound target in storage, its index captured once: `balances[i++] |= 4;`
reads and writes `balances[0]`, and bumps `i` once. -/
theorem compoundStorage :
    ⊨ᶠ dl!{ [ uint i = 0; balances[0] = 3; balances[i++] |= 4; uint r = balances[0]; ]
      r == 7 && i == 1 } := by
  sol_symex
  sol_close

/-! ## `unchecked { … }`

The checked `x + 1` at `2^256 - 1` reverts, and has no terminating run
(`Values.overflowBox` and the diamond twin after it); inside
`unchecked` it wraps to `0`. -/

/-- `unchecked { x = x + 1; }` at `2^256 - 1` gives `0`. -/
theorem uncheckedAdd :
    ⊨ᶠ dl!{ ⟨ uint x = 115792089237316195423570985008687907853269984665640564039457584007913129639935;
             unchecked { x = x + 1; }; ⟩ x == 0 } := by
  sol_symex
  sol_close

/-- `0 - 1` wraps to `2^256 - 1`; `x++` and `x -= 2` wrap too; `2 ** 256` is `0`
and `2 ** 255 * 2` is `0`. -/
theorem uncheckedWrap :
    ⊨ᶠ dl!{ ⟨ uint x = 0; uint y; uint z = 2; uint p;
             unchecked { y = x - 1; y++; x -= 2; p = z ** 256 + z ** 255 * z; }; ⟩
      y == 0 &&
      x == 115792089237316195423570985008687907853269984665640564039457584007913129639934 &&
      p == 0 } := by
  sol_symex
  sol_close

/-- Division inside `unchecked` still reverts on a zero divisor. -/
example : ¬ (⊨ᶠ dl!{ ⟨ uint x = 1; uint y = 0; unchecked { x = x / y; }; ⟩ true }) :=
  fun h => Modality.afterRunTR_diamond_fail
    (h (State.init _)) (by decide +kernel)

/-! ## What the elaborator writes -/

/-- `unchecked` is its wrapping operators, printed as they read back. -/
example : Prog.toStr [] (sol{ uint x = 1; unchecked { x += 1; x = x * 2 - 1; x++; }; }) =
    "uint x = 1; x = x +% 1; x = (x *% 2) -% 1; x = x +% 1;" := by decide

/-- `&=` is `x = x & e;`. -/
example : Prog.toStr [] (sol{ uint x = 1; x &= ~x; x <<= 2; }) =
    "uint x = 1; x = x & ~x; x = x << 2;" := by decide

/-- `&` and `>>` at `int` in two's complement, as solc: `-3 & 6` is `4`,
`-3 & -6` is `-8`, `-4267 >> 1` is `-2134` (toward `-∞`), and a negative
shifted past its width is `-1`. -/
theorem signedBitwise :
    ⊨ᶠ dl!{ ⟨ int x = -3; int m = -6; int a = x & 6; int b = x & m; int y = -4267;
             int c = y >> 1; int d = y >> 256; ⟩
      a == 4 && b + 8 == 0 && c + 2134 == 0 && d + 1 == 0 } := by
  sol_prove

/-- `&` on a symbolic `int`, by solkey's `binaryAnd*` lemmas
(`Calculus/CloseLemmas.lean`): `x & 0` is `0`, `x & x` is `x`, and
`x & 1` is a parity, `0` or `1`. -/
theorem bitAndSymbolic :
    ⊨ᶠ dl!{ ∀ int x; ⟨ int a = x & 0; int b = x & x; int p = x & 1; ⟩
      a == 0 && b == x && p >= 0 && p < 2 } := by
  sol_prove; sol_leaf; sol_close

/-- `%` on a symbolic `int` (solkey's `smodMultiple`, `smod_geZero`): a
multiple of `7` leaves no remainder, and a remainder has the dividend's sign. -/
theorem signedRemainder :
    ⊨ᶠ dl!{ ∀ int x; [ int m = x * 7; int r = m % 7; int s = x % 5; ]
      r == 0 && (x >= 0 → s >= 0) && (x <= 0 → s <= 0) } := by
  sol_prove; sol_leaf; sol_close

/-- Signed left shift lowers through the operand's word and reads it signed. -/
theorem signedLeftShift : ⊨ᶠ dl!{ ⟨ int x = 1; x = x << 1; ⟩ x == 2 } := by
  sol_prove

-- Signed `unchecked`: the sum of the words, read signed (Examples/Tactics/SignedCasts.lean (deleted; no longer checked)).
/-- info: "int x = 1; uint se1 = uint(x); uint se2 = uint(x); int se3 = int(se2 +% se1); x = se3;" -/
#guard_msgs in #eval Prog.toStr [] (sol[TestSuite]{ int x = 1; unchecked { x = x + x; }; })

/-- error: Solidity elaboration failed: `++` or `−−` inside an expression in `unchecked` -/
#guard_msgs in #check sol{ uint i = 0; unchecked { values[i++] = 1; }; }

/-! ## On the machine

The operators compile to their opcodes with no guard (`uTail`), and the
compiler's correctness covers them (`tail_simT`). -/

open Evm.Examples in
/-- `total = 12 & 10 | 1 << 4;` stores `24`; `unchecked { total = total + 1; }`
at `2^256 - 1` stores `0`, where the checked `total += 1;` reverts. -/
theorem machine_run :
    slotAfter sol{ total = 12 & 10 | 1 << 4; } (.root 0) = some 24 ∧
    slotAfter sol{
      total = 115792089237316195423570985008687907853269984665640564039457584007913129639935;
      unchecked { total = total + 1; }; } (.root 0) = some 0 ∧
    slotAfter sol{ total = 0; total = ~total >> 255; total ^= 3; } (.root 0) = some 2 ∧
    slotAfter sol{ unchecked { total = 3 ** 2 - 10; }; } (.root 0) =
      some 115792089237316195423570985008687907853269984665640564039457584007913129639935 := by
  decide +kernel

end Solidity.Examples.Tactics.Operators
