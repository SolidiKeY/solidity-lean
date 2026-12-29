import Solidity.Backend.Scalar.Select
import Solidity.Examples.RedTeam.Hunt.BackendCompiler
import Solidity.Examples.RedTeam.Source.Run

/-!
# Compiled arithmetic hunt

**Result.** No new difference. On the rows below, the code accepted by `Compiler.compile`, the typed run
and `Solidity.Source` end as solc's code does (for the first two up to the panic code, which their
reverts do not carry), except for one known mismatch:

* *`unchecked { s /= y; }` at the least `int` and `-1`* reverts in the typed run and in the compiled
  code: `MinByMinusOne.compound_reverts`. solc and `Solidity.Source` wrap to the least `int`. The cause
  is the elaborator, which keeps `/=` checked; it is recorded as SF2-S4 in
  `docs/audits/semantic-fidelity-tools/sf2-theorem-premises.md` and as O-1 in
  `Solidity/Examples/Lowering/Total/FullDomainCheckedness.lean`. `docs/solc-alignment.md` does not
  list it. New here is only that the compiled code inherits it. `s = x / y` wraps.

`compiler_endpoint_correct` is not refuted: it relates the compiled code to the typed run, and those
two agree on every row that both evaluate, the one above included.

**How to read a row.** Arguments, and the end of solc's code: a value or a panic code. "solc" is
0.8.38+commit.1835d247, legacy and via-IR, optimizer off, run on `@ethereumjs/evm` (Osaka), outside
Lean. `Agree` compares the compiled and the typed run with the row, in the kernel; neither revert
has data, so there the panic code is not compared. The last section compares
`Solidity.Source` on the rows of `tables`, panic codes included, by evaluation (`#guard`); the rows
`Power.powUnit` are compiled only.

1. *Checked `+`, `-`, `*`* at the limits of `uint8`, `int8`, `uint` and `int`: `Checked`.
2. *The least signed value by `-1`.* Checked `/` fails, unchecked `/` wraps: `MinByMinusOne`.
3. *Signed `%`* has the sign of the dividend, and is `0` at the least value and `-1`: `Modulo`.
4. *Shifts* by the width or more, and signed `>>`: `Shift`.
5. *`**`* at the overflow limit: `Power`. The kernel checks the typed run on `powU8`, `powI8`, `powU` and `powI`, but only one
   pair of compiled rows (`Power.checked_limit`); the other checked compiled rows are `#guard`s. The rows
   of `Power.powHuge` and `Power.powUnit`, with exponents near `2^256`, have no typed run here.
6. *Conversions* of words with bits above the target's width: `Convert`. Such bits come from a wider
   value or an operation. No row starts from a narrow variable that holds a value outside its type:
   `sol{ }` has no assembly to make one, and the typed write is `RedTeam/Typing/NarrowRootWrite`.
7. *A zero divisor* fails, in `unchecked` code too: `ZeroDivisor`.
8. *Unary minus*: `Unary`. *`addmod` and `mulmod`*: `Compiler.compile` refuses the two expressions of
   `Modular.refused`; `certificate_refused` (`Backend/Passes/StatefulModular.lean`) is the general
   statement, that no operand has a legacy certificate. The
   word code for them in `Backend/Scalar/Modular.lean`, which no accepted program reaches, agrees:
   `Modular.scalar_agrees`.

**Refused, although solc accepts them.** `addmod` and `mulmod` (by the compiler, above); `~` at a
signed type (by the typed syntax: `Unary.signed_bnot_refused`).

Not repeated: the narrow widths that the elaborator loses, as in `(a = b) << 1` and `(a % 256) + b`,
found in `Examples/RedTeam/Hunt/CalculusArithmetic.lean`.

These are runs on the stated rows, not a proof for all operands.
-/

namespace Solidity.HuntCompiledArithmetic

open Solidity.Evm Solidity.HuntBackendCompiler

/-! ## One table of rows, three runs -/

/-- How a run ends: a value, a failure with solc's panic code, or anything else. -/
inductive End where
  | ret (n : Int)
  | fail (code : Nat)
  | other
  deriving DecidableEq, Repr

/-- Arguments, and how solc's code ends on them. -/
abbrev Rows := List (List Int × End)

/-- The inputs `a8` to `y`, and the results `r` and `s`. -/
def C : Contract := contract!{
  uint8 a8; uint8 b8; int8 x8; int8 y8; int16 y16; uint a; uint b; int x; int y; uint r; int s; uint k; }

/-- `f = n;` for each input, then `r = 77; s = 77;` (so that a result `0` is a written one), then `P`; `none` when a value does not fit its variable's word. -/
def load {Δ : Ctx} (P : Prog C [] Δ) : List Name → List Int → Option (Prog C [] Δ)
  | [], [] => some (.cons (.assign (.root "r" rfl) (.val (.simple (.lit 77 rfl))))
      (.cons (.assign (.root "s" rfl) (.val (.simple (.lit 77 rfl)))) P))
  | f :: fs, n :: ns =>
    match h : C.rootType f with
    | some (.prim p) =>
      if hn : p.inRange n = true then
        (load P fs ns).map (.cons (.assign (.root f h) (.val (.simple (.lit n hn)))))
      else none
    | _ => none
  | _, _ => none

/-- The code accepted by `Compiler.compile`, run from the fresh world, and the word of `out` read
as an `int` when `out` is `s`. The machine's revert carries no data, so the code is `0`. -/
def compiled {Δ : Ctx} (out : Name) (P : Prog C [] Δ) : Option End :=
  (Compiler.compile 0 (Frag.init []) P).map fun c =>
    match run c.code world with
    | .ok m 0 => .ret (if out = "s" then sgn (m.store (rootSlot C out)) else m.store (rootSlot C out))
    | .revert => .fail 0
    | _ => .other

/-- The typed run of the same program. -/
def typed {Δ : Ctx} (out : Name) (P : Prog C [] Δ) : End :=
  match Prog.run (freshT C 0 W_pos (wmod 0)) P with
  | .ok o =>
    let .prim r := o.st.storage.get (f := "r") (T := .prim .uint) rfl
    let .prim s := o.st.storage.get (f := "s") (T := .prim .int) rfl
    .ret (if out = "s" then s.1 else r.1)
  | .error .revert => .fail 0
  | .error _ => .other

def End.eraseCode : End → End
  | .fail _ => .fail 0
  | e => e

/-- On every row the compiler accepts `P` after the inputs, and both runs end as the row says, up to
the panic code. -/
def Agree {Δ : Ctx} (out : Name) (inputs : List Name) (P : Prog C [] Δ) (rows : Rows) : Prop :=
  ∀ row ∈ rows, ∃ Q ∈ load P inputs row.1,
    compiled out Q = some row.2.eraseCode ∧ typed out Q = row.2.eraseCode

instance {Δ : Ctx} (out : Name) (inputs : List Name) (P : Prog C [] Δ) (rows : Rows) :
    Decidable (Agree out inputs P rows) :=
  inferInstanceAs (Decidable (∀ row ∈ rows, ∃ Q ∈ load P inputs row.1, _))

/-- The typed half of `Agree`. -/
def TypedEnds {Δ : Ctx} (out : Name) (inputs : List Name) (P : Prog C [] Δ) (rows : Rows) : Prop :=
  ∀ row ∈ rows, (load P inputs row.1).map (typed out) = some row.2.eraseCode

instance {Δ : Ctx} (out : Name) (inputs : List Name) (P : Prog C [] Δ) (rows : Rows) :
    Decidable (TypedEnds out inputs P rows) :=
  inferInstanceAs (Decidable (∀ row ∈ rows, _ = _))

/-- The least and largest `int`, and the largest `uint`. -/
def lo : Int := -((2 ^ 255 : Nat) : Int)
def hi : Int := ((2 ^ 255 : Nat) : Int) - 1
def top : Int := ((2 ^ 256 : Nat) : Int) - 1

/-- solc's panics: arithmetic overflow, and a zero divisor. -/
abbrev over : End := .fail 0x11
abbrev zero : End := .fail 0x12

/-! ## 1. Checked `+`, `-`, `*` at the limits -/
namespace Checked
def addU8 : Rows := [([254, 1], .ret 255), ([255, 1], over), ([128, 128], over)]
def subU8 : Rows := [([1, 1], .ret 0), ([0, 1], over), ([254, 255], over)]
def mulU8 : Rows := [([51, 5], .ret 255), ([16, 16], over), ([255, 255], over), ([0, 255], .ret 0)]
def addI8 : Rows := [([126, 1], .ret 127), ([127, 1], over), ([-127, -1], .ret (-128)), ([-128, -1], over)]
def subI8 : Rows := [([-127, 1], .ret (-128)), ([-128, 1], over), ([0, -128], over), ([-1, -128], .ret 127)]
def mulI8 : Rows := [([-64, 2], .ret (-128)), ([64, 2], over), ([-128, -1], over), ([-1, -128], over),
  ([-127, -1], .ret 127)]
def addU : Rows := [([top - 1, 1], .ret top), ([top, 1], over), ([top, top], over)]
def subU : Rows := [([top, top], .ret 0), ([0, 1], over), ([top - 1, top], over)]
def mulU : Rows := [([2 ^ 128, 2 ^ 127], .ret (2 ^ 255)), ([2 ^ 128, 2 ^ 128], over), ([top, top], over),
  ([top, 1], .ret top), ([0, top], .ret 0)]
def addI : Rows := [([hi - 1, 1], .ret hi), ([hi, 1], over), ([lo, -1], over), ([lo, hi], .ret (-1))]
def subI : Rows := [([lo + 1, 1], .ret lo), ([lo, 1], over), ([0, lo], over), ([-1, lo], .ret hi)]
def mulI : Rows := [([lo, 1], .ret lo), ([lo, -1], over), ([-1, lo], over), ([2 ^ 254, 2], over),
  ([2 ^ 254, -2], .ret lo), ([lo, lo], over), ([hi, -1], .ret (lo + 1))]

theorem narrow_unsigned :
    Agree "r" ["a8", "b8"] (sol[C]{ r = a8 + b8; }) addU8 ∧
    Agree "r" ["a8", "b8"] (sol[C]{ r = a8 - b8; }) subU8 ∧
    Agree "r" ["a8", "b8"] (sol[C]{ r = a8 * b8; }) mulU8 := by decide +kernel

theorem narrow_signed :
    Agree "s" ["x8", "y8"] (sol[C]{ s = x8 + y8; }) addI8 ∧
    Agree "s" ["x8", "y8"] (sol[C]{ s = x8 - y8; }) subI8 ∧
    Agree "s" ["x8", "y8"] (sol[C]{ s = x8 * y8; }) mulI8 := by decide +kernel

theorem word_unsigned :
    Agree "r" ["a", "b"] (sol[C]{ r = a + b; }) addU ∧
    Agree "r" ["a", "b"] (sol[C]{ r = a - b; }) subU ∧
    Agree "r" ["a", "b"] (sol[C]{ r = a * b; }) mulU := by decide +kernel

theorem word_signed :
    Agree "s" ["x", "y"] (sol[C]{ s = x + y; }) addI ∧
    Agree "s" ["x", "y"] (sol[C]{ s = x - y; }) subI ∧
    Agree "s" ["x", "y"] (sol[C]{ s = x * y; }) mulI := by decide +kernel
end Checked
/-! ## 2. The least signed value divided by `-1` -/
namespace MinByMinusOne
def divI8 : Rows := [([-128, -1], over), ([-127, -1], .ret 127), ([-128, 1], .ret (-128)), ([-7, 2], .ret (-3))]
def divI : Rows := [([lo, -1], over), ([lo + 1, -1], .ret hi), ([lo, 1], .ret lo), ([-7, 2], .ret (-3))]
def divI8W : Rows := [([-128, -1], .ret (-128)), ([-127, -1], .ret 127), ([-7, 2], .ret (-3))]
def divIW : Rows := [([lo, -1], .ret lo), ([lo + 1, -1], .ret hi), ([-7, 2], .ret (-3))]

theorem checked :
    Agree "s" ["x8", "y8"] (sol[C]{ s = x8 / y8; }) divI8 ∧
    Agree "s" ["x", "y"] (sol[C]{ s = x / y; }) divI ∧
    Agree "s" ["x", "y"] (sol[C]{ s = x; s /= y; }) divI := by decide +kernel

theorem unchecked_wraps :
    Agree "s" ["x8", "y8"] (sol[C]{ unchecked { s = x8 / y8; } }) divI8W ∧
    Agree "s" ["x", "y"] (sol[C]{ unchecked { s = x / y; } }) divIW := by decide +kernel

/-- Known mismatch (SF2-S4, O-1), here at the endpoint: the compiled code of the accepted program
reverts. solc and `Solidity.Source` give `lo` (`a /= b` in `tables`). -/
theorem compound_reverts :
    Agree "s" ["x", "y"] (sol[C]{ s = x; unchecked { s /= y; } }) [([lo, -1], over)] := by
  decide +kernel
end MinByMinusOne

/-! ## 3. Signed modulo: the sign of the dividend -/
namespace Modulo
def modI8 : Rows := [([-7, 3], .ret (-1)), ([7, -3], .ret 1), ([-7, -3], .ret (-1)), ([-128, -1], .ret 0),
  ([-128, 127], .ret (-1)), ([127, -128], .ret 127)]
def modI : Rows := [([-7, 3], .ret (-1)), ([7, -3], .ret 1), ([lo, -1], .ret 0), ([lo, hi], .ret (-1)),
  ([hi, lo], .ret hi), ([lo, lo], .ret 0)]

theorem remainder :
    Agree "s" ["x8", "y8"] (sol[C]{ s = x8 % y8; }) modI8 ∧
    Agree "s" ["x", "y"] (sol[C]{ s = x % y; }) modI ∧
    Agree "s" ["x8", "y8"] (sol[C]{ unchecked { s = x8 % y8; } }) modI8 ∧
    Agree "s" ["x", "y"] (sol[C]{ unchecked { s = x % y; } }) modI := by decide +kernel
end Modulo

/-! ## 4. Shifts by the width or more, and signed right shift -/
namespace Shift
def shlU8 : Rows := [([255, 1], .ret 254), ([255, 7], .ret 128), ([255, 8], .ret 0), ([1, 256], .ret 0),
  ([1, top], .ret 0)]
def shrU8 : Rows := [([255, 7], .ret 1), ([255, 8], .ret 0), ([255, 256], .ret 0), ([255, top], .ret 0)]
def shlU : Rows := [([top, 255], .ret (2 ^ 255)), ([top, 256], .ret 0), ([1, 2 ^ 255], .ret 0), ([1, top], .ret 0)]
def shrU : Rows := [([top, 255], .ret 1), ([top, 256], .ret 0), ([top, 2 ^ 255], .ret 0), ([top, top], .ret 0)]
def shlI8 : Rows := [([64, 1], .ret (-128)), ([-1, 7], .ret (-128)), ([-1, 8], .ret 0), ([-1, top], .ret 0)]
/-- Rounds toward minus infinity, and fills with the sign from the width on. -/
def sarI8 : Rows := [([-7, 1], .ret (-4)), ([-128, 7], .ret (-1)), ([-128, 8], .ret (-1)), ([-128, 256], .ret (-1)),
  ([-1, top], .ret (-1)), ([127, 2 ^ 255], .ret 0)]
def shlI : Rows := [([hi, 1], .ret (-2)), ([1, 255], .ret lo), ([-1, 256], .ret 0), ([-1, 2 ^ 255], .ret 0)]
def sarI : Rows := [([-7, 1], .ret (-4)), ([lo, 255], .ret (-1)), ([lo, 256], .ret (-1)), ([lo, 2 ^ 255], .ret (-1)),
  ([-7, top], .ret (-1)), ([hi, 254], .ret 1), ([hi, 256], .ret 0), ([hi, 2 ^ 255], .ret 0)]

theorem unsigned :
    Agree "r" ["a8", "b"] (sol[C]{ r = a8 << b; }) shlU8 ∧
    Agree "r" ["a8", "b"] (sol[C]{ r = a8 >> b; }) shrU8 ∧
    Agree "r" ["a", "b"] (sol[C]{ r = a << b; }) shlU ∧
    Agree "r" ["a", "b"] (sol[C]{ r = a >> b; }) shrU := by decide +kernel

/-- `sarCode` reads a negative count as `0`. The elaborator cuts the count to `256` before it becomes
an `int`, so the counts `2^255` and `2^256 - 1` give the fill, as in solc. -/
theorem signed :
    Agree "s" ["x8", "b"] (sol[C]{ s = x8 << b; }) shlI8 ∧
    Agree "s" ["x8", "b"] (sol[C]{ s = x8 >> b; }) sarI8 ∧
    Agree "s" ["x", "b"] (sol[C]{ s = x << b; }) shlI ∧
    Agree "s" ["x", "b"] (sol[C]{ s = x >> b; }) sarI ∧
    Agree "s" ["x", "b"] (sol[C]{ s = x; s >>= b; }) sarI := by decide +kernel
end Shift

/-! ## 5. `**` at the overflow limit -/
namespace Power
def powU8 : Rows := [([2, 7], .ret 128), ([2, 8], over), ([3, 5], .ret 243), ([3, 6], over), ([0, 0], .ret 1),
  ([1, 255], .ret 1), ([0, 255], .ret 0)]
def powI8 : Rows := [([-2, 7], .ret (-128)), ([2, 7], over), ([-2, 8], over), ([-128, 1], .ret (-128)),
  ([-1, 255], .ret (-1)), ([-5, 3], .ret (-125))]
def powU : Rows := [([2, 255], .ret (2 ^ 255)), ([2, 256], over), ([top, 1], .ret top), ([top, 2], over),
  ([2 ^ 128 - 1, 2], .ret ((2 ^ 128 - 1) ^ 2)), ([2 ^ 128, 2], over), ([1, 300], .ret 1), ([0, 300], .ret 0)]
def powI : Rows := [([-2, 255], .ret lo), ([2, 254], .ret (2 ^ 254)), ([2, 255], over), ([-2, 256], over),
  ([lo, 1], .ret lo), ([lo, 2], over), ([-1, top], .ret (-1))]
/-- The typed run computes `x ^ y` as it stands: too large to evaluate there. -/
def powHuge : Rows := [([2, top], over), ([top, 2 ^ 255], over)]
/-- Compiled only: `Solidity.Source` too computes the power as it stands at the bases `0` and `1`. -/
def powUnit : Rows := [([1, top], .ret 1), ([0, top], .ret 0)]
def powU8W : Rows := [([2, 8], .ret 0), ([3, 6], .ret 217), ([255, 255], .ret 255)]
def powUW : Rows := [([2, 256], .ret 0), ([top, 2], .ret 1), ([2, 255], .ret (2 ^ 255))]
def powIW : Rows := [([2, 255], .ret lo), ([-2, 256], .ret 0), ([-3, 3], .ret (-27)), ([hi, 2], .ret 1)]

/-- The typed run on every row. -/
theorem checked_typed :
    TypedEnds "r" ["a8", "b8"] (sol[C]{ r = a8 ** b8; }) powU8 ∧
    TypedEnds "s" ["x8", "b8"] (sol[C]{ s = x8 ** b8; }) powI8 ∧
    TypedEnds "r" ["a", "b"] (sol[C]{ r = a ** b; }) powU ∧
    TypedEnds "s" ["x", "b"] (sol[C]{ s = x ** b; }) powI := by decide +kernel

/-- Both runs at the limit of `uint`. The loop is unrolled 255 times, which is slow in the kernel. -/
theorem checked_limit :
    Agree "r" ["a", "b"] (sol[C]{ r = a ** b; }) [([2, 255], .ret (2 ^ 255)), ([2, 256], over)] := by
  decide +kernel

-- Both runs on every row, by evaluation.
#guard Agree "r" ["a8", "b8"] (sol[C]{ r = a8 ** b8; }) powU8
#guard Agree "s" ["x8", "b8"] (sol[C]{ s = x8 ** b8; }) powI8
#guard Agree "r" ["a", "b"] (sol[C]{ r = a ** b; }) powU
#guard Agree "s" ["x", "b"] (sol[C]{ s = x ** b; }) powI
#guard ∀ row ∈ powHuge ++ powUnit,
  (load (sol[C]{ r = a ** b; }) ["a", "b"] row.1).bind (compiled "r") = some row.2.eraseCode

theorem unchecked_wraps :
    Agree "r" ["a8", "b8"] (sol[C]{ unchecked { r = a8 ** b8; } }) powU8W ∧
    Agree "r" ["a", "b"] (sol[C]{ unchecked { r = a ** b; } }) powUW ∧
    Agree "s" ["x", "b"] (sol[C]{ unchecked { s = x ** b; } }) powIW := by decide +kernel
end Power

/-! ## 6. Conversions of words with dirty high bits

The dirty bits are those that an operation or a wider value leaves above the target's width. -/
namespace Convert
def toU8 : Rows := [([0x1FF], .ret 255), ([256], .ret 0), ([top], .ret 255), ([2 ^ 255 + 7], .ret 7)]
def toI8 : Rows := [([0x17F], .ret 127), ([0x180], .ret (-128)), ([top], .ret (-1)), ([2 ^ 255], .ret 0)]
def cutI8 : Rows := [([128], .ret (-128)), ([-129], .ret 127), ([lo], .ret 0), ([hi], .ret (-1))]
def extend : Rows := [([-1], .ret top), ([-128], .ret (top - 127)), ([127], .ret 127)]
def viaI16 : Rows := [([-1], .ret 65535), ([-128], .ret 65408), ([127], .ret 127)]
/-- `uint8(a) + 1`: the check sees the cut value, not the word. -/
def cutThenAdd : Rows := [([0x1FE], .ret 255), ([0x1FF], over), ([0x100], .ret 1)]
def sumThenCut : Rows := [([200, 100], .ret 44), ([255, 1], .ret 0), ([100, 28], .ret (-128))]
def notThenShift : Rows := [([0], .ret 15), ([0xF0], .ret 0), ([0x0F], .ret 15)]
/-- The operands of a signed quotient cut from `int16`. -/
def cutThenDiv : Rows := [([0x180 - 0x200, -1], over), ([-129, 2], .ret 63), ([256, 1], .ret 0)]

theorem narrowing :
    Agree "r" ["a"] (sol[C]{ r = uint8(a); }) toU8 ∧
    Agree "s" ["a"] (sol[C]{ s = int8(uint8(a)); }) toI8 ∧
    Agree "s" ["x"] (sol[C]{ s = int8(x); }) cutI8 := by decide +kernel

theorem sign_extending :
    Agree "r" ["x8"] (sol[C]{ r = uint(int(x8)); }) extend ∧
    Agree "r" ["x8"] (sol[C]{ r = uint16(int16(x8)); }) viaI16 := by decide +kernel

theorem unclean_operand :
    Agree "r" ["a"] (sol[C]{ r = uint8(a) + 1; }) cutThenAdd ∧
    Agree "r" ["a8"] (sol[C]{ r = uint8(~a8) >> 4; }) notThenShift ∧
    Agree "s" ["y16", "y8"] (sol[C]{ s = int8(y16) / y8; }) cutThenDiv ∧
    Agree "s" ["a8", "b8"] (sol[C]{ unchecked { s = int8(a8 + b8); } }) sumThenCut := by
  decide +kernel
end Convert

/-! ## 7. A zero divisor fails, in `unchecked` code too -/
namespace ZeroDivisor
def unsigned : Rows := [([5, 0], zero), ([0, 0], zero)]
def signed : Rows := [([-5, 0], zero), ([0, 0], zero), ([-128, 0], zero)]

theorem checked :
    Agree "r" ["a8", "b8"] (sol[C]{ r = a8 / b8; }) unsigned ∧
    Agree "r" ["a", "b"] (sol[C]{ r = a % b; }) unsigned ∧
    Agree "s" ["x8", "y8"] (sol[C]{ s = x8 / y8; }) signed ∧
    Agree "s" ["x", "y"] (sol[C]{ s = x % y; }) signed := by decide +kernel

theorem in_unchecked :
    Agree "r" ["a", "b"] (sol[C]{ unchecked { r = a / b; } }) unsigned ∧
    Agree "r" ["a8", "b8"] (sol[C]{ unchecked { r = a8 % b8; } }) unsigned ∧
    Agree "s" ["x", "y"] (sol[C]{ unchecked { s = x / y; } }) signed ∧
    Agree "s" ["x8", "y8"] (sol[C]{ unchecked { s = x8 % y8; } }) signed ∧
    Agree "s" ["x", "y"] (sol[C]{ s = x; unchecked { s /= y; } }) signed ∧
    Agree "r" ["a", "b"] (sol[C]{ r = a; unchecked { r %= b; } }) unsigned := by decide +kernel
end ZeroDivisor

/-! ## 8. Unary minus, `addmod` and `mulmod` -/
namespace Unary
def negI8 : Rows := [([-128], over), ([-127], .ret 127), ([127], .ret (-127)), ([0], .ret 0)]
def negI : Rows := [([lo], over), ([hi], .ret (lo + 1)), ([-1], .ret 1), ([0], .ret 0)]
def negI8W : Rows := [([-128], .ret (-128)), ([127], .ret (-127))]
def negIW : Rows := [([lo], .ret lo), ([hi], .ret (lo + 1)), ([0], .ret 0)]

theorem negation :
    Agree "s" ["x8"] (sol[C]{ s = -x8; }) negI8 ∧ Agree "s" ["x"] (sol[C]{ s = -x; }) negI ∧
    Agree "s" ["x8"] (sol[C]{ unchecked { s = -x8; } }) negI8W ∧
    Agree "s" ["x"] (sol[C]{ unchecked { s = -x; } }) negIW := by decide +kernel

/-- Refused, although solc accepts it: the typed syntax has no `~` at a signed type. -/
theorem signed_bnot_refused : UnOp.accepts .bnot .int = false := rfl
end Unary

namespace Modular
open Solidity.Backend

/-- The sum and the product are not cut to 256 bits before the remainder. -/
def addM : Rows := [([top, top, 7], .ret 2), ([top, 1, top], .ret 1), ([top, top, top], .ret 0),
  ([5, 6, 0], zero), ([0, 0, 0], zero)]
def mulM : Rows := [([top, top, 7], .ret 1), ([2 ^ 128, 2 ^ 128, top], .ret 1), ([top, top, top - 1], .ret 1),
  ([5, 6, 0], zero), ([0, 0, 0], zero)]

/-- `Compiler.compile` refuses these two; the typed run has them and ends as solc's code on the rows, up
to the panic code. -/
theorem refused :
    compiled "r" (sol[C]{ r = addmod(a, b, k); }) = none ∧ compiled "r" (sol[C]{ r = mulmod(a, b, k); }) = none ∧
    TypedEnds "r" ["a", "b", "k"] (sol[C]{ r = addmod(a, b, k); }) addM ∧
    TypedEnds "r" ["a", "b", "k"] (sol[C]{ r = mulmod(a, b, k); }) mulM := by decide +kernel

/-- The word code of `Backend/Scalar/Modular.lean`, which no accepted program reaches: the guard,
then the opcode, and `Panic(0x12)`'s data on a zero modulus. -/
def scalar (op : ModOp) : List Int → End
  | [a, b, k] =>
    let c := Scalar.selectModular op
    match Scalar.guarded c.test c.body Scalar.divisionFailure [.ofInt 256 a, .ofInt 256 b, .ofInt 256 k] with
    | some (.ok [w]) => .ret w.toNat
    | some (.error d) => if d = Scalar.divisionFailure then zero else .other
    | _ => .other
  | _ => .other

theorem scalar_agrees :
    (∀ row ∈ addM, scalar .addmod row.1 = row.2) ∧ (∀ row ∈ mulM, scalar .mulmod row.1 = row.2) := by
  decide +kernel
end Modular

/-! ## The numeric machine

The runs above use symbolic slots. The same code on words, with the repository's Keccak-256. -/
namespace Words
noncomputable def wordOf {Δ : Ctx} (slot : Nat) (inputs : List Name) (args : List Int) (P : Prog C [] Δ) :
    Option (Option Nat) :=
  (load P inputs args).map fun Q => left slot (numeric 200 (compileProg 0 Q))

theorem limits :
    wordOf 10 ["x", "y"] [lo, -1] (sol[C]{ unchecked { s = x / y; } }) = some (some (2 ^ 255)) ∧
    wordOf 10 ["x", "y"] [-7, 3] (sol[C]{ s = x % y; }) = some (some (2 ^ 256 - 1)) ∧
    wordOf 10 ["x", "b"] [lo, 256] (sol[C]{ s = x >> b; }) = some (some (2 ^ 256 - 1)) ∧
    wordOf 9 ["a8", "b8"] [255, 1] (sol[C]{ unchecked { r = a8 + b8; } }) = some (some 0) := by
  decide +kernel
end Words

/-! ## `Solidity.Source` on the rows of `tables`

One function for each table. The interpreter runs by evaluation (`#guard`), not in the
kernel; it returns the panic data, so the panic codes are compared too. -/

def zeroBodies : List String := [
  "return a / b;", "return a % b;", "unchecked { return a / b; }", "unchecked { return a % b; }",
  "unchecked { a /= b; return a; }", "unchecked { a %= b; return a; }"]

/-- For each table: parameters, result type, bodies and signature of the function `f`, and the rows. -/
def tables : List (String × String × List String × String × Rows) := [
  ("uint8 a, uint8 b", "uint8", ["return a + b;"], "f(uint8,uint8)", Checked.addU8),
  ("uint8 a, uint8 b", "uint8", ["return a - b;"], "f(uint8,uint8)", Checked.subU8),
  ("uint8 a, uint8 b", "uint8", ["return a * b;"], "f(uint8,uint8)", Checked.mulU8),
  ("int8 a, int8 b", "int8", ["return a + b;"], "f(int8,int8)", Checked.addI8),
  ("int8 a, int8 b", "int8", ["return a - b;"], "f(int8,int8)", Checked.subI8),
  ("int8 a, int8 b", "int8", ["return a * b;"], "f(int8,int8)", Checked.mulI8),
  ("uint256 a, uint256 b", "uint256", ["return a + b;"], "f(uint256,uint256)", Checked.addU),
  ("uint256 a, uint256 b", "uint256", ["return a - b;"], "f(uint256,uint256)", Checked.subU),
  ("uint256 a, uint256 b", "uint256", ["return a * b;"], "f(uint256,uint256)", Checked.mulU),
  ("int256 a, int256 b", "int256", ["return a + b;"], "f(int256,int256)", Checked.addI),
  ("int256 a, int256 b", "int256", ["return a - b;"], "f(int256,int256)", Checked.subI),
  ("int256 a, int256 b", "int256", ["return a * b;"], "f(int256,int256)", Checked.mulI),
  ("int8 a, int8 b", "int8", ["return a / b;"], "f(int8,int8)", MinByMinusOne.divI8),
  ("int256 a, int256 b", "int256", ["return a / b;", "a /= b; return a;"], "f(int256,int256)", MinByMinusOne.divI),
  ("int8 a, int8 b", "int8", ["unchecked { return a / b; }"], "f(int8,int8)", MinByMinusOne.divI8W),
  ("int256 a, int256 b", "int256", ["unchecked { return a / b; }", "unchecked { a /= b; return a; }"], "f(int256,int256)", MinByMinusOne.divIW),
  ("int8 a, int8 b", "int8", ["return a % b;", "unchecked { return a % b; }"], "f(int8,int8)", Modulo.modI8),
  ("int256 a, int256 b", "int256", ["return a % b;", "unchecked { return a % b; }"], "f(int256,int256)", Modulo.modI),
  ("uint8 a, uint256 b", "uint8", ["return a << b;"], "f(uint8,uint256)", Shift.shlU8),
  ("uint8 a, uint256 b", "uint8", ["return a >> b;"], "f(uint8,uint256)", Shift.shrU8),
  ("uint256 a, uint256 b", "uint256", ["return a << b;"], "f(uint256,uint256)", Shift.shlU),
  ("uint256 a, uint256 b", "uint256", ["return a >> b;"], "f(uint256,uint256)", Shift.shrU),
  ("int8 a, uint256 b", "int8", ["return a << b;"], "f(int8,uint256)", Shift.shlI8),
  ("int8 a, uint256 b", "int8", ["return a >> b;"], "f(int8,uint256)", Shift.sarI8),
  ("int256 a, uint256 b", "int256", ["return a << b;"], "f(int256,uint256)", Shift.shlI),
  ("int256 a, uint256 b", "int256", ["return a >> b;", "a >>= b; return a;"], "f(int256,uint256)", Shift.sarI),
  ("uint8 a, uint8 b", "uint8", ["return a ** b;"], "f(uint8,uint8)", Power.powU8),
  ("int8 a, uint8 b", "int8", ["return a ** b;"], "f(int8,uint8)", Power.powI8),
  ("uint256 a, uint256 b", "uint256", ["return a ** b;"], "f(uint256,uint256)", Power.powU),
  ("uint256 a, uint256 b", "uint256", ["return a ** b;"], "f(uint256,uint256)", Power.powHuge),
  ("int256 a, uint256 b", "int256", ["return a ** b;"], "f(int256,uint256)", Power.powI),
  ("uint8 a, uint8 b", "uint8", ["unchecked { return a ** b; }"], "f(uint8,uint8)", Power.powU8W),
  ("uint256 a, uint256 b", "uint256", ["unchecked { return a ** b; }"], "f(uint256,uint256)", Power.powUW),
  ("int256 a, uint256 b", "int256", ["unchecked { return a ** b; }"], "f(int256,uint256)", Power.powIW),
  ("uint256 a", "uint256", ["return uint8(a);"], "f(uint256)", Convert.toU8),
  ("uint256 a", "int256", ["return int8(uint8(a));"], "f(uint256)", Convert.toI8),
  ("int256 a", "int256", ["return int8(a);"], "f(int256)", Convert.cutI8),
  ("int8 a", "uint256", ["return uint256(int256(a));"], "f(int8)", Convert.extend),
  ("int8 a", "uint256", ["return uint16(int16(a));"], "f(int8)", Convert.viaI16),
  ("uint256 a", "uint256", ["return uint8(a) + 1;"], "f(uint256)", Convert.cutThenAdd),
  ("uint8 a", "uint256", ["return uint8(~a) >> 4;"], "f(uint8)", Convert.notThenShift),
  ("int16 a, int8 b", "int256", ["return int8(a) / b;"], "f(int16,int8)", Convert.cutThenDiv),
  ("uint8 a, uint8 b", "int256", ["unchecked { return int8(a + b); }"], "f(uint8,uint8)", Convert.sumThenCut),
  ("int8 a", "int8", ["return -a;"], "f(int8)", Unary.negI8),
  ("int256 a", "int256", ["return -a;"], "f(int256)", Unary.negI),
  ("int8 a", "int8", ["unchecked { return -a; }"], "f(int8)", Unary.negI8W),
  ("int256 a", "int256", ["unchecked { return -a; }"], "f(int256)", Unary.negIW),
  ("uint256 a, uint256 b, uint256 k", "uint256", ["return addmod(a, b, k);"], "f(uint256,uint256,uint256)", Modular.addM),
  ("uint256 a, uint256 b, uint256 k", "uint256", ["return mulmod(a, b, k);"], "f(uint256,uint256,uint256)", Modular.mulM),
  ("uint8 a, uint8 b", "uint8", zeroBodies, "f(uint8,uint8)", ZeroDivisor.unsigned),
  ("uint256 a, uint256 b", "uint256", zeroBodies, "f(uint256,uint256)", ZeroDivisor.unsigned),
  ("int8 a, int8 b", "int8", zeroBodies, "f(int8,int8)", ZeroDivisor.signed),
  ("int256 a, int256 b", "int256", zeroBodies, "f(int256,int256)", ZeroDivisor.signed)]

/-- A returned word, read as an `int` where the row expects a negative value; the code of a `Panic`. -/
def ofOutcome (signed : Bool) : Roadmap.Outcome → End
  | .success d =>
    let n := d.foldl (fun n byte => n * 256 + byte.toNat) 0
    if d.length = 32 then .ret (if signed then sgn n else n) else .other
  | .revert d => if d.length = 36 ∧ d.take 4 = [0x4e, 0x48, 0x7b, 0x71] then
      .fail ((d.drop 4).foldl (fun n byte => n * 256 + byte.toNat) 0) else .other

/-- Whether `Solidity.Source` ends as `rows` say, panic codes included. -/
def sourceAgrees (p : Roadmap.Pipeline) (params result body sig : String) (rows : Rows) : Bool :=
  let text := "contract T { function f(" ++ params ++ ") public pure returns (" ++ result ++ ") { " ++ body ++ " } }"
  match Examples.RedTeam.Source.run p text "T" (rows.map fun row => ⟨sig, 0, row.1.map toWord⟩) with
  | some (_ :: outs) =>
    List.zipWith (fun row => ofOutcome (row.2 matches .ret (.negSucc _))) rows outs == rows.map (·.2)
  | _ => false

#guard tables.all fun (ps, ret, bodies, sig, rows) => bodies.all (sourceAgrees .legacy ps ret · sig rows)
#guard tables.all fun (ps, ret, bodies, sig, rows) => bodies.all (sourceAgrees .viaIR ps ret · sig rows)

/-! ## Axioms -/

open Lean Elab Command in
run_elab do
  let env ← getEnv
  for (name, info) in env.constants.map₂.toList do
    if info matches .thmInfo _ then
      let dependencies ← collectAxioms name
      unless dependencies.all [``propext, ``Classical.choice, ``Quot.sound].contains do
        throwError "unexpected axioms for {name}: {dependencies}"

end Solidity.HuntCompiledArithmetic
