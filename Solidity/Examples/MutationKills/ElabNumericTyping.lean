import Solidity.Syntax.Splice
import Solidity.Semantics.Run

/-!
# Mutation kills: numeric types in the elaborator

The items state how `Syntax/Elab/Context.lean` and `Syntax/Elab/Values.lean` type literals,
join operand types and convert at narrow widths, with the markers, the selector shift and the
power check beside them. Each fails under a one-change mutant of the definition concerned that
the modules checked in the mutation run accepted (protocol of
`docs/audits/direction-tools/mutation-run/`), except the controls: `8 / 2`, and
`encodeCallArg` at `int16` and at `2^160 - 1`.

Where a docstring speaks of solc, it gives what the type checker of solc 0.8.38, the pinned
compiler, accepts or refuses; values are the model's, and no item was executed there. Five
items pin the model where that compiler refuses the program, and say so: `signedBranch`,
`addressCut`, `encodeCallArg` at `int16` and at a decimal `address`, `literalRemainder`; so
does the mixed-sign half of `mobileTy_bounds`.
-/

namespace Solidity.Examples.MutationKills.ElabNumericTyping

open Solidity

def Shop : Contract := contract!{
  uint8[] small; uint16[] wide; }

/-- How a program ends from `Shop`'s initial storage: `none` when it runs to its end. -/
def ending {Γ' : Ctx} (P : Prog Shop [] Γ') : Option THalt :=
  (P.run (State.ofStorage (Storage.init Shop))).halt?

/-- `uint8 a; int8 i; uint16 w; bytes4 b;` -/
abbrev locals : ECtx :=
  [("a", .val .uint 8), ("i", .val .int 8), ("w", .val .uint 16),
    ("b", .val .uint 32 [("#bytes", 4)])]

-- A mapping records the width of a narrow key type (the refusal of a wider index is not run here).
#guard (elabTyW Shop (.mapping (.named "uint8") (.named "uint"))).toOption.map (·.2) ==
  some [("{}", 8)]

/-- `-5` is a literal, as `5` is: it takes the type of what it meets. -/
theorem isLit_negative (n : Nat) : (RawExpr.unop .neg (.num n)).isLit = true := rfl

/-- `7/2 - 2` is `3/2`: a subtraction of rational constants puts both over the common
denominator. -/
theorem constRat_difference :
    (RawExpr.binop .sub (.binop .div (.num 7) (.num 2)) (.num 2)).constRat? = some (3, 2) := rfl

/-- An integer type takes no fractional constant: `7 / 2` is refused, not floored to `3`. -/
theorem foldConst_fraction :
    (RawExpr.binop .div (.num 7) (.num 2)).foldConst =
      .error "a non-integral rational constant" := rfl

/-- `2^256` converts to no `uint256`: a literal out of the type's range is a compile
error, never wrapped. -/
theorem litAt_uint_overflow (Γ : NCtx) (e : Simple Shop Γ.ctx .uint) :
    litAt Shop Γ .uint ((2 ^ 256 : Nat) : Int) ≠ .ok e := by
  have h : PrimTy.uint.inRange ((2 ^ 256 : Nat) : Int) = false := by decide +kernel
  unfold litAt
  split
  · next h' => rw [h] at h'; cases h'
  · intro k; simp [PrimTy.isNumeric] at k

/-- A quotient of literals is folded only when it is exact: `-7 / 2` is no integer
constant, `-8 / 2` is `-4`. -/
theorem foldLit_quotient :
    BinOp.foldLit? .div (-7) 2 = none ∧ BinOp.foldLit? .div (-8) 2 = some (-4) := ⟨rfl, rfl⟩

/-- `c ? 1 : -1` is signed when either branch is negative. solc refuses this conditional
(the branches' types `uint8` and `int8` do not match); the model accepts it as an `int`. -/
def signedBranch := sol[Shop]{
  bool c = true; int x = c ? 1 : -1; int y = c ? -1 : 1; assert(x > y); }

theorem signedBranch_ends : ending signedBranch = none := by decide +kernel

/-- `address(x)` keeps the low 160 bits: `2^160 + 5` becomes `address(5)`. (solc wants the
cut written, `address(uint160(x))`; the model reads both alike.) -/
def addressCut := sol[Shop]{
  uint x = 1461501637330902918203684832716283019655932542981;
  address p = address(x); assert(p == address(5)); }

theorem addressCut_ends : ending addressCut = none := by decide +kernel

-- Checked at a type, `7 / 2` is refused too, while the exact `8 / 2` is a literal.
#guard (check Shop [] .uint (.binop .div (.num 7) (.num 2))).toOption.isNone
#guard (check Shop [] .uint (.binop .div (.num 8) (.num 2))).toOption.isSome

-- A `bytes4` component of a function type is 32 bits wide.
#guard fnCompTy? Shop "bytes4" == some (.uint, 32)

/-- error: Solidity elaboration failed: a storage copy would narrow an integer element -/
#guard_msgs in
example := sol[Shop]{ small = wide; }

/-- A literal's mobile type is the smallest that holds it, if one of at most 256 bits does: `255` a `uint8`, `256` a
`uint16`. Beside a negative one, the model takes the smallest `intN` holding both, `int8` for
`127` and `int16` for `128`; solc refuses a conditional of such a pair. -/
theorem mobileTy_bounds :
    mobileTy 255 255 = (.uint, 8) ∧ mobileTy 256 256 = (.uint, 16) ∧
      mobileTy (-128) 127 = (.int, 8) ∧ mobileTy (-1) 128 = (.int, 16) := by decide

/-- `(-2) ** w` is an `int256` power: a negative literal base is signed. -/
theorem intTyOf_negativeBase (w : String) :
    intTyOf Shop [] (.binop .pow (.unop .neg (.num 2)) (.name w)) = some (.int, 256) := rfl

-- `ripemd160` returns a `bytes20`, 160 bits wide.
#guard intTyOf Shop [] (.field (.name "b") "#ripemd160") == some (.uint, 160)

/-- error: Solidity elaboration failed: a uint16 where a uint8 is expected: write uint8(…) -/
#guard_msgs in
example := sol[Shop]{ uint8 a = 1; bool c = true; uint8 r = c ? 300 : a; }

/-- `widthIn` reads 256 bits for a literal; it reads the same for an expression of a 256-bit type. -/
theorem widthIn_literal (n : Nat) : widthIn Shop [] (.num n) = 256 := rfl

/-- A width table whose two values carry one marker at different sizes. -/
def Marked : Contract := { vars := [], widths := [("x#m", 1), ("y#m", 2)] }

/-- A conditional keeps a marker only when its branches agree on it. -/
theorem markOf_branches :
    markOf? Marked [] "#m" (.ternary (.bool true) (.name "x") (.name "y")) = none := by
  decide +kernel

-- `uint8` does not convert implicitly to `int8`.
#guard (encodeCallArg Shop locals "int8" (.name "a")).toOption.isNone
-- Nor to `int16` in solc, which refuses the argument; the model accepts it.
#guard (encodeCallArg Shop locals "int16" (.name "a")).toOption.isSome

-- An `address` literal is below `2^160`. The model takes any such number; solc takes only a
-- checksummed hex address here, and refuses a decimal number.
#guard (encodeCallArg Shop locals "address" (.num (2 ^ 160))).toOption.isNone
#guard (encodeCallArg Shop locals "address" (.num (2 ^ 160 - 1))).toOption.isSome

/-- An initializer converts implicitly: a `bytes1` at a `bytes4` is padded by three zero
bytes on the right. -/
def bytesInitializer := sol[Shop]{ bytes1 h = 0x01; bytes4 u = h; assert(u == 0x01000000); }

theorem bytesInitializer_ends : ending bytesInitializer = none := by decide +kernel

/-- error: Solidity elaboration failed: index 4 out of range of a bytes4 -/
#guard_msgs in
example := sol[Shop]{ bytes4 a = 0x01020304; bytes1 b = a[4]; }

-- The ABI mark of a `bytes12` reads back as 12.
#guard abiBytesMark? (abiBytesMark 12) == some 12

-- A signed narrow sum is a checked narrow operation, like an unsigned one.
#guard hasNarrow Shop locals (.binop .add (.name "i") (.num 1))

/-- error: Solidity elaboration failed: a uint16 where a uint8 is expected: write uint8(…) -/
#guard_msgs in
example := sol[Shop]{ uint16 w = 1; uint8 r = w; }

/-- error: Solidity elaboration failed: 128 does not fit int8 -/
#guard_msgs in
example := sol[Shop]{ int8 x = 128; }

/-- `int8(100) << 1` is `-56`: a signed shift is cut to its width and read back signed. -/
def signedShift := sol[Shop]{ int8 i = 100; int8 r = i << 1; int8 e = -56; assert(r == e); }

theorem signedShift_ends : ending signedShift = none := by decide +kernel

/-- Inside `unchecked`, `x / -1` is `-x` at the type: `100 / -1` is `-100`. -/
def uncheckedQuotient := sol[Shop]{
  int8 i = 100; int8 r; unchecked { r = i / -1; } int8 e = -100; assert(r == e); }

theorem uncheckedQuotient_ends : ending uncheckedQuotient = none := by decide +kernel

-- A `uint8` power's failure data is requested in a self-call's frame, an `int8` power's
-- is not.
#guard powerDataNeeded Shop { funs := [], selfFrame := true } locals
  (.binop .pow (.name "a") (.name "w"))
#guard !powerDataNeeded Shop { funs := [], selfFrame := true } locals
  (.binop .pow (.name "i") (.name "w"))

/-- An external function value holds its 4-byte selector below the address. -/
theorem selShift_bytes4 : selShift = 256 ^ 4 := rfl

/-- `300 % 1000` is `300`, which no `uint8` holds. solc folds the constant and refuses the
declaration; the model evaluates it and reverts, so `x` never holds `300`. -/
def literalRemainder := sol[Shop]{ uint8 x = 300 % 1000; }

theorem literalRemainder_reverts : ending literalRemainder = some .revert := by decide +kernel

/-- info: 'Solidity.Examples.MutationKills.ElabNumericTyping.isLit_negative' does not depend on any axioms -/
#guard_msgs in #print axioms isLit_negative
/-- info: 'Solidity.Examples.MutationKills.ElabNumericTyping.constRat_difference' does not depend on any axioms -/
#guard_msgs in #print axioms constRat_difference
/-- info: 'Solidity.Examples.MutationKills.ElabNumericTyping.foldConst_fraction' does not depend on any axioms -/
#guard_msgs in #print axioms foldConst_fraction
/-- info: 'Solidity.Examples.MutationKills.ElabNumericTyping.litAt_uint_overflow' depends on axioms: [propext] -/
#guard_msgs in #print axioms litAt_uint_overflow
/-- info: 'Solidity.Examples.MutationKills.ElabNumericTyping.foldLit_quotient' does not depend on any axioms -/
#guard_msgs in #print axioms foldLit_quotient
/-- info: 'Solidity.Examples.MutationKills.ElabNumericTyping.signedBranch_ends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms signedBranch_ends
/-- info: 'Solidity.Examples.MutationKills.ElabNumericTyping.addressCut_ends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms addressCut_ends
/-- info: 'Solidity.Examples.MutationKills.ElabNumericTyping.mobileTy_bounds' does not depend on any axioms -/
#guard_msgs in #print axioms mobileTy_bounds
/-- info: 'Solidity.Examples.MutationKills.ElabNumericTyping.intTyOf_negativeBase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms intTyOf_negativeBase
/-- info: 'Solidity.Examples.MutationKills.ElabNumericTyping.widthIn_literal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms widthIn_literal
/-- info: 'Solidity.Examples.MutationKills.ElabNumericTyping.markOf_branches' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms markOf_branches
/-- info: 'Solidity.Examples.MutationKills.ElabNumericTyping.bytesInitializer_ends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms bytesInitializer_ends
/-- info: 'Solidity.Examples.MutationKills.ElabNumericTyping.signedShift_ends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms signedShift_ends
/-- info: 'Solidity.Examples.MutationKills.ElabNumericTyping.uncheckedQuotient_ends' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms uncheckedQuotient_ends
/-- info: 'Solidity.Examples.MutationKills.ElabNumericTyping.selShift_bytes4' does not depend on any axioms -/
#guard_msgs in #print axioms selShift_bytes4
/-- info: 'Solidity.Examples.MutationKills.ElabNumericTyping.literalRemainder_reverts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms literalRemainder_reverts

end Solidity.Examples.MutationKills.ElabNumericTyping
