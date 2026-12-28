import Solidity.Calculus.ProvesDerive
import Solidity.Calculus.DecideComplete
import Solidity.Calculus.SurfaceSpec
import Solidity.Calculus.Surface
import Solidity.Calculus.Closers
import Solidity.Calculus.Recursion

/-!
# Hunt: the `sol{ … }` surface syntax against the solc parser and type checker

Each original source example below was also given to solc 0.8.38 (`1835d247`, unoptimized, `viaIR` off and
on, the same text) and, where solc accepts it, run on an EVM (EthereumJS, Cancun). The model's
outcome is proved; the other outcome is in the docstring, the same in both pipelines.

Silently different, on programs solc accepts:

| Witness | Program | solc, EVM | model |
|---|---|---|---|
| `AssignWidth` | `(a = 200) << 1` at `uint8 a` | `144` | `400` |
| `Overloads` | `k(address(5))`, `k(uint)` declared first | the `address` one | the `uint` one |
| `BuiltinNames` | locals `msg`, `block`; functions `assert`, `revert`, `require` | the declared ones | the builtins |
| `LeanStrings` | `"\x80"`, a line continuation | bytes `80`; indentation kept | `c2 80`; dropped |
| `LeanComments` | `a--` at the end of a line, a division by `-b` spelt without a space | operators | Lean comments |

Accepted here, rejected by solc: `TryReceiver` (which also drops a call), `Literals`,
`Conversions`, `Declarations`. No existing theorem is refuted: the calculus and the typed run
agree about the program the elaborator built, which is not the one written.
-/

namespace Solidity.Examples.RedTeam.Hunt.SurfaceSyntax
open scoped Scoped

/-! ## An assignment used as a value loses its narrow width

solc: `a = e` has the type of `a`, so the operator around it works at `uint8`. The compound
form `(a += 100) + 100` and `(++a) * 2` are read at `uint8` here too.

Culprit: `intTyOf` (`Solidity/Syntax/Elab/Values.lean:1745`) has no arm for `RawExpr.assign`,
which falls to `(.uint, 256)`. Suggested fix: `| .assign l _ | .opAssign _ l _ => intTyOf Γ l`. -/

def AssignWidth : Contract := contract!{
  uint8 s;
  ensures \result == 400;
  function shl() public returns (uint) { uint8 a = 0; return (a = 200) << 1; }
  function bnot() public returns (uint r) { uint8 a = 0; r = ~(a = 1); }
  function wrap() public returns (uint r) { uint8 a = 0; unchecked { r = (a = 200) + 100; } }
  function add() public returns (uint r) { r = (s = 200) + 100; }
  function mul() public returns (int r) { int8 a = 0; r = (a = 100) * 2; }
}

/-- solc: `shl` returns 144, `bnot` 254, `wrap` 44; `add` and `mul` revert with `Panic(0x11)`. -/
theorem assign_width :
    (Prog.run (State.init AssignWidth) (sol[AssignWidth]{
      uint r = shl(); assert(r == 400);
      uint n = bnot(); assert(n == type(uint).max - 1);
      uint w = wrap(); assert(w == 300);
      uint p = add(); assert(p == 300);
      int m = mul(); assert(m == 200);
    })).isOk = true := by
  decide +kernel

section
local instance : InContract := ⟨AssignWidth⟩

/-- The calculus proves the clause `\result == 400` of `shl`, which returns 144 on the EVM. -/
theorem assign_width_spec : ⊢ spec!{ shl } := by sol_prove
end

/-! ## Overloads told apart by `address`, `bytesN` or an enum call the first one

solc resolves the overload by the argument's type. Here these types are `uint` with a marker
row, and a call takes the first function of its name; an overload of another arity or of a
type that is no `uint` is refused at the call.

Culprit: `(← read).funs.find? (·.1 == f)` (`Solidity/Syntax/Elab/Arms.lean:625`, `:1228`) with
no check for a repeated name in `contract!{ … }`. `SpecOverload` is the same lookup in `spec!`;
`docs/solc-alignment.md` records only overloads that differ in their returns, which solc
rejects. Suggested fix: refuse a repeated function name until calls resolve by signature. -/

def Overloads : Contract := contract!{
  enum E { A, B }
  uint t;
  function k(uint a) internal returns (uint) { return 1; }
  function k(address a) internal returns (uint) { return 2; }
  function b(uint16 a) internal returns (uint) { return 1; }
  function b(bytes2 a) internal returns (uint) { return 2; }
  function e(uint a) internal { t = 1; }
  function e(E a) internal { t = 2; }
  ensures \result == 1;
  function onAddress() public returns (uint) { return k(address(5)); }
  function onBytes() public returns (uint r) { bytes2 x = "ab"; r = b(x); }
  function onEnum() public returns (uint r) { e(E.B); r = t; }
}

/-- solc: each of the three returns 2. -/
theorem overloads :
    (Prog.run (State.init Overloads) (sol[Overloads]{
      uint x = onAddress(); assert(x == 1);
      uint y = onBytes(); assert(y == 1);
      uint z = onEnum(); assert(z == 1);
    })).isOk = true := by
  decide +kernel

section
local instance : InContract := ⟨Overloads⟩

/-- The calculus proves the clause `\result == 1` of `onAddress`, which returns 2 on the EVM. -/
theorem overloads_spec : ⊢ spec!{ onAddress } := by sol_prove
end

/-! ## Refusal for an unnamed return that would capture a declaration

`contract!` rejects the original source because the first unnamed return
would use `_ret`, the name of the parameter and a state variable. The
historical witness below spells out the original return slots to preserve
the raw model and its execution theorem. -/

/-- error: unnamed return would synthesize '_ret', which is already declared -/
#guard_msgs in
example : Contract := contract!{
  uint _ret;
  uint _ret0;
  function param(uint _ret) internal returns (uint) { if (_ret > 2) { return 1; } return 2; }
  function write() internal returns (uint) { _ret = 7; return 3; }
  function write2() internal returns (uint, uint) { _ret0 = 7; return (3, 4); }
  function f() public returns (uint r) { r = param(5); }
  function g() public returns (uint r) { uint z = write(); r = _ret * 10 + z; }
  function h() public returns (uint r) {
    (uint x, uint y) = write2(); r = _ret0 * 100 + x * 10 + y; }
}

def UnnamedReturn : Contract := contract!{
  uint _ret;
  uint _ret0;
  function param(uint _ret) internal returns (uint _ret) { if (_ret > 2) { return 1; } return 2; }
  function write() internal returns (uint _ret) { _ret = 7; return 3; }
  function write2() internal returns (uint _ret0, uint _ret1) { _ret0 = 7; return (3, 4); }
  function f() public returns (uint r) { r = param(5); }
  function g() public returns (uint r) { uint z = write(); r = _ret * 10 + z; }
  function h() public returns (uint r) {
    (uint x, uint y) = write2(); r = _ret0 * 100 + x * 10 + y; }
}

/-- solc: `f` returns 1, `g` 73, `h` 734: the state variables hold 7, not 0. -/
theorem unnamed_return :
    (Prog.run (State.init UnnamedReturn) (sol[UnnamedReturn]{
      uint x = f(); assert(x == 2);
      uint y = g(); assert(y == 3);
      uint z = h(); assert(z == 34);
    })).isOk = true := by
  decide +kernel

/-! ## Declarations named `msg`, `block`, `assert`, `require` or `revert` are passed over

solc accepts each declaration (warning 2319, "This declaration shadows a builtin symbol") and
the name then means the declaration.

Culprit: `expandIdent` (`Solidity/Syntax/Grammar.lean:451`) turns the members `msg.sender`,
`msg.value` and `block.timestamp` into the environment's before any scope is known, and the
statements `assert(…)`, `require(…)`, `revert()` (`:264`) are keywords. A local `assert` read as a
value, and a function `addmod` or `keccak256`, are the declared ones.
Suggested fix: refuse a declaration of a name the grammar reads as a builtin. -/

def BuiltinNames : Contract := contract!{
  struct Q { uint value; }
  struct T { uint timestamp; }
  uint t;
  function assert(bool a) internal { t = 9; }
  function revert() internal { t = 8; }
  function require(bool a) internal { t = 7; }
  function local_() public returns (uint r) { Q memory msg = Q(7); r = msg.value; }
  function block_() public returns (uint r) { T memory block = T(7); r = block.timestamp; }
  function read(Q memory msg) internal returns (uint) { return msg.value; }
  function param() public returns (uint r) { r = read(Q(7)); }
  function callAssert() public returns (uint r) { assert(false); r = t; }
  function callRevert() public returns (uint r) { revert(); r = t; }
  function callRequire() public returns (uint r) { require(false); r = t; }
}

/-- solc: `local_`, `block_` and `param` return 7. -/
theorem builtin_msg :
    (Prog.run (State.init BuiltinNames) (sol[BuiltinNames]{
      uint x = local_(); assert(x == 0);
      uint y = param(); assert(y == 0);
      uint z = block_(); assert(z == 0);
    })).isOk = true := by
  decide +kernel

/-- solc: `callAssert` returns 9, `callRevert` 8, `callRequire` 7. -/
theorem builtin_calls :
    (Prog.run (State.init BuiltinNames) (sol[BuiltinNames]{ uint r = callAssert(); })).halt? =
        some .panic ∧
      (Prog.run (State.init BuiltinNames) (sol[BuiltinNames]{ uint r = callRevert(); })).halt? =
        some .revert ∧
      (Prog.run (State.init BuiltinNames) (sol[BuiltinNames]{ uint r = callRequire(); })).halt? =
        some .revert := by
  decide +kernel

/-! ## String literals are Lean's

`"\x80"` is one byte in Solidity (the lexer's `scanEscapeSequence` appends the byte); Lean reads
the character U+0080, two bytes in UTF-8. A backslash at the end of a line is dropped with the
line break in Solidity; Lean drops the next line's indentation too.

Culprit: `expandExpr` (`Solidity/Syntax/Grammar.lean:630`), `t.getString.toUTF8`.
`Language.Feature.stringLiterals` asks for "Solidity literal conversions rather than host
string semantics". Suggested fix: decode the literal's source text by Solidity's escapes, as
`Solidity/Frontend/Checked/Lexer.lean` lexes them. -/

def LeanStrings : Contract := contract!{
  function len() public returns (uint r) { bytes memory b = "\x80"; r = b.length; }
  function first() public returns (uint r) { bytes memory b = "\x80"; r = uint8(b[0]); }
  function gap() public returns (uint r) { bytes memory b = "a\
    b"; r = b.length; }
}

/-- solc: `len` returns 1, `first` 128, `gap` 6. -/
theorem lean_strings :
    (Prog.run (State.init LeanStrings) (sol[LeanStrings]{
      uint x = len(); assert(x == 2);
      uint y = first(); assert(y == 194);
      uint z = gap(); assert(z == 2);
    })).isOk = true := by
  decide +kernel

/-! ## `--`, and a slash before a minus, open Lean comments

`Solidity/Syntax/Grammar.lean` says that `x--` "cannot be written in a `sol{ … }` block". It can,
when what follows on the line may be dropped: the decrement disappears without an error. The
same holds of a division by a negation.

Culprit: Lean's whitespace. Suggested fix: refuse a block whose source text holds either comment
opener outside a string (specification lines are `///`), since neither is a Solidity comment. -/

def LeanComments : Contract := contract!{
  uint n;
  function post() public returns (uint r) { uint a = 5; uint b = a--
    + 1; r = a * 10 + b; }
  function ret() internal returns (uint) { return n--
    ; }
  function state() public returns (uint r) { n = 5; uint k = ret(); r = n * 10 + k; }
  function div() public returns (int r) { int a = 6; int b = 2; r = a /-b // -/
    ; }
}

/-- solc: `post` returns 46, `state` 45, `div` -3. -/
theorem lean_comments :
    (Prog.run (State.init LeanComments) (sol[LeanComments]{
      uint x = post(); assert(x == 56);
      uint y = state(); assert(y == 55);
      int z = div(); assert(z == 6);
    })).isOk = true := by
  decide +kernel

/-! ## `try g(a).h(…)` never calls `g`

`extRecv` (`Solidity/Syntax/Grammar.lean:996`) reads the receivers `I(a)` and `address(a)`, casts, as
`a`; it takes every one-argument call for a cast, a declared function's too, so `g`'s value and
effects are dropped. Outside `try` the same receiver keeps its call. solc refuses `h` on an
`address`; with `g` taking and returning the contract type, which `sol{ … }` does not have, the EVM
runs `g` (`z` is 1 afterwards). Suggested fix: take the argument only of `address`, `payable` and a name that is no
function of the contract, after scope is known. -/

def TryReceiver : Contract := contract!{
  uint z;
  function g(address a) internal returns (address) { z = 1; return a; }
  function f() public returns (uint r) {
    try g(address(1)).h(1) returns (uint v) { r = v; } catch { r = 9; } }
}

/-- `f` is accepted; it reverts, as no outcome is given for the external call. -/
theorem try_accepted :
    (Prog.run (State.init TryReceiver) (sol[TryReceiver]{ uint r = f(); })).halt? = some .revert := by
  decide +kernel

/-- The call of `g` is gone from the raw statement, which is the one written with `a`. -/
theorem try_receiver :
    (sol_raw!{ try g(a).h(1) { } catch { }; } : List RawStmt) =
      sol_raw!{ try a.h(1) { } catch { }; } := rfl

/-- Outside `try` the receiver is the call. -/
theorem receiver_kept :
    (sol_raw!{ x = g(a).h(1); } : List RawStmt) =
      [.assign (.name "x") (.call callValueName [.field (.call "g" [.name "a"]) "h", .num 1])] := rfl

/-! ## Literals solc's scanner or literal typing rejects

`010` ("Octal numbers not allowed."), `0b11`, `0o17`, `0XFF` ("Identifier-start is not allowed at
end of a number."), `1__000` ("Invalid use of underscores in number literal."), `0x10 wei`
("Hexadecimal numbers cannot be used with unit denominations."), a checksummed address at `uint`
("Type address is not implicitly convertible to expected type uint256."), `~0` at `uint` ("Type
int_const -1 is not implicitly convertible"), `"é"` ("Invalid character in string."), `r"a\b"`.

Culprit: Lean's `num` and `str` tokens in the grammar. Suggested fix: check the token's source
text (`Syntax.getSubstring?`) against Solidity's lexical classes. `~0` is another matter: `~` is
missing from `RawExpr.constRat?` (`Solidity/Syntax/Elab/Context.lean:842`), as the operators of
`RedTeam/Syntax/LiteralFolding.lean` are. -/

def Literals : Contract := contract!{
  function nums() public returns (uint r) { r = 010 + 0b11 + 0o17 + 0XFF + 1__000 + 0x10 wei; }
  function addr() public returns (uint r) { r = 0xAb5801a7D398351b8bE11C439e05C5B3259aeC9B; }
  function bnot() public returns (uint r) { r = ~0; }
  function strs() public returns (uint r) {
    bytes memory a = "é"; bytes memory b = r"a\b"; r = a.length * 10 + b.length; }
}

/-- solc rejects each function. -/
theorem literals :
    (Prog.run (State.init Literals) (sol[Literals]{
      uint a = nums(); assert(a == 1299);
      uint b = addr(); assert(b == 978200031609045874420567273872976536139233684635);
      uint c = bnot(); assert(c == type(uint).max);
      uint d = strs(); assert(d == 23);
    })).isOk = true := by
  decide +kernel

/-! ## Conversions solc rejects

An explicit conversion may change one of width, sign and kind: "Explicit type conversion not
allowed from "int8" to "uint256"", and likewise `uint8` to `int256`, `bytes1` to `uint256`,
`uint16` to `bytes1`, `uint256` to and from `address`, and the literal `0x0102` to `bytes4`. Implicitly:
`bytes memory` to `string memory`; a conditional of an `int8` and `200` ("True expression's type
int8 does not match false expression's type uint8."); `int8 < 200`; `address == 0`; `transfer` on
an `address` ("only available for objects of type "address payable""). A `string` has no
`length` and no index. An `address` and a `uint` in the other direction are `AddressRange`'s, `bytesN`
and `uintN` without a conversion `BytesIntMix`'s.

Culprit: a cast is by its target alone (`castTy?`), and `payable(e)`, `address(e)` and `string`,
`bytes` share one raw form or type. Suggested fix: check a cast's source type in the elaborator
against solc's table (`Solidity/Source/ExpressionTyping.lean` types the source language's); the
implicit conversions, the operands and the members of a `string` need checks of their own. -/

def Conversions : Contract := contract!{
  function ints() public returns (uint r) { int8 a = -1; r = uint256(a); }
  function sign() public returns (int r) { uint8 a = 200; r = int(a); }
  function bytesInt() public returns (uint r) { bytes1 a = "a"; r = uint256(a); }
  function intBytes() public returns (uint r) { uint16 a = 0x6162; bytes1 b = bytes1(a); r = uint8(b); }
  function litBytes() public returns (uint r) { bytes4 a = bytes4(0x0102); r = uint32(a); }
  function addr() public returns (uint r) { uint x = 2 ** 160 + 5; address a = address(x); r = uint256(a); }
  function str() public returns (uint r) {
    bytes memory a = "xy"; string memory b = a; r = b.length * 1000 + uint8(b[0]); }
  function cond() public returns (int r) { bool c = true; int8 a = 1; r = c ? a : 200; }
  function cmp() public returns (bool r) { int8 a = -1; r = a < 200; }
  function zero() public returns (bool r) { address a = address(5); r = a == 0; }
  function pay() public returns (uint r) { address a = address(5); a.transfer(0); r = 1; }
}

/-- solc rejects each function. -/
theorem conversions :
    (Prog.run (State.init Conversions) (sol[Conversions]{
      uint a = ints(); assert(a == type(uint).max);
      int b = sign(); assert(b == 200);
      uint c = bytesInt(); assert(c == 97);
      uint d = intBytes(); assert(d == 98);
      uint e = litBytes(); assert(e == 258);
      uint f1 = addr(); assert(f1 == 5);
      uint g = str(); assert(g == 2120);
      int h = cond(); assert(h == 1);
      bool i = cmp(); assert(i);
      bool j = zero(); assert(!j);
      uint k = pay(); assert(k == 1);
    })).isOk = true := by
  decide +kernel

/-! ## Declarations and statements solc rejects

"Identifier already declared.": a local twice in one scope, two parameters or a parameter and a
return of one name, an enum's member twice, a function and a state variable. "Function with same
name and parameter types defined twice."; an `external` function called internally ("Undeclared
identifier."); `return;` where a value is due ("Return arguments required."); a storage pointer
read before it is assigned; nested `unchecked`; `emit` of an undeclared event or with the wrong
number of arguments; a write to a byte of a `bytes4` ("Single bytes in fixed bytes arrays cannot
be modified.").

Culprit: `contract!{ … }` drops events and visibility (as `RedTeam/Typing/Mutability.lean` records of
mutability) and checks repeated names only among state variables (`Contract.vars_nodup`,
`Solidity/Syntax/Raw.lean:445`), one struct's members and constructors (`Solidity/Syntax/Contract.lean:178`,
`:444`). Suggested fix: refuse a repeated name per scope and an `emit` whose event and arity are
not declared; keep `external` on `FunDecl`. The bare `return;`, the unassigned pointer, nested
`unchecked` and the `bytes4` byte write need a check each. -/

def Declarations : Contract := contract!{
  enum E { A, A }
  struct Q { uint a; }
  uint h;
  event Ev(uint a, uint b);
  function twice() public returns (uint r) { uint a = 1; uint a = 2; r = a; }
  function params(uint a, uint a) internal returns (uint) { return a; }
  function h(uint a) internal returns (uint a) { a = 4; }
  function same(uint a) internal returns (uint) { return 1; }
  function same(uint a) internal returns (uint) { return 2; }
  function ext(uint a) external returns (uint) { return a + 5; }
  function empty() internal returns (uint) { return; }
  function calls() public returns (uint r) {
    r = params(1, 2) * 10000 + h(1) * 1000 + same(1) * 100 + ext(1) * 10 + empty(); }
  function events() public returns (uint r) { emit Nope(1); emit Ev(true); r = 1; }
  function nested() public returns (uint r) { unchecked { unchecked { r = 0; r -= 1; } } }
  function ptr() public returns (uint r) { bool c = false; Q storage p; if (c) { r = p.a; } r = 1; }
  function byte_() public returns (uint r) { bytes4 a = "abcd"; a[1] = "z"; r = uint32(a); }
}

/-- solc rejects each of these declarations; the byte write leaves `abcd` as it was. -/
theorem declarations :
    (Prog.run (State.init Declarations) (sol[Declarations]{
      uint a = twice(); assert(a == 2);
      uint b = calls(); assert(b == 24160);
      uint c = events(); assert(c == 1);
      uint d = nested(); assert(d == type(uint).max);
      uint e = ptr(); assert(e == 1);
      uint f = byte_(); assert(f == 0x61626364);
    })).isOk = true := by
  decide +kernel

/-- info: 'Solidity.Examples.RedTeam.Hunt.SurfaceSyntax.assign_width' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms assign_width
/-- info: 'Solidity.Examples.RedTeam.Hunt.SurfaceSyntax.assign_width_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms assign_width_spec
/-- info: 'Solidity.Examples.RedTeam.Hunt.SurfaceSyntax.overloads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms overloads
/-- info: 'Solidity.Examples.RedTeam.Hunt.SurfaceSyntax.overloads_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms overloads_spec
/-- info: 'Solidity.Examples.RedTeam.Hunt.SurfaceSyntax.unnamed_return' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms unnamed_return
/-- info: 'Solidity.Examples.RedTeam.Hunt.SurfaceSyntax.builtin_msg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms builtin_msg
/-- info: 'Solidity.Examples.RedTeam.Hunt.SurfaceSyntax.builtin_calls' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms builtin_calls
/-- info: 'Solidity.Examples.RedTeam.Hunt.SurfaceSyntax.lean_strings' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lean_strings
/-- info: 'Solidity.Examples.RedTeam.Hunt.SurfaceSyntax.lean_comments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms lean_comments
/-- info: 'Solidity.Examples.RedTeam.Hunt.SurfaceSyntax.try_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms try_accepted
/-- info: 'Solidity.Examples.RedTeam.Hunt.SurfaceSyntax.try_receiver' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms try_receiver
/-- info: 'Solidity.Examples.RedTeam.Hunt.SurfaceSyntax.receiver_kept' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms receiver_kept
/-- info: 'Solidity.Examples.RedTeam.Hunt.SurfaceSyntax.literals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms literals
/-- info: 'Solidity.Examples.RedTeam.Hunt.SurfaceSyntax.conversions' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms conversions
/-- info: 'Solidity.Examples.RedTeam.Hunt.SurfaceSyntax.declarations' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms declarations

end Solidity.Examples.RedTeam.Hunt.SurfaceSyntax
