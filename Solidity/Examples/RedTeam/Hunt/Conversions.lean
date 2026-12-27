import Solidity.Semantics.Run
import Solidity.Syntax.Splice

/-!
# Conversion hunt: a `bytesN` read from a temporary is padded on the left

## Finding: the byte kind of some expressions is lost (`Lost`)

**Claim.** `docs/semantic-gaps.md` ("Bytes and strings"): `bytesM(b)` "keeps the left bytes or pads
on the right, as an implicit widening does".

**Culprit.** `bytesOf?` (`Solidity/Syntax/Elab/Values.lean:1855`) says which expressions are a
`bytesN`. It answers `none` for `abi.decode(d, (bytesN))`, for a call through a function value
(outside a function of the contract), and for a member or an element of a temporary (`T(b).z`,
`f(b).z`, `f(b)[0]`, `[b, b][0]`: `widthPath?`, same file `:846`, starts only at a name or at an
assigned mapping alias). The selector `this.f.selector` is replaced by its number (`fnPure`) before
`bytesStmt` asks. `toBytesAt` and the conversion arm of `bytesPure` then treat the value as a
`uint8N`: a widening pads on the left, and a shortening keeps the right bytes. `intTyOf` (`:1745`)
gives 256 bits to the same kinds of narrow integers, so `narrowWrapNode` does not cut `<<` to 8
bits.

**Outside source.** solc 0.8.38, legacy and via-IR, run on `@ethereumjs/evm`: for `b = 0x6162` each
widening gives `0x61620000`, `bytes1(…)` gives `0x61`, `bytes8(this.w2.selector)` gives
`0x4a9accb200000000`, and `abi.decode(abi.encode(x), (uint8)) << 4` gives `240` at `x = 255`.

**Witness.** In `Lost`, each theorem but the controls has the model's value and the failure of the
assertion that holds on the EVM. The controls `through_local` (a named local in between) and
`function_value_inside` (the call made by a function of the contract) give solc's value.

**Suggested fix.** Give `bytesOf?` and `intTyOf` the type of these expressions, or refuse a
conversion of an expression whose byte kind is unknown.

## Forms solc rejects and the model runs (`Accepted`)

Explicit conversions that change sign and width at once, or that go from a `uint` to a `bytesN` of
another size; a member of another enum; arithmetic on an enum, which leaves its range without a
panic. The enum forms have the cause recorded in
`Solidity/Examples/RedTeam/Typing/EnumConversions.lean`: an enum is read as `uint`.

## No difference found

1. narrowing: `narrow_unsigned`, `narrow_signed`; 2. same width: `same_width`; 3. padding:
`bytes_padding`, `integer_padding`; 4. bytes, integers, addresses: `bytes_uint`, `address_bytes`; 5.
enum range: `enum_range`, `enum_panic_code`, `enum_lazy`; 6. enum values: `enum_values`,
`enum_places`; 7. implicit conversions: `implicit_bytes`, `implicit_integers`, `narrow_operand`.
`Examples/Tactics/Bytes.lean` and `SignedCasts.lean` prove some of these values in the calculus;
here they are runs. `Refused` pins refusals: three that solc shares, and three forms that solc
accepts.
-/

namespace Solidity.HuntConversions

def C : Contract := contract!{
  enum E { A, B, D }
  enum F { P, Q }
  struct T { bytes2 z; }
  struct N { uint8 n; }
  E st;
  E[] es;
  mapping(uint => E) em;
  bytes4[] arr;
  mapping(bytes4 => uint) mp;
  uint code;
  uint got;
  function w2(bytes2 x) public returns (bytes2) { return x; }
  function w4(bytes4 x) public returns (bytes4) { return x; }
  function wide(bytes2 x) public returns (bytes4) { return x; }
  function pair(bytes2 x) public returns (bytes4, uint16) { return (x, uint8(uint16(x))); }
  function up(uint8 x) public returns (uint16) { return x; }
  function sup(int8 x) public returns (int) { return x; }
  function box(bytes2 x) public returns (T memory) { return T(x); }
  function one(bytes2 x) public returns (bytes2[] memory r) { r = new bytes2[](1); r[0] = x; }
  function dec(bytes2 x) public returns (bytes4) { return abi.decode(abi.encode(x), (bytes2)); }
  function viaF(bytes2 x) public returns (bytes4) {
    function(bytes2) internal returns (bytes2) f = w2; return f(x); }
  function toE(uint x) public returns (E) { return E(x); }
  function dflt() public returns (E) { }
  function conv(uint x) public {
    try this.toE(x) returns (E e) { got = uint(e); } catch Panic(uint c) { code = c; }
    catch { code = 1; } } }

/-- The fresh state, at the nonzero address that a self-call needs. -/
def start : State C [] :=
  { State.ofStorage (Storage.init C) with tx := { selfAddress := ⟨1, by decide⟩ } }

/-- How a block ends from the fresh state: `none` when it runs to its end, so that every
assertion of its own that the run reaches holds. One that fails in a call may be caught. -/
def halt {Γ : Ctx} (P : Prog C [] Γ) : Option THalt := (Prog.run start P).halt?

/-! ## 1 and 2 · Integers -/

/-- The low bits: `513` at `uint8` is `1`, `2^160 + 5` at `uint160` is `5`; the operand's effect
happens once. -/
theorem narrow_unsigned : halt (sol[C]{
    uint x = 513; uint8 y = uint8(x); assert(y == 1);
    x = 2 ** 160 + 5; uint160 a = uint160(x); assert(a == 5);
    x = 255; y = uint8(x++); assert(y == 255 && x == 256); y = uint8(x); assert(y == 0); }) = none := by
  decide +kernel

/-- The low bits, read signed: `200`, `-200` and `-129` at `int8` are `-56`, `56` and `127`. -/
theorem narrow_signed : halt (sol[C]{
    int16 x = 200; int8 y = int8(x); int8 e = -56; assert(y == e);
    x = -200; y = int8(x); assert(y == 56); x = -129; y = int8(x); assert(y == 127);
    int m = type(int).min; y = int8(m); assert(y == 0); }) = none := by
  decide +kernel

/-- The same bits, both ways, at 8, 16 and 256 bits. -/
theorem same_width : halt (sol[C]{
    int8 x = -1; uint8 y = uint8(x); assert(y == 255); assert(int8(y) == x);
    uint16 u = 32768; int16 v = int16(u); assert(v == type(int16).min); assert(uint16(v) == u);
    int w = -1; assert(uint(w) == type(uint).max);
    uint z = 2 ** 255; assert(int(z) == type(int).min); }) = none := by
  decide +kernel

/-! ## 3 and 4 · Bytes and addresses -/

/-- A longer `bytesM` pads on the right, a shorter one keeps the left bytes. -/
theorem bytes_padding : halt (sol[C]{
    bytes2 b = hex"6162"; bytes4 l = bytes4(b); assert(uint32(l) == 0x61620000);
    bytes1 s = bytes1(b); assert(uint8(s) == 0x61);
    bytes8 t = bytes8(bytes1(l)); assert(uint64(t) == 0x6100000000000000);
    assert(uint32(bytes4(b) >> 8) == 0x00616200); }) = none := by
  decide +kernel

/-- An integer pads on the left and keeps the right bytes. -/
theorem integer_padding : halt (sol[C]{
    uint16 b = 0x6162; uint32 l = uint32(b); assert(l == 0x6162);
    uint8 s = uint8(b); assert(s == 0x62);
    bytes4 z = bytes4(uint32(b)); assert(uint32(z) == 0x6162); }) = none := by
  decide +kernel

/-- `bytesN` and `uint8N` hold the same number, both ways. -/
theorem bytes_uint : halt (sol[C]{
    bytes2 b = hex"6162"; uint16 u = uint16(b); assert(u == 0x6162); assert(bytes2(u) == b);
    uint n = 7; bytes32 h = bytes32(n); assert(uint(h) == n);
    int8 i = -1; assert(bytes1(uint8(i)) == hex"ff"); }) = none := by
  decide +kernel

/-- `address`, `uint160` and `bytes20` hold the same number; `bytes32` pads the `bytes20` on the
right, and `address(bytes20(h))` keeps the left 20 bytes where `uint160` keeps the right ones. -/
theorem address_bytes : halt (sol[C]{
    address a = address(uint160(4660)); bytes20 z = bytes20(a);
    assert(uint160(z) == 4660); assert(uint160(a) == 4660); assert(address(z) == a);
    assert(uint(bytes32(z)) == 4660 * 2 ** 96);
    uint w = 77 * 2 ** 96 + 3; bytes32 h = bytes32(w);
    assert(uint160(address(bytes20(h))) == 77);
    assert(uint160(uint(h)) == 77 * 2 ** 96 + 3); }) = none := by
  decide +kernel

/-! ## 5 and 6 · Enums -/

/-- `E(2)` is the last member; `E(3)` panics, and so does a member's number at a smaller enum. -/
theorem enum_range :
    halt (sol[C]{ uint x = 2; E e = E(x); assert(e == E.D); }) = none ∧
    halt (sol[C]{ uint x = 3; E e = E(x); }) = some .panic ∧
    halt (sol[C]{ E e = E.D; F f = F(uint(e)); }) = some .panic := by
  decide +kernel

/-- The code that a caller catches is `0x21`; in range, the value is returned. -/
theorem enum_panic_code : halt (sol[C]{
    conv(3); assert(code == 0x21); assert(got == 0);
    code = 0; conv(2); assert(code == 0); assert(got == 2); }) = none := by
  decide +kernel

/-- A conversion that is not evaluated does not panic. -/
theorem enum_lazy : halt (sol[C]{
    uint x = 7; bool c = false; uint r = c ? uint(E(x)) : 9; assert(r == 9);
    bool q = c && E(x) == E.A; assert(!q); }) = none := by
  decide +kernel

/-- First and last member, default value and order. -/
theorem enum_values : halt (sol[C]{
    E e; assert(e == E.A); assert(e == type(E).min); assert(type(E).max == E.D);
    assert(uint(type(F).max) == 1); assert(dflt() == E.A);
    e = E.B; assert(E.A < e); assert(e < E.D); assert(e >= E.B); assert(e != E.D);
    delete e; assert(e == E.A); }) = none := by
  decide +kernel

/-- The default in storage and in a memory array. -/
theorem enum_places : halt (sol[C]{
    assert(st == E.A); st = E.D; delete st; assert(st == type(E).min);
    assert(em[3] == E.A); es.push(E.D); es.push(); assert(es[1] < es[0]);
    E[] memory m = new E[](2); assert(m[1] == E.A); m[1] = E(1); assert(m[1] == E.B); }) =
    none := by
  decide +kernel

/-! ## 7 · Implicit conversions -/

/-- A `bytes2` pads on the right where a `bytes4` is expected: assignment, tuple, argument,
return, `push`, mapping key and comparison. -/
theorem implicit_bytes : halt (sol[C]{
    bytes2 b = hex"6162"; bytes4 v = b; assert(uint32(v) == 0x61620000);
    v = 0; v = w4(b); assert(uint32(v) == 0x61620000);
    v = 0; v = wide(b); assert(uint32(v) == 0x61620000);
    uint32 k; v = 0; (v, k) = pair(b); assert(uint32(v) == 0x61620000); assert(k == 0x62);
    bytes8 l = w2(b); assert(uint64(l) == 0x6162000000000000);
    arr.push(b); assert(arr[0] == v); mp[b] = 7; assert(mp[v] == 7); assert(b == v); }) =
    none := by
  decide +kernel

/-- An integer keeps its value where a wider type is expected, its sign included. -/
theorem implicit_integers : halt (sol[C]{
    uint8 x = 200; uint16 y = x; assert(y == 200); assert(up(x) == 200);
    int8 a = -128; int16 b = a; assert(b == -128); b = b - 1; assert(b == -129);
    assert(sup(a) == -128); }) = none := by
  decide +kernel

/-- The operation is done at the operands' type, before the conversion of its result. Only that the
overflow reverts is compared with solc: `.revert` does not carry solc's `Panic(0x11)`. -/
theorem narrow_operand :
    halt (sol[C]{ uint8 x = 255; uint16 y = x + 1; }) = some .revert ∧
    halt (sol[C]{ uint8 x = 255; uint16 y = uint16(x) + 1; assert(y == 256);
      y = x << 4; assert(y == 240); }) = none := by
  decide +kernel

/-! ## Finding -/

namespace Lost

/-- Control: through a named local, the same values pad on the right. -/
theorem through_local : halt (sol[C]{
    bytes2 b = hex"6162"; bytes2 c = abi.decode(abi.encode(b), (bytes2)); bytes4 v = c;
    assert(uint32(v) == 0x61620000);
    T memory t = box(b); v = t.z; assert(uint32(v) == 0x61620000); }) = none := by
  decide +kernel

/-- `abi.decode`, converted implicitly. solc: `0x61620000`. -/
theorem decode_implicit :
    halt (sol[C]{ bytes2 b = hex"6162"; bytes4 v = abi.decode(abi.encode(b), (bytes2));
      assert(uint32(v) == 0x6162); }) = none ∧
    halt (sol[C]{ bytes2 b = hex"6162"; bytes4 v = abi.decode(abi.encode(b), (bytes2));
      assert(uint32(v) == 0x61620000); }) = some .panic := by
  decide +kernel

/-- `abi.decode`, converted explicitly. solc: `0x61620000`, and `0x61` at `bytes1`. -/
theorem decode_explicit :
    halt (sol[C]{ bytes2 b = hex"6162"; bytes4 v = bytes4(abi.decode(abi.encode(b), (bytes2)));
      assert(uint32(v) == 0x6162);
      bytes1 s = bytes1(abi.decode(abi.encode(b), (bytes2))); assert(uint8(s) == 0x62); }) =
      none ∧
    halt (sol[C]{ bytes2 b = hex"6162"; bytes4 v = bytes4(abi.decode(abi.encode(b), (bytes2)));
      assert(uint32(v) == 0x61620000); }) = some .panic ∧
    halt (sol[C]{ bytes2 b = hex"6162"; bytes1 s = bytes1(abi.decode(abi.encode(b), (bytes2)));
      assert(uint8(s) == 0x61); }) = some .panic := by
  decide +kernel

/-- `abi.decode` as an argument and as a returned value. solc: `0x61620000` for both. -/
theorem decode_argument_return :
    halt (sol[C]{ bytes2 b = hex"6162"; bytes4 v = w4(abi.decode(abi.encode(b), (bytes2)));
      assert(uint32(v) == 0x6162); v = dec(b); assert(uint32(v) == 0x6162); }) = none ∧
    halt (sol[C]{ bytes2 b = hex"6162"; bytes4 v = w4(abi.decode(abi.encode(b), (bytes2)));
      assert(uint32(v) == 0x61620000); }) = some .panic ∧
    halt (sol[C]{ bytes2 b = hex"6162"; bytes4 v = dec(b);
      assert(uint32(v) == 0x61620000); }) = some .panic := by
  decide +kernel

/-- A member or an element of a temporary. solc: `0x61620000` for each. -/
theorem temporary :
    halt (sol[C]{ bytes2 b = hex"6162"; bytes4 v = T(b).z; assert(uint32(v) == 0x6162);
      v = box(b).z; assert(uint32(v) == 0x6162); v = one(b)[0]; assert(uint32(v) == 0x6162);
      v = [b, b][0]; assert(uint32(v) == 0x6162); }) = none ∧
    halt (sol[C]{ bytes2 b = hex"6162"; bytes4 v = T(b).z;
      assert(uint32(v) == 0x61620000); }) = some .panic ∧
    halt (sol[C]{ bytes2 b = hex"6162"; bytes4 v = box(b).z;
      assert(uint32(v) == 0x61620000); }) = some .panic ∧
    halt (sol[C]{ bytes2 b = hex"6162"; bytes4 v = one(b)[0];
      assert(uint32(v) == 0x61620000); }) = some .panic ∧
    halt (sol[C]{ bytes2 b = hex"6162"; bytes4 v = [b, b][0];
      assert(uint32(v) == 0x61620000); }) = some .panic := by
  decide +kernel

/-- A call through a function value. solc: `0x61620000`. -/
theorem function_value :
    halt (sol[C]{ function(bytes2) internal returns (bytes2) f = w2; bytes2 b = hex"6162";
      bytes4 v = f(b); assert(uint32(v) == 0x6162); }) = none ∧
    halt (sol[C]{ function(bytes2) internal returns (bytes2) f = w2; bytes2 b = hex"6162";
      bytes4 v = f(b); assert(uint32(v) == 0x61620000); }) = some .panic := by
  decide +kernel

/-- Control: the same call made by a function of the contract pads on the right. -/
theorem function_value_inside : halt (sol[C]{
    bytes2 b = hex"6162"; bytes4 v = viaF(b); assert(uint32(v) == 0x61620000); }) = none := by
  decide +kernel

/-- A selector, a `bytes4`. solc: `0x4a9accb200000000`. -/
theorem selector :
    halt (sol[C]{ bytes8 v = bytes8(this.w2.selector); assert(uint64(v) == 0x4a9accb2);
      v = this.w2.selector; assert(uint64(v) == 0x4a9accb2); }) = none ∧
    halt (sol[C]{ bytes8 v = bytes8(this.w2.selector);
      assert(uint64(v) == 0x4a9accb200000000); }) = some .panic ∧
    halt (sol[C]{ bytes8 v = this.w2.selector;
      assert(uint64(v) == 0x4a9accb200000000); }) = some .panic := by
  decide +kernel

/-- The width of a narrow integer is lost too: `<<` at `uint8` gives `4080`. solc: `240`. -/
theorem narrow_shift :
    halt (sol[C]{ uint8 x = 255; uint16 y = abi.decode(abi.encode(x), (uint8)) << 4;
      assert(y == 4080); y = N(x).n << 4; assert(y == 4080); }) = none ∧
    halt (sol[C]{ uint8 x = 255; uint16 y = abi.decode(abi.encode(x), (uint8)) << 4;
      assert(y == 240); }) = some .panic ∧
    halt (sol[C]{ uint8 x = 255; uint16 y = N(x).n << 4; assert(y == 240); }) =
      some .panic := by
  decide +kernel

end Lost

namespace Accepted

/-- solc 0.8.38, for each conversion: "Explicit type conversion not allowed". -/
theorem sign_and_width : halt (sol[C]{
    int8 x = -1; uint16 y = uint16(x); assert(y == 65535);
    uint8 u = 200; int16 v = int16(u); assert(v == 200);
    uint n = 1; bytes4 b = bytes4(n); assert(uint32(b) == 1); }) = none := by
  decide +kernel

/-- solc 0.8.38 rejects the three uses of `f` and `e`; `d` holds `3`, which no member has. -/
theorem enum_mix : halt (sol[C]{
    E e = F.Q; F f = F.Q; assert(e == f); E d = E.D + 1; assert(uint(d) == 3); }) =
    none := by
  decide +kernel

end Accepted

/-! ## Refused forms

The first three are refused by solc too; it accepts the last three. -/

namespace Refused

/-- error: Solidity elaboration failed: a uint16 where a uint8 is expected: write uint8(…) -/
#guard_msgs in example := sol[C]{ uint16 a = 300; uint8 b = a; }

/--
error: Solidity elaboration failed: a: a bytes4 where a bytes2 is expected: write bytes2(…)
-/
#guard_msgs in example := sol[C]{ bytes4 a; bytes2 b = a; }

/-- error: Solidity elaboration failed: 300 does not fit uint8 -/
#guard_msgs in example := sol[C]{ uint8 a = uint8(300); }

/-- error: Solidity elaboration failed: a int where a uint is expected -/
#guard_msgs in example := sol[C]{ int x = 1; E e = E(x); }

/-- error: Solidity elaboration failed: 256 does not fit uint8 -/
#guard_msgs in example := sol[C]{ uint8 x = 1; uint16 y = 256 + x; }

/--
error: Solidity elaboration failed: enum-valued inline array elements need their declaration identity
-/
#guard_msgs in example := sol[C]{ E[2] memory a = [E.B, E.D]; }

end Refused

open Lean Elab Command in
run_elab do
  for target in [``narrow_unsigned, ``narrow_signed, ``same_width, ``bytes_padding,
      ``integer_padding, ``bytes_uint, ``address_bytes, ``enum_range, ``enum_panic_code,
      ``enum_lazy, ``enum_values, ``enum_places, ``implicit_bytes, ``implicit_integers,
      ``narrow_operand, ``Lost.through_local, ``Lost.decode_implicit, ``Lost.decode_explicit,
      ``Lost.decode_argument_return, ``Lost.temporary, ``Lost.function_value,
      ``Lost.function_value_inside, ``Lost.selector, ``Lost.narrow_shift,
      ``Accepted.sign_and_width, ``Accepted.enum_mix] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.HuntConversions
