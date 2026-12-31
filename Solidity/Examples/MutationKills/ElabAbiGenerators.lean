import Solidity.Tools.Run
import Solidity.Calculus.Close

/-!
# Mutation kills: the elaborator's ABI encoders and decoders

`Syntax/Elab/Lower.lean` writes `abi.encode`, `abi.encodePacked`, custom errors, `abi.decode`,
`ecrecover` and `ripemd160` as raw statements over bytes.  Each `#run` below executes that code
and pins one rule of the ABI specification: the words or bytes of an encoding, the value or the
refusal of a decoding.  The rules were chosen to fail under one-change mutants of those
definitions, most of which `Tactics/Hashing.lean` and `Tactics/AbiFeatures.lean` accept.

`enum_member_unchecked` and `decoded_shift_untruncated` are counterexamples, not rules: they
prove results of the model that differ from Solidity's.
-/

namespace Solidity.Examples.MutationKills.ElabAbiGenerators

open Semantics

/-- Encodings, compared with the ABI specification's: word by word, byte by byte when packed,
and by length alone in `padding`.
`word(e, o)` is the big-endian word at byte `o`, `four(e)` the selector. -/
def Encode : Contract := contract!{
  error W(bytes2 b, bool t, uint8 n);
  error V(bytes2 b, uint8 n);
  enum E { A, B, C }
  struct P { uint8 x; bool y; }
  struct Q { P p; uint z; }
  struct N { int8 i; bytes2 b; bool t; address a; }
  struct Hd { P s; uint z; bytes b; }
  function word(bytes memory e, uint o) returns (uint w) {
    w = 0;
    for (uint j = 0; j < 32; j++) { w = w * 256 + uint8(e[o + j]); }
  }
  function four(bytes memory e) returns (uint w) {
    w = 0;
    for (uint j = 0; j < 4; j++) { w = w * 256 + uint8(e[j]); }
  }
  function packedBool() returns (bool ok) {
    bool t = true; bytes memory e = abi.encodePacked(t, uint8(7));
    ok = e.length == 2 && uint8(e[0]) == 1 && uint8(e[1]) == 7;
  }
  function packedFixed() returns (bool ok) {
    uint8[2] memory x; x[0] = 5; x[1] = 6;
    bytes memory e = abi.encodePacked(x, uint8(7));
    ok = e.length == 65 && word(e, 0) == 5 && word(e, 32) == 6 && uint8(e[64]) == 7;
  }
  function fixedArray() returns (bool ok) {
    uint8[2] memory x; x[0] = 5; x[1] = 6; bytes memory y = "hi";
    bytes memory e = abi.encode(x, y);
    ok = e.length == 160 && word(e, 0) == 5 && word(e, 32) == 6 && word(e, 64) == 0x60 &&
      word(e, 96) == 2 &&
      word(e, 128) == 0x6869000000000000000000000000000000000000000000000000000000000000;
  }
  function scalars() returns (bool ok) {
    uint16 x = 258; int16 y = -2; bytes2 b = "ab"; bool t = true;
    bytes memory e = abi.encode(x, y, b, t);
    ok = e.length == 128 && word(e, 0) == 0x102 &&
      word(e, 32) == 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe &&
      word(e, 64) == 0x6162000000000000000000000000000000000000000000000000000000000000 &&
      word(e, 96) == 1;
  }
  function rawLiterals() returns (bool ok) {
    bytes memory e = abi.encode(258, -2, true);
    ok = e.length == 96 && word(e, 0) == 0x102 &&
      word(e, 32) == 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe &&
      word(e, 64) == 1;
  }
  function members() returns (bool ok) {
    N memory n; n.i = -2; n.b = "ab"; n.t = true; n.a = address(uint160(258));
    bytes memory e = abi.encode(n);
    ok = e.length == 128 &&
      word(e, 0) == 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffe &&
      word(e, 32) == 0x6162000000000000000000000000000000000000000000000000000000000000 &&
      word(e, 64) == 1 && word(e, 96) == 0x102;
  }
  function padding() returns (uint a, uint b, uint c, uint d) {
    a = abi.encode(new bytes(0)).length; b = abi.encode(new bytes(1)).length;
    c = abi.encode(new bytes(32)).length; d = abi.encode(new bytes(33)).length;
  }
  function staticStructArray() returns (bool ok) {
    P[] memory x = new P[](2); x[0].x = 1; x[0].y = true; x[1].x = 2;
    bytes memory e = abi.encode(x);
    ok = e.length == 192 && word(e, 0) == 0x20 && word(e, 32) == 2 && word(e, 64) == 1 &&
      word(e, 96) == 1 && word(e, 128) == 2 && word(e, 160) == 0;
  }
  function staticStructMember() returns (bool ok) {
    Q memory q; q.p.x = 1; q.p.y = true; q.z = 9; uint t = 5;
    bytes memory e = abi.encode(q, t);
    ok = e.length == 128 && word(e, 0) == 1 && word(e, 32) == 1 && word(e, 64) == 9 &&
      word(e, 96) == 5;
  }
  function staticFixedStructs() returns (bool ok) {
    P[2] memory x; x[0].x = 1; x[0].y = true; x[1].x = 2; uint t = 5;
    bytes memory e = abi.encode(x, t);
    ok = e.length == 160 && word(e, 0) == 1 && word(e, 32) == 1 && word(e, 64) == 2 &&
      word(e, 96) == 0 && word(e, 128) == 5;
  }
  function headAndTail() returns (bool ok) {
    Hd memory h; h.s.x = 1; h.s.y = true; h.z = 9; h.b = "hi";
    bytes memory e = abi.encode(h);
    ok = e.length == 224 && word(e, 0) == 0x20 && word(e, 32) == 1 && word(e, 64) == 1 &&
      word(e, 96) == 9 && word(e, 128) == 0x80 && word(e, 160) == 2 &&
      word(e, 192) == 0x6869000000000000000000000000000000000000000000000000000000000000;
  }
  function dynamicFixed() returns (bool ok) {
    uint[][2] memory x; x[0] = new uint[](0); x[1] = new uint[](1); x[1][0] = 7;
    bytes memory e = abi.encode(x);
    ok = e.length == 192 && word(e, 0) == 0x20 && word(e, 32) == 0x40 && word(e, 64) == 0x60 &&
      word(e, 96) == 0 && word(e, 128) == 1 && word(e, 160) == 7;
  }
  function signature() returns (bool ok) {
    string memory s = "transfer(address,uint256)";
    bytes memory e = abi.encodeWithSignature(s, 9);
    ok = e.length == 36 && four(e) == 0xa9059cbb && word(e, 4) == 9;
  }
  function enumLiteral() returns (bool ok) {
    bytes memory e = abi.encode(E.C, E.B);
    ok = e.length == 64 && word(e, 0) == 2 && word(e, 32) == 1;
  }
  function failLit() { revert W("ab", true, 7); }
  function failVar(bytes2 b, uint8 n) { revert V(b, n); }
  function errorLiteral() returns (bool ok) {
    try this.failLit() { } catch (bytes memory d) {
      ok = d.length == 100 && four(d) == 0x6710eaac &&
        word(d, 4) == 0x6162000000000000000000000000000000000000000000000000000000000000 &&
        word(d, 36) == 1 && word(d, 68) == 7;
    }
  }
  function errorValues() returns (bool ok) {
    bytes2 q = "ab";
    try this.failVar(q, 7) { } catch (bytes memory d) {
      ok = d.length == 68 && four(d) == 0x2d044ae2 &&
        word(d, 4) == 0x6162000000000000000000000000000000000000000000000000000000000000 &&
        word(d, 36) == 7;
    }
  }
  function recover(bytes32 h, uint8 v, bytes32 r, bytes32 s) returns (address a) {
    a = ecrecover(h, v, r, s);
  }
  function ripemd() returns (bool ok) {
    bytes20 h = ripemd160("abc");
    bytes memory e = abi.encodePacked(ripemd160("abc"));
    ok = e.length == 20 && uint8(e[0]) == 0x8e && uint8(e[19]) == 0xfc &&
      uint160(h << 8) == 0xb208f7e05d987a9b044a8e98c6b087f15a0bfc00;
  }
}

/-- The contract at address 7, so that `this` can be called. -/
def encodeStart : State Encode [] :=
  { State.init Encode with tx := { selfAddress := ⟨7, rfl⟩ } }

-- Packed: a `bool` takes one byte, a `T[k]` a word per element, a `bytes20` twenty
-- bytes (and it shifts as twenty).
/-- info: ok
returns true -/
#guard_msgs in #run Encode.packedBool()
/-- info: ok
returns true -/
#guard_msgs in #run Encode.packedFixed()
/-- info: ok
returns true -/
#guard_msgs in #run Encode.ripemd()

-- A static type sits in the head: `uint8[2]` takes two words.
/-- info: ok
returns true -/
#guard_msgs in #run Encode.fixedArray()

-- `uintN`, `bool`, `address` are left-padded, `intN` sign-extended, `bytesN` right-padded.
/-- info: ok
returns true -/
#guard_msgs in #run Encode.scalars()
/-- info: ok
returns true -/
#guard_msgs in #run Encode.enumLiteral()
/-- info: ok
returns true -/
#guard_msgs in #run Encode.rawLiterals()
/-- info: ok
returns true -/
#guard_msgs in #run Encode.members()

-- `bytes`: a length word, then the data padded to a multiple of 32, and no more (lengths only).
/-- info: ok
returns (64, 96, 96, 128) -/
#guard_msgs in #run Encode.padding()

-- `enc` of a tuple: static members in place, a dynamic one an offset from the tuple's start.
/-- info: ok
returns true -/
#guard_msgs in #run Encode.staticStructArray()
/-- info: ok
returns true -/
#guard_msgs in #run Encode.staticStructMember()
/-- info: ok
returns true -/
#guard_msgs in #run Encode.staticFixedStructs()
/-- info: ok
returns true -/
#guard_msgs in #run Encode.headAndTail()
/-- info: ok
returns true -/
#guard_msgs in #run Encode.dynamicFixed()

-- A selector is the first four bytes of the signature's hash, before the arguments.
#guard Keccak.selector "W(bytes2,bool,uint8)" == 0x6710eaac
#guard Keccak.selector "V(bytes2,uint8)" == 0x2d044ae2
/-- info: ok
returns true -/
#guard_msgs in #run Encode.signature()
/-- info: ok
returns true -/
#guard_msgs in #run Encode.errorLiteral() from encodeStart
/-- info: ok
returns true -/
#guard_msgs in #run Encode.errorValues() from encodeStart

-- `ecrecover` reads four words: a known signature gives its signer
-- (`0x7156526fbd7a3c72969b54f64e42c10fbb768c8a`).
/-- info: ok
returns 647041002420815409836199428430385283753598946442 -/
#guard_msgs in
#run Encode.recover(0x456e9aea5e197a1f1af7a3e85a3212fa4049a3ba34c2289b4c860fc0b0c64ef3, 28,
  0x9242685bf161793cc25603c231bc2f568eb630ea16aa137d2664ac8038825608,
  0x4f8ae3bd7535248d0bd448298cc2e2071e56992d0774dc340c368ae950852ada)

/-- Decodings of well-formed data, and of words out of their type's range. -/
def Decode : Contract := contract!{
  struct P { uint8 x; bool y; }
  struct Q { P p; uint z; }
  struct A { address a; uint8 u; }
  struct Hd { P s; uint z; bytes b; }
  function toBool(uint v) returns (bool r) { r = abi.decode(abi.encode(v), (bool)); }
  function toAddress(uint v) returns (uint r) {
    r = uint(uint160(abi.decode(abi.encode(v), (address))));
  }
  function toInt8(int v) returns (int r) { r = abi.decode(abi.encode(v), (int8)); }
  function toBytes2(uint v) returns (uint r) {
    r = uint(uint16(abi.decode(abi.encode(v), (bytes2))));
  }
  function member(uint v) returns (uint r) {
    A memory q = abi.decode(abi.encode(v, 1), (A)); r = uint(uint160(q.a));
  }
  function element(uint v) returns (uint r) {
    uint[] memory x = new uint[](1); x[0] = v;
    address[] memory y = abi.decode(abi.encode(x), (address[])); r = uint(uint160(y[0]));
  }
  function structAndUint() returns (uint a, bool b, uint c, uint d) {
    (Q r, uint t) = abi.decode(abi.encode(1, true, 9, 5), (Q, uint));
    a = r.p.x; b = r.p.y; c = r.z; d = t;
  }
  function structArray() returns (uint n, uint a, bool b, uint c, bool d) {
    P[] memory y = abi.decode(abi.encode(32, 2, 1, true, 2, false), (P[]));
    n = y.length; a = y[0].x; b = y[0].y; c = y[1].x; d = y[1].y;
  }
  function uintAndArray() returns (uint a, uint b, uint c) {
    (uint t, uint8[2] y) = abi.decode(abi.encode(4, 5, 6), (uint, uint8[2]));
    a = t; b = y[0]; c = y[1];
  }
  function headAndTail() returns (uint a, bool b, uint c, uint n) {
    Hd memory r = abi.decode(abi.encode(32, 1, true, 9, 128, 0), (Hd));
    a = r.s.x; b = r.s.y; c = r.z; n = r.b.length;
  }
  function tail(bytes calldata b, uint o) returns (uint a, uint c) {
    (a, c) = abi.decode(b[o:], (uint, uint));
  }
  function atOffset() returns (uint a, uint c) { (a, c) = tail(abi.encode(4, 5, 6), 32); }
}

-- A word is read at its type: any other high (low for `bytesN`) byte is refused.
/-- info: ok
returns true -/
#guard_msgs in #run Decode.toBool(1)
/-- info: revert -/
#guard_msgs in #run Decode.toBool(2)
/-- info: revert -/
#guard_msgs in #run Decode.toBool(256)
/-- info: ok
returns 1461501637330902918203684832716283019655932542975 -/
#guard_msgs in #run Decode.toAddress(0xffffffffffffffffffffffffffffffffffffffff)
/-- info: revert -/
#guard_msgs in #run Decode.toAddress(0x10000000000000000000000000000000000000000)
/-- info: ok
returns 127 -/
#guard_msgs in #run Decode.toInt8(127)
/-- info: ok
returns -128 -/
#guard_msgs in #run Decode.toInt8(0-128)
/-- info: revert -/
#guard_msgs in #run Decode.toInt8(128)
/-- info: revert -/
#guard_msgs in #run Decode.toInt8(0-129)
/-- info: revert -/
#guard_msgs in #run Decode.toInt8(256)
/-- info: ok
returns 24930 -/
#guard_msgs in
#run Decode.toBytes2(0x6162000000000000000000000000000000000000000000000000000000000000)
/-- info: revert -/
#guard_msgs in
#run Decode.toBytes2(0x6162010000000000000000000000000000000000000000000000000000000000)
/-- info: ok
returns 7 -/
#guard_msgs in #run Decode.member(7)
/-- info: revert -/
#guard_msgs in #run Decode.member(0x10000000000000000000000000000000000000000)
/-- info: ok
returns 7 -/
#guard_msgs in #run Decode.element(7)
/-- info: revert -/
#guard_msgs in #run Decode.element(0x10000000000000000000000000000000000000000)
/-- info: ok
returns (1, true, 9, 5) -/
#guard_msgs in #run Decode.structAndUint()
/-- info: ok
returns (2, 1, true, 2, false) -/
#guard_msgs in #run Decode.structArray()
/-- info: ok
returns (4, 5, 6) -/
#guard_msgs in #run Decode.uintAndArray()
/-- info: ok
returns (1, true, 9, 0) -/
#guard_msgs in #run Decode.headAndTail()
-- Offsets of a slice count from its start (solc wants an external call for `calldata`).
/-- info: ok
returns (5, 6) -/
#guard_msgs in #run Decode.atOffset()

/-- Data cut short or offset past its end.  For the malformed offsets and lengths run below the
decoder reverts with no data, not with `Panic(0x11)` or `Panic(0x32)`: each component of `offsets` and
`lengths` is `true` for an empty revert. The runs do not show in what order it checks and reads. -/
def Refuse : Contract := contract!{
  struct Dy { uint a; bytes b; }
  struct St { uint a; uint b; }
  function bytesAt(uint o) { bytes memory b = abi.decode(abi.encode(o), (bytes)); }
  function wordsAt(uint o) { uint[] memory b = abi.decode(abi.encode(o), (uint[])); }
  function pairAt(uint o) { bytes[2] memory b = abi.decode(abi.encode(o, 0), (bytes[2])); }
  function memberAt(uint o) { Dy memory b = abi.decode(abi.encode(32, 1, o, 0), (Dy)); }
  function elementAt(uint o) { bytes[] memory b = abi.decode(abi.encode(32, 1, o, 0), (bytes[])); }
  function structAt(uint o) { Dy memory b = abi.decode(abi.encode(o, 0), (Dy)); }
  function bytesLength(uint n) {
    bytes memory e = new bytes(66); e[31] = bytes1(uint8(32)); e[63] = bytes1(uint8(n));
    bytes memory b = abi.decode(e, (bytes));
  }
  function wordsLength(uint n) { uint[] memory b = abi.decode(abi.encode(32, n, 7), (uint[])); }
  function nestedLength(uint n) {
    bytes[] memory b = abi.decode(abi.encode(32, n, 32, 0), (bytes[]));
  }
  function structsLength(uint n) { St[] memory b = abi.decode(abi.encode(32, n, 1, 1), (St[])); }
  function short(uint n) { (uint a, uint b) = abi.decode(new bytes(n), (uint, uint)); }
  function offsets(uint o) returns (bool a, bool b, bool c, bool d, bool e, bool f) {
    try this.bytesAt(o) { } catch Panic(uint p) { } catch (bytes memory r) { a = r.length == 0; }
    try this.wordsAt(o) { } catch Panic(uint p) { } catch (bytes memory r) { b = r.length == 0; }
    try this.pairAt(o) { } catch Panic(uint p) { } catch (bytes memory r) { c = r.length == 0; }
    try this.memberAt(o) { } catch Panic(uint p) { } catch (bytes memory r) { d = r.length == 0; }
    try this.elementAt(o) { } catch Panic(uint p) { } catch (bytes memory r) { e = r.length == 0; }
    try this.structAt(o) { } catch Panic(uint p) { } catch (bytes memory r) { f = r.length == 0; }
  }
  function lengths() returns (bool a, bool b, bool c, bool d, bool e) {
    try this.bytesLength(3) { } catch Panic(uint p) { } catch (bytes memory r) { a = r.length == 0; }
    try this.wordsLength(2) { } catch Panic(uint p) { } catch (bytes memory r) { b = r.length == 0; }
    try this.nestedLength(3) { } catch Panic(uint p) { } catch (bytes memory r) { c = r.length == 0; }
    try this.structsLength(2) { } catch Panic(uint p) { } catch (bytes memory r) { d = r.length == 0; }
    try this.short(63) { } catch Panic(uint p) { } catch (bytes memory r) { e = r.length == 0; }
  }
  function accepted() {
    bytesAt(0); wordsAt(0); pairAt(0); memberAt(64); elementAt(32); structAt(0);
    bytesLength(2); wordsLength(1); nestedLength(1); structsLength(1); short(64);
  }
}

/-- As `encodeStart`. -/
def refuseStart : State Refuse [] :=
  { State.init Refuse with tx := { selfAddress := ⟨7, rfl⟩ } }

/-- info: ok -/
#guard_msgs in #run Refuse.accepted()
/-- info: ok
returns (false, false, false, false, false, false) -/
#guard_msgs in #run Refuse.offsets(0) from refuseStart
/-- info: ok
returns (true, true, true, true, true, true) -/
#guard_msgs in #run Refuse.offsets(1) from refuseStart
/-- info: ok
returns (true, true, true, true, true, true) -/
#guard_msgs in #run Refuse.offsets(65) from refuseStart
/-- info: ok
returns (true, true, true, true, true, true) -/
#guard_msgs in
#run Refuse.offsets(0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff)
  from refuseStart
/-- info: ok
returns (true, true, true, true, true) -/
#guard_msgs in #run Refuse.lengths() from refuseStart

/-- Enum positions of a component as the solc import writes them. -/
def Carrier : Contract := contract!{
  struct C { uint8 x; uint8[] ys; }
  function element(uint v) returns (uint r) {
    uint8[] memory q = abi.decode(abi.encode(32, 1, v), (solcEnumBelow(uint8[], "[]", 3)));
    r = q[0];
  }
  function member(uint v) returns (uint r) {
    C memory q = abi.decode(abi.encode(32, v, 64, 0), (solcEnumBelow(C, ".x", 3))); r = q.x;
  }
}
/-- info: ok
returns 2 -/
#guard_msgs in #run Carrier.element(2)
/-- info: revert -/
#guard_msgs in #run Carrier.element(3)
/-- info: ok
returns 2 -/
#guard_msgs in #run Carrier.member(2)
/-- info: revert -/
#guard_msgs in #run Carrier.member(3)

/-! ## Counterexamples

In a hand-written contract a struct loses which of its members are enums, so `abi.decode`
accepts `256` for a member of an enum with three members, where solc's decoder reverts; the
enum alone, or in an array, is checked.  A `bytesN` read straight from `abi.decode` keeps all
its bits when shifted left, where Solidity drops those above `N` bytes; through a variable the
model drops them too. -/

/-- The contract of the two counterexamples. -/
def Differs : Contract := contract!{
  enum E { A, B, C }
  struct S { E e; }
  uint last;
}

section Differs

local instance : InContract := ⟨Differs⟩

private def decodeEnum := sol{ E e = abi.decode(abi.encode(3), (E)); }
private def decodeMember := sol{
  S memory s = abi.decode(abi.encode(256), (S)); uint v = uint(s.e); assert(v == 256);
}
private def shiftDecoded := sol{
  bytes2 b = "ab"; bytes memory e = abi.encode(b);
  uint v = uint(uint16(abi.decode(e, (bytes2)) << 8)); assert(v == 0x616200);
}
private def shiftVariable := sol{
  bytes2 b = "ab"; bytes memory e = abi.encode(b);
  bytes2 c = abi.decode(e, (bytes2)); uint v = uint(uint16(c << 8)); assert(v == 0x6200);
}

/-- `E e = abi.decode(abi.encode(3), (E));` reverts: `E` has three members. -/
theorem enum_checked : (Prog.run (State.init Differs) decodeEnum).halt? = some .revert := by
  decide +kernel

/-- `S memory s = abi.decode(abi.encode(256), (S));` returns, and `uint(s.e) == 256`. -/
theorem enum_member_unchecked :
    (Prog.run (State.init Differs) decodeMember).toOption.isSome = true := by
  decide +kernel

/-- `uint16(abi.decode(e, (bytes2)) << 8)` is `0x616200` for `"ab"`; Solidity gives `0x6200`. -/
theorem decoded_shift_untruncated :
    (Prog.run (State.init Differs) shiftDecoded).toOption.isSome = true := by
  decide +kernel

/-- `bytes2 c = abi.decode(e, (bytes2)); uint16(c << 8)` is Solidity's `0x6200`. -/
theorem variable_shift_truncated :
    (Prog.run (State.init Differs) shiftVariable).toOption.isSome = true := by
  decide +kernel

end Differs

end Solidity.Examples.MutationKills.ElabAbiGenerators

/-- info: 'Solidity.Examples.MutationKills.ElabAbiGenerators.enum_checked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.ElabAbiGenerators.enum_checked

/-- info: 'Solidity.Examples.MutationKills.ElabAbiGenerators.enum_member_unchecked' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.ElabAbiGenerators.enum_member_unchecked

/-- info: 'Solidity.Examples.MutationKills.ElabAbiGenerators.decoded_shift_untruncated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.ElabAbiGenerators.decoded_shift_untruncated

/-- info: 'Solidity.Examples.MutationKills.ElabAbiGenerators.variable_shift_truncated' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms Solidity.Examples.MutationKills.ElabAbiGenerators.variable_shift_truncated
