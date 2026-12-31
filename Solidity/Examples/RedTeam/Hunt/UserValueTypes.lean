import Solidity.Examples.RedTeam.Source.Run
import Solidity.Examples.Tactics.OperatorAliasesImport
import Solidity.Frontend.Static.InferComplete
import Solidity.Frontend.Static.UserOps
import Solidity.Frontend.Static.WellFormedCheck
import Solidity.Syntax.Splice

/-!
# Hunt: user-defined value types and enums

solc's rules are those of the pinned 0.8.38 (`0.8.38+commit.1835d247`); "the EVM" is its code,
legacy and via-IR, on `@ethereumjs/evm` (Osaka). "Source" is the source semantics
(`Solidity/Source/`), "core" the `contract!{ … }` language.

## Finding 1. `abi.encodePacked` of a user type takes 32 bytes (`Packed`)

**Claim.** `Solidity/Source/Eval.lean` (`STy.packedWidth`) gives the width of a value in
`abi.encodePacked`. solc encodes a user type as its underlying type, so with `type U8 is uint8`,
`abi.encodePacked(u).length` is 1, and 2 for `type B2 is bytes2`.

**Culprit.** `STy.packedWidth` has no case for `.udvt`, which falls to `_ => 32`; `encodeOne` has no
`Layout` step to the underlying type, as `STy.abiName` and `decodeWord` have.

**Witness.** `Packed.source_run`: the source text is accepted, also by `wellFormedB`, and answers 32,
in both pipelines. `Packed.user_type` is the kernel-checked evaluation of the same expression by the
library's own typing and evaluation, `Packed.underlying` the control at `uint8`. Every underlying
type narrower than 32 bytes is affected. `Core.enum_packed` shows a core enum at one byte. The solc
import was probed outside the repository only: it packs a user type at its underlying width.

**Suggested fix.** Encode a `.udvt d` at `D.underlying d` in `encodeOne`.

## Finding 2. Source accepts programs that solc rejects (`Accepted`)

* `E(3)` for an enum of three members. solc: "Explicit type conversion not allowed from
  \"int_const 3\" to \"enum T.E\"." Source runs it to `Panic(0x21)`. Culprit: `STy.explicit`
  (`Solidity/Source/Types.lean`) asks only that the literal is a nonnegative integer.
* `int8(x)` for an enum `x`. solc: "Explicit type conversion not allowed from \"enum T.E\" to
  \"int8\"." Culprit: the `.enum _, .int _` case of `STy.explicit` ignores the sign.
* `delete u` for a user type. solc: "Built-in unary operator delete cannot be applied to type T.U8."
  Culprit: `Ctx.deleteRefused` (`Solidity/Source/ExpressionTyping.lean`) asks only about references.
* An enum of 257 members. solc: "Enum with more than 256 members is not allowed."

The first is, in Source, what `Solidity.Examples.RedTeam.Typing.EnumConversions` records for the
core, whose enums are `uint`; the core's implicit conversions are not repeated here.

## The attacks

1. *Wrap and unwrap.* solc checks the argument against the underlying type, without truncation.
   The typing relation `UdvtTyped` follows this (`Refused.wrap`); `elaborate` refuses the two
   tried, `U8.wrap(5)` and `U8.unwrap(u)`, and the core has no user type at all: limits. In the import, `OperatorAliasesImport` runs them at `uint8`,
   `int16` and `bytes2` (`legacy_numeric`, `legacy_unary`, `legacy_nominal`, `legacy_checkedBody`).
2. *Operators.* None of those in `Refused.uses` is built in for a user type: `Refused.no_builtin`.
   `delete` is typed, where solc rejects it: `Accepted.delete_user`. `elaborate` refuses a use of
   a user-defined one too, a limit; the import runs the bound functions (`OperatorAliasesImport`).
3. *`using … global`.* solc wants a global directive, a pure free function and a user value type:
   `Refused.bindings`. `elaborate` alone does not ask this: a limit, `usingOpsB` is its check.
4. *Keys and storage.* `Follows.keys`. solc packs neighbours into one slot; a write must keep the
   others. Source keeps a cell per path and has no slots, so `Follows.neighbours` checks the values
   and not a packed layout.
5. *ABI.* Selector, `abi.encode` and the decoder's range check follow (`Follows.abi`);
   `abi.encodePacked` does not (finding 1).
6. *Conversion.* `Panic(0x21)` out of range: `Follows.enum_panics`. The core's panic
   (`Core.out_of_range`) carries no code.
7. *Default, `min`, `max`.* The first, first and last member: `Core.bounds`, `Follows.enum_default`.
   `elaborate` refuses `min` and `max` of `type(E)` and `type(uint)`, and `E.B`: limits.
8. *Comparison and `delete`.* By position, and back to the first member: `Core.compare_delete`,
   `Follows.enum_compare`, `Follows.enum_default`.
-/

namespace Solidity.HuntUserValueTypes

open Solidity.Source Solidity.Source.SemanticsExamples Solidity.Source.ElaborateExamples
open Solidity.Examples.RedTeam.Source
open Solidity.Roadmap (Pipeline Outcome)

/-- The contract `T` whose `f(uint256,uint8,uint8)` has the given body. -/
def source (body : String) (state : String := "") (top : String := "") : String :=
  top ++ "contract T { type U8 is uint8; type B2 is bytes2; enum E { A, B, C } " ++ state ++
    " function f(uint n, U8 u, E x) public returns (uint r) { " ++ body ++ " } }"

/-- `T.f(uint256,uint8,uint8)` with a body, called with `args`, in both pipelines. -/
def answer (body : String) (args : List Nat) (state : String := "") (top : String := "") :
    Option Outcome :=
  let src := source body state top
  let go (p : Pipeline) := (run p src "T" [⟨"f(uint256,uint8,uint8)", 0, args⟩]).bind (·[1]?)
  if go .legacy == go .viaIR then go .legacy else none

/-- The text parses, and `elaborate` refuses it in both pipelines. -/
def refusesText (src : String) : Bool :=
  match Frontend.Checked.parse src.toUTF8.toList with
  | .error _ => false
  | .ok u => [Pipeline.legacy, .viaIR].all fun p =>
      (elaborate (resolveUnit { pipeline := p } u)).isNone

/-- `refusesText` of the text with this body. -/
def refuses (body : String) (state : String := "") : Bool := refusesText (source body state)

/-- The text parses, and `elaborate` and `wellFormedB` accept it. -/
def accepts (src : String) : Bool :=
  match Frontend.Checked.parse src.toUTF8.toList with
  | .error _ => false
  | .ok u =>
    let r := resolveUnit { pipeline := .legacy } u
    (elaborate r).isSome && Frontend.Static.wellFormedB r

def panicked : Outcome := .revert (panicData .enumConv)

/-- The types of the source texts, in a contract `T`. -/
def unit : Syn .unit :=
  .unit (.cons (.contract false "T" .none .nil
    (.cons (.udvt (t := false) "U8" (.int false 8 (by decide)))
    (.cons (.udvt (t := false) "B2" (.fixedBytes 2 (by decide)))
    (.cons (.enum (t := false) "E" "A" ["B", "C"])
    (.cons (.udvt (t := false) "I8" (.int true 8 (by decide)))
    (.cons (.udvt (t := false) "Flag" .bool) .nil)))))) .nil)

def E : Env := (resolveUnit { pipeline := .legacy } unit).env

def Γ : Source.Ctx :=
  { env := E, scope := some "T", locals := [("u", .udvt ⟨some "T", "U8"⟩), ("k", u8),
      ("b", .udvt ⟨some "T", "B2"⟩), ("x", .enum ⟨some "T", "E"⟩),
      ("s", .udvt ⟨some "T", "I8"⟩), ("t", .udvt ⟨some "T", "Flag"⟩)] }

/-- `u = U8.wrap(5)`, `k = 5`, `b = B2.wrap(0x0102)`, `x = E.C`, `s = I8.wrap(-1)`,
`t = Flag.wrap(true)`. -/
def values : Locals E.layout Γ.tys :=
  .cons (.udvt (.int 5 (by decide))) (.cons (.int 5 (by decide))
    (.cons (.udvt (.fixedBytes [1, 2] (by decide))) (.cons (.enum ⟨2, by decide⟩)
    (.cons (.udvt (.int (-1) (by decide))) (.cons (.udvt (.bool true)) .nil)))))

/-- The integer that `e` has under the library's typing and evaluation. -/
def value (p : Pipeline) (e : Syn .expr) : Option Int :=
  (Typed.infer Γ e).bind fun r =>
    intOf ((evalE ⟨progOf E, p, toyFixed, fun _ => word 0, fun _ _ => false,
      fun _ => .answer (.success []), word 0⟩ F0 30 r.2.toR).run (values, s0))

def call (f : Syn .expr) (a : Syn .expr) : Syn .expr := .call f (.positional (.cons a .nil))

/-- `abi.encodePacked(a).length` -/
def packed (a : String) : Syn .expr :=
  .member (call (.member (.ident "abi") "encodePacked") (.ident a)) "length"

namespace Packed

/-- Actual: 32 bytes for a `uint8` and a `bytes2` under a user type; the EVM answers 1 and 2. -/
theorem user_type (p : Pipeline) : value p (packed "u") = some 32 ∧ value p (packed "b") = some 32 := by
  cases p <;> decide +kernel

/-- Control: a `uint8` takes one byte, as does an enum. -/
theorem underlying (p : Pipeline) : value p (packed "k") = some 1 ∧ value p (packed "x") = some 1 := by
  cases p <;> decide +kernel

/-- The culprit, for every user type. -/
theorem culprit (d : DeclName) : (STy.udvt d).packedWidth = 32 := rfl

def text (t : String) : String := "contract T { type U is " ++ t ++
  "; function f(U u) public returns (uint) { return abi.encodePacked(u).length; } }"

/-- Actual: the whole source text runs to 32, checked at the six underlying types below. -/
def source_run (p : Pipeline) (t : String) : Bool :=
  accepts (text t) && run p (text t) "T" [⟨"f(" ++ t ++ ")", 0, [0]⟩] == some [.success [], ret 32]

#guard ["uint8", "int8", "bool", "address", "bytes2", "uint256"].all fun t =>
  source_run .legacy t && source_run .viaIR t

end Packed

namespace Accepted

def E3 : Syn .expr := call (.ident "E") (num 3)

/-- `E(3)` and `E(300)` are typed; solc rejects them. The guard runs `E(3)` to `Panic(0x21)`. -/
theorem literal_out_of_range : (Typed.infer Γ E3).isSome = true ∧
    (Typed.infer Γ (call (.ident "E") (num 300))).isSome = true := by decide +kernel
#guard answer "x = E(3);" [0, 5, 1] == some panicked

/-- `int8(x)` is typed, and answers; solc rejects it. -/
theorem enum_to_signed : value .legacy (call (.elemType (.int true 8 (by decide)) (by decide))
    (.ident "x")) = some 2 := by decide +kernel
#guard answer "int8 i = int8(x); r = 1;" [0, 5, 1] == some (ret 1)

/-- `delete u` is typed; solc rejects it. -/
theorem delete_user : (Typed.infer Γ (.unaryPrefix .delete (.ident "u"))).isSome = true := by
  decide +kernel
#guard answer "delete u; r = 1;" [0, 5, 1] == some (ret 1)

/-- An enum of 257 members. -/
def big : String := "enum Z { a0" ++ String.join ((List.range 256).map fun i => s!", a{i + 1}") ++ " } "
#guard answer "r = 1;" [0, 5, 1] (top := big) == some (ret 1)
#guard accepts (big ++ "contract T { }")

#guard ["x = E(3);", "int8 i = int8(x);", "delete u;"].all fun b => accepts
  ("contract T { type U8 is uint8; enum E { A, B, C } function f(U8 u, E x) public { " ++ b ++ " } }")

end Accepted

namespace Refused

/-- The builtin operators on `u : U8`, on `s : I8` for `-` and on `t : Flag` for `!`, and the
implicit and explicit conversions of `u`. -/
def uses : List (Syn .expr) :=
  let u : Syn .expr := .ident "u"
  [.addSub .add u u, .addSub .sub u u, .mulDivMod .mul u u, .mulDivMod .div u u, .mulDivMod .mod u u,
    .exp u u, .exp (num 2) u, .bitAnd u u, .bitOr u u, .bitXor u u, .shift .shl u (num 1),
    .shift .shr u (num 1), .equality .eq u u, .equality .ne u u, .order .lt u u, .order .gt u u,
    .order .le u u, .order .ge u u, .unaryPrefix .neg (.ident "s"), .unaryPrefix .bitNot u,
    .unaryPrefix .not (.ident "t"), .unaryPrefix .inc u, .unaryPrefix .dec u, .unarySuffix .inc u,
    .unarySuffix .dec u, .assign .add u u, .assign .bitAnd u u, .assign .assign u (num 5),
    .assign .assign u (.ident "k"), .assign .assign (.ident "k") u, .assign .assign u (.ident "b"),
    call (.ident "U8") (num 5), call (.elemType (.int false 8 (by decide)) (by decide)) u]

/-- As solc: none of them has a type, so none is a program. -/
theorem no_builtin : ∀ e ∈ uses, ∀ τ, ¬ HasType Γ e τ := by
  have h : uses.all (fun e => (Frontend.Static.inferTys Γ e).isEmpty) = true := by decide +kernel
  intro e he τ ⟨t⟩
  have h0 := List.isEmpty_iff.mp (List.all_eq_true.mp h e he)
  have ht := Frontend.Static.typed_complete t
  rw [h0] at ht
  cases ht

/-- `wrap` takes what converts implicitly to `uint8`, and `unwrap` a `U8`. -/
theorem wrap :
    let wrapped (a : Syn .expr) := Frontend.Static.udvtTys Γ unit (call (.member (.ident "U8") "wrap") a)
    let unwrapped (a : Syn .expr) := Frontend.Static.udvtTys Γ unit (call (.member (.ident "U8") "unwrap") a)
    (wrapped (num 255)).length = 1 ∧ (wrapped (.ident "k")).length = 1 ∧
    wrapped (num 256) = [] ∧ wrapped (.ident "u") = [] ∧ wrapped (.ident "s") = [] ∧
    (unwrapped (.ident "u")).length = 1 ∧ unwrapped (.ident "b") = [] ∧ unwrapped (.ident "k") = [] := by
  decide +kernel

-- A user type as a condition, an index, and a key of another user type, with controls.
#guard refuses "if (u) r = 1;"
#guard refuses "uint[3] memory a; r = a[u];"
#guard answer "uint[3] memory a; r = a[n];" [0, 1, 1] == some (ret 0)
#guard refuses "r = m[u];" "mapping(B2 => uint) m;"
#guard refuses "r = m[5];" "mapping(U8 => uint) m;"
#guard answer "r = m[u];" [0, 5, 1] "mapping(U8 => uint) m;" == some (ret 0)
-- Limits: `elaborate` refuses these though solc accepts them.
#guard ["u = U8.wrap(5);", "n = U8.unwrap(u);", "x = E.B;", "n = uint(type(E).max);",
  "n = uint(type(E).min);", "n = type(uint).max;", "n = type(uint).min;"].all refuses

/-- A file with a type, a pure function on it and one `using` directive. -/
def file (ty sig dir : String) : String := ty ++ " function g(" ++ sig ++ " { return a; } " ++ dir

def bindings (s : String) : Option Bool :=
  (Frontend.Checked.parse s.toUTF8.toList).toOption.map fun u => Frontend.Static.usingOpsB u.env u

def good := "T a, T b) pure returns (T)"
#guard bindings (file "type T is uint8;" good "using {g as +} for T global;") == some true
#guard refusesText (file "type T is uint8;" good "using {g as +} for T global;" ++
  " contract C { function f(T a) public { a = a + a; } }")
#guard accepts (file "type T is uint8;" good "using {g as +} for T global;" ++
  " contract C { function f(T a) public { a = a; } }")
#guard [file "type T is uint8;" good "using {g as +} for T;",
  file "type T is uint8;" "T a, T b) view returns (T)" "using {g as +} for T global;",
  file "type T is uint8;" "T a, uint8 b) pure returns (T)" "using {g as +} for T global;",
  file "type T is uint8;" good "using {g as ==} for T global;",
  file "enum T { A }" good "using {g as +} for T global;"].all fun s => bindings s == some false

end Refused

namespace Follows

/-- Keys of a user type and of an enum: `7`, `8` and the default of an absent key. -/
def keys : Bool := answer "m[u] = 7; k[x] = 8; r = m[u] * 100 + k[x] * 10 + k[E(2)];" [0, 5, 1]
  "mapping(U8 => uint) m; mapping(E => uint) k;" == some (ret 780)
#guard keys

/-- A write to an enum leaves the user types declared beside it, and so does its deletion: each is
read after either. -/
def neighbours : Bool := (["s1", "s3"].all fun v =>
    let read := "if (abi.encode(" ++ v ++ ")[31] == 0xff) r += 1; "
    answer ("s1 = u; s2 = x; s3 = u; s2 = E(2); " ++ read ++ "delete s2; r *= 10; " ++ read)
      [0, 255, 1] "U8 s1; E s2; U8 s3;" == some (ret 11)) &&
  answer "s1 = u; s2 = x; s3 = u; r = uint(s2);" [0, 255, 2] "U8 s1; E s2; U8 s3;" == some (ret 2)
#guard neighbours

/-- The selector is that of `f(uint256,uint8,uint8)` (`answer` calls it), `abi.encode` takes a word,
and a word above the underlying type or the last member reverts without data, in `abi.decode` and
at the call. -/
def abi : Bool := answer "r = abi.encode(u, x).length;" [0, 5, 1] == some (ret 64) &&
  answer "u = abi.decode(abi.encode(n), (U8)); r = 1;" [255, 5, 1] == some (ret 1) &&
  answer "u = abi.decode(abi.encode(n), (U8)); r = 1;" [256, 5, 1] == some (.revert []) &&
  answer "x = abi.decode(abi.encode(n), (E)); r = 1 + uint(x);" [2, 5, 1] == some (ret 3) &&
  answer "x = abi.decode(abi.encode(n), (E)); r = 1;" [3, 5, 1] == some (.revert []) &&
  answer "r = 1;" [0, 256, 1] == some (.revert []) && answer "r = 1;" [0, 5, 3] == some (.revert [])
#guard abi

/-- Every conversion of an integer outside the members panics, and no other one does. -/
theorem enum_panics {D : Layout} (d : DeclName) (x : Int) :
    enumOfInt (D := D) d x = panic .enumConv ↔ ¬ (0 ≤ x ∧ x.toNat < D.enumSize d) := by
  unfold enumOfInt
  split
  · exact ⟨(nomatch ·), fun h => absurd ‹_› h⟩
  · exact ⟨fun _ => ‹_›, fun _ => rfl⟩

theorem panic_code : PanicCode.enumConv.code = 0x21 := rfl
#guard answer "x = E(n); r = uint(x);" [2, 5, 1] == some (ret 2)
#guard answer "x = E(n); r = uint(x);" [3, 5, 1] == some panicked
#guard answer "unchecked { x = E(n); } r = uint(x);" [2 ^ 256 - 1, 5, 1] == some panicked
#guard answer "int8 i = -1; x = E(i); r = uint(x);" [0, 5, 1] == some panicked

def enum_default : Bool := answer "E y; r = uint(y);" [0, 5, 1] == some (ret 0) &&
  answer "delete x; r = uint(x);" [0, 5, 2] == some (ret 0)
#guard enum_default

def enum_compare : Bool :=
  let compare (y : String) (n : Nat) := answer ("E y = E(" ++ y ++
    "); if (x < y) r += 1; if (x == y) r += 10; if (x > y) r += 100;") [0, 5, 1] == some (ret n)
  compare "0" 100 && compare "1" 10 && compare "2" 1
#guard enum_compare

end Follows

namespace Core

def C : Contract := contract!{
  enum E { A, B, C }
  E e;
  mapping(E => uint) k;
  function conv(uint n) public returns (E r) { r = E(n); }
  function pack(E x) public returns (uint r) { r = abi.encodePacked(x).length; }
}

def halts {Δ : Solidity.Ctx} (P : Prog C [] Δ) : Option THalt :=
  (Prog.run (State.ofStorage (Storage.init C)) P).halt?

theorem out_of_range : halts (sol[C]{ uint r = conv(3); }) = some .panic ∧
    halts (sol[C]{ uint r = conv(2); assert(r == 2); }) = none := by decide +kernel

theorem bounds : halts (sol[C]{ E x; assert(x == E.A && e == E.A); assert(type(E).min == E.A);
    assert(type(E).max == E.C); }) = none := by decide +kernel

theorem compare_delete : halts (sol[C]{
    E x = E.B; assert(x > E.A && x < E.C && x != E.C && x <= E.B && !(x >= E.C));
    e = E.C; k[E.C] = 5; k[e] = 6; assert(k[E(2)] == 6 && k[E.A] == 0);
    delete e; delete x; assert(e == E.A && x == E.A); }) = none := by decide +kernel

theorem enum_packed : halts (sol[C]{ uint r = pack(E.C); assert(r == 1); }) = none := by
  decide +kernel

end Core

-- The core has no user type: `type U8 is uint8;` does not parse as a member.
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let parses (s : String) := (Parser.runParserCategory env `term s).isOk
  unless parses "contract!{ uint z; }" && !parses "contract!{ type U8 is uint8; uint z; }" do
    throwError "the core's grammar of members has changed"

open Lean Elab Command in
run_elab do
  for target in [``Packed.user_type, ``Packed.underlying, ``Packed.culprit,
      ``Accepted.literal_out_of_range, ``Accepted.enum_to_signed, ``Accepted.delete_user,
      ``Refused.no_builtin, ``Refused.wrap, ``Follows.enum_panics, ``Follows.panic_code, ``Core.out_of_range,
      ``Core.bounds, ``Core.compare_delete, ``Core.enum_packed,
      ``Examples.Tactics.OperatorAliasesImport.legacy_numeric,
      ``Examples.Tactics.OperatorAliasesImport.legacy_unary,
      ``Examples.Tactics.OperatorAliasesImport.legacy_nominal,
      ``Examples.Tactics.OperatorAliasesImport.legacy_checkedBody] do
    let dependencies ← collectAxioms target
    unless dependencies.all (fun name =>
        [``propext, ``Classical.choice, ``Quot.sound].contains name) do
      throwError "unexpected logical dependencies for {target}: {dependencies}"

end Solidity.HuntUserValueTypes
