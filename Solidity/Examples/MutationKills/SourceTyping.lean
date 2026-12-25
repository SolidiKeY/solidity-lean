import Solidity.Source.Infer

/-!
# Mutation kills: Source types and type inference

Each theorem states a property of a definition of `Source/Types.lean`,
`Source/ExpressionTyping.lean`, `Source/LibraryTyping.lean` or `Source/Infer.lean` that fails
under a one-change mutant of that definition, although every `Solidity/Source` module naming
the definition still checked under it (mutation run of the protocol in
`docs/audits/direction-tools/mutation-run/`).
-/

namespace Solidity.Examples.MutationKills.SourceTyping
open Solidity.Source

variable (B : DeclName → DeclName → Bool) (M : DeclName → Bool)

/-- Moving an array moves its element type too. -/
theorem nested_withLoc (l l₁ l₂ : DataLoc) (τ : STy) (n m : Option Nat) :
    (STy.array l₁ (.array l₂ τ n) m).withLoc l = .array l (.array l (τ.withLoc l) n) m := by
  simp only [STy.withLoc]

/-- An array of arrays of mappings is not copied from storage to memory. -/
theorem mapping_array_not_copied (l : DataLoc) (k v : STy) (n m : Option Nat) :
    (STy.array .storage (.array l (.mapping k v) m) n).implicit B M
      (.array .memory (.array .memory (.mapping k v) m) n) = false :=
  Bool.and_false _

/-- `address` does not convert to `address payable`. -/
theorem address_not_payable : (STy.address false).implicit B M (.address true) = false := rfl

/-- `bytesN` converts implicitly to `bytesM` exactly when it is not wider. -/
theorem fixedBytes_implicit (n m : Nat) (h : 1 ≤ n ∧ n ≤ 32) (h' : 1 ≤ m ∧ m ≤ 32) :
    (STy.fixedBytes n h).implicit B M (.fixedBytes m h') = decide (n ≤ m) := rfl

/-- A string literal converts to `bytesN` exactly when it has at most `N` bytes. -/
theorem stringLit_implicit (s : List UInt8) (n : Nat) (h : 1 ≤ n ∧ n ≤ 32) :
    (STy.stringLit s).implicit B M (.fixedBytes n h) = decide (s.length ≤ n) := rfl

/-- A signed integer is not converted to an unsigned one of another width, even explicitly. -/
theorem signed_not_explicit_unsigned {a b : IntTy} (ha : a.signed = true) (hb : b.signed = false)
    (h : a.bits ≠ b.bits) : (STy.int a).explicit B M (.int b) = false := by
  change (a.implicit b || (a.signed == b.signed || a.bits == b.bits)) = false
  simp [IntTy.implicit, ha, hb, h]

/-- Among `bytesN`, exactly `bytes20` converts explicitly to `address`. -/
theorem bytes_explicit_address (n : Nat) (h : 1 ≤ n ∧ n ≤ 32) :
    (STy.fixedBytes n h).explicit B M (.address false) = (n == 20) := rfl

/-- A literal converts explicitly to `address` only when it fits 160 bits. -/
theorem rational_explicit_address (q : Q) :
    (STy.rational q).explicit B M (.address false) = decide (q.FitsInt IntTy.u160) := rfl

/-- A negative literal does not convert to an enum. -/
theorem rational_explicit_enum (q : Q) (d : DeclName) :
    (STy.rational q).explicit B M (.enum d) = (q.isInt && decide (0 ≤ q.toInt)) := rfl

/-- Only an unsigned integer of the same width converts explicitly to `bytesN`. -/
theorem int_explicit_bytes (a : IntTy) (n : Nat) (h : 1 ≤ n ∧ n ≤ 32) :
    (STy.int a).explicit B M (.fixedBytes n h) = (!a.signed && a.bits == 8 * n) := rfl

/-- `int256` does not convert explicitly to an unsigned fixed-point type of the same width. -/
theorem int256_not_explicit_ufixed :
    (STy.int ⟨true, 256, by decide⟩).explicit B M (.fixed ⟨false, 256, 0, by decide⟩) = false := rfl

/-- The compiler-style fixed-point conversion never reduces the bit width. -/
theorem fixed_solcImplicit_bits {t t' : FixTy} (h : t.solcImplicit t' = true) :
    t.bits ≤ t'.bits := by
  simp only [FixTy.solcImplicit, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.2

/-- An integer is a shift amount or an exponent only when it is unsigned. -/
theorem int_isAmount (t : IntTy) : (STy.int t).isAmount = !t.signed := rfl

/-- An integer is an index only when it is unsigned. -/
theorem int_isIndex (t : IntTy) : (STy.int t).isIndex = !t.signed := rfl

/-- The literal index `n` is outside an array of length `n`. -/
theorem length_not_inBounds (n : Nat) : inBounds (.rational (Q.ofInt n)) (some n) = false := by
  simp [inBounds, Q.ofInt_toInt]

/-- The length of a `bytesN` is a `uint8`. -/
theorem fixedBytes_lengthTy (n : Nat) (h : 1 ≤ n ∧ n ≤ 32) :
    (STy.fixedBytes n h).lengthTy = some (.int IntTy.u8) := rfl

/-- `ripemd160` returns `bytes20`. -/
theorem ripemd160_ty : Builtin.ripemd160.callTy B M [.bytes .memory] = some .bytes20 := rfl

/-- The recovery identifier of `ecrecover` must convert to `uint8`. -/
theorem ecrecover_v {σ : STy} (h : σ.implicit B M (.int IntTy.u8) = false) :
    Builtin.ecrecover.callTy B M [.bytes32, σ, .bytes32, .bytes32] = none := by
  simp [Builtin.callTy, h]

/-- `addmod` refuses the literal modulus `0`. -/
theorem addmod_zero (x y : STy) :
    Builtin.addmod.callTy B M [x, y, .rational (Q.ofInt 0)] = none := by
  simp [Builtin.callTy, STy.isZeroConst, Q.ofInt]

/-- A mapping local needs an initial value. -/
theorem mapping_needs_init (k v : STy) : locOK (.mapping k v) (some .storage) false = false := rfl

/-- A storage pointer needs an initial value. -/
theorem storage_pointer_needs_init {τ : STy} (h : τ.isRef = true) :
    locOK τ (some .storage) false = false := by
  cases τ <;> first | rfl | cases h

/-- The element type of a one-element array literal is the mobile type of its element. -/
theorem commonOf_single (σ : STy) : STy.commonOf B M σ [] = some σ.mobile := rfl

/-- `new bytes(n)` makes a memory value only. -/
theorem bytes_newable (l : DataLoc) : (STy.bytes l).newable = (l == .memory) := by cases l <;> rfl

/-- The largest `uint256` literal has a mobile type, `uint256`. -/
theorem max_uint256_mobile :
    (STy.rational (Q.ofInt (2 ^ 256 - 1))).mobile = .int IntTy.u256 := by
  have h : (Q.ofInt (2 ^ 256 - 1)).mobileInt? = some IntTy.u256 := by decide +kernel
  simp only [STy.mobile, h]

/-- An address decoded by `abi.decode` is payable. -/
theorem address_payableTop (p : Bool) : (STy.address p).payableTop = .address true := rfl

/-- Booleans are not ordered. -/
theorem bool_not_ordered : STy.bool.isOrdered = false := rfl

/-- A `bytesN` selector argument of `abi.encodeWithSelector` has at most 4 bytes. -/
theorem selector_bytes4 (n : Nat) (h : 1 ≤ n ∧ n ≤ 32) :
    AbiKind.encodeWithSelector.argsOK B M [.fixedBytes n h] = decide (n ≤ 4) :=
  Bool.and_true _

/-- The first argument of `abi.encodeWithSignature` is a string. -/
theorem signature_stringy (σ : STy) :
    AbiKind.encodeWithSignature.argsOK B M [σ] = σ.isStringy := by
  simp [AbiKind.argsOK]

/-- Only external function values are ABI-encoded. -/
theorem fn_abiArg (e : Bool) (ps rs : List STy) (m : Option Mutability) :
    (STy.fn e ps rs m).abiArg = e := rfl

/-- The literal `0` is not an array length. -/
theorem zero_arrayLen : arrayLen (.some (.lit (.num (.dec 0 0 0)))) = none := rfl

/-- `abi.decode` reads a `bytes` value from every data location. -/
theorem bytes_decodeSrc (l : DataLoc) : (STy.bytes l).decodeSrc = true := by cases l <;> rfl

/-- A mapping is a storage reference. -/
theorem mapping_storageRef (k v : STy) : (STy.mapping k v).storageRef = true := rfl

/-- The results of a library call that crosses the boundary are value types. -/
theorem library_results {ps rs : List STy} (h : libraryBoundary ps rs = true) :
    rs.all STy.isValue = true := by
  simp only [libraryBoundary, Bool.and_eq_true] at h
  exact h.2

/-- An external function is not called by its bare name. -/
theorem external_not_callable {d : Decl} (h : d.fnVis = some .external) (s : Option String) :
    d.callableFrom s = false := by simp only [Decl.callableFrom, h]

/-! ## Inside a contract -/

/-- `uint256` as written. -/
def uintT : Syn .typeName := .elem (.int false 256 (by decide))

/-- A contract `K` with a struct `S` and a public function `p`. -/
def unitK : Syn .unit :=
  .unit (.cons (.contract false "K" .none .nil
    (.cons (.struct "S" (.structMember uintT "x") .nil)
    (.cons (.function (.ident "p") .nil (some .pub) none .nil false none .nil (.some (.block .nil)))
      .nil))) .nil)

/-- The operand `a`. -/
def a : Syn .expr := .ident "a"

/-- Inside `K`, in a function returning `uint256`, with one local of each type used below. -/
def Γ : Ctx :=
  { env := unitK.env, scope := some "K",
    locals := [("a", .int IntTy.u256), ("b", .bool), ("h", .bytes32), ("to", .address true)],
    rets := [.int IntTy.u256] }

/-- A public function is among the functions called from outside. -/
theorem public_extFunctions : (unitK.env.extFunctions ⟨none, "K"⟩ "p").length = 1 := by
  decide +kernel

/-- A struct is not a mapping key. -/
theorem struct_not_key : (unitK.env.keyTy (some "K") (.path ⟨"S", []⟩)).isNone = true := by
  decide +kernel

/-- `a / a` is inferred. -/
theorem div_inferred : (Typed.infer Γ (.mulDivMod .div a a)).isSome = true := by decide +kernel

/-- `to.send(a)` is inferred. -/
theorem send_inferred : (Typed.infer Γ (.call (.member (.ident "to") "send")
    (.positional (.cons a .nil)))).isSome = true := by decide +kernel

/-- `h[a]` is inferred for a `bytes32` `h` and a `uint256` `a`. -/
theorem bytes32_index_inferred : (Typed.infer Γ (.index (.ident "h") (.some a))).isSome = true := by
  decide +kernel

/-- The valueless call `require(b)` is a loop post expression. -/
theorem post_require_inferred : (OptExpr.infer Γ (.some (.call (.ident "require")
    (.positional (.cons (.ident "b") .nil))))).isSome = true := by decide +kernel

/-- `return (a);` is inferred. -/
theorem return_paren_inferred :
    (StmtD.inferReturn (k := .body) Γ Γ.locals (.tuple (.some a) .nil)).isSome = true := by
  decide +kernel

/-- info: 'Solidity.Examples.MutationKills.SourceTyping.nested_withLoc' depends on axioms: [propext] -/
#guard_msgs in #print axioms nested_withLoc
/-- info: 'Solidity.Examples.MutationKills.SourceTyping.mapping_array_not_copied' does not depend on any axioms -/
#guard_msgs in #print axioms mapping_array_not_copied
/-- info: 'Solidity.Examples.MutationKills.SourceTyping.address_not_payable' does not depend on any axioms -/
#guard_msgs in #print axioms address_not_payable
/-- info: 'Solidity.Examples.MutationKills.SourceTyping.fixedBytes_implicit' does not depend on any axioms -/
#guard_msgs in #print axioms fixedBytes_implicit
/-- info: 'Solidity.Examples.MutationKills.SourceTyping.stringLit_implicit' does not depend on any axioms -/
#guard_msgs in #print axioms stringLit_implicit
/-- info: 'Solidity.Examples.MutationKills.SourceTyping.signed_not_explicit_unsigned' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms signed_not_explicit_unsigned
/-- info: 'Solidity.Examples.MutationKills.SourceTyping.bytes_explicit_address' does not depend on any axioms -/
#guard_msgs in #print axioms bytes_explicit_address
/-- info: 'Solidity.Examples.MutationKills.SourceTyping.rational_explicit_address' does not depend on any axioms -/
#guard_msgs in #print axioms rational_explicit_address
/-- info: 'Solidity.Examples.MutationKills.SourceTyping.rational_explicit_enum' does not depend on any axioms -/
#guard_msgs in #print axioms rational_explicit_enum
/-- info: 'Solidity.Examples.MutationKills.SourceTyping.int_explicit_bytes' does not depend on any axioms -/
#guard_msgs in #print axioms int_explicit_bytes
/-- info: 'Solidity.Examples.MutationKills.SourceTyping.int256_not_explicit_ufixed' does not depend on any axioms -/
#guard_msgs in #print axioms int256_not_explicit_ufixed
/-- info: 'Solidity.Examples.MutationKills.SourceTyping.fixed_solcImplicit_bits' depends on axioms: [propext] -/
#guard_msgs in #print axioms fixed_solcImplicit_bits
/-- info: 'Solidity.Examples.MutationKills.SourceTyping.int_isAmount' does not depend on any axioms -/
#guard_msgs in #print axioms int_isAmount
/-- info: 'Solidity.Examples.MutationKills.SourceTyping.int_isIndex' does not depend on any axioms -/
#guard_msgs in #print axioms int_isIndex
/-- info: 'Solidity.Examples.MutationKills.SourceTyping.length_not_inBounds' depends on axioms: [propext] -/
#guard_msgs in #print axioms length_not_inBounds
/-- info: 'Solidity.Examples.MutationKills.SourceTyping.fixedBytes_lengthTy' does not depend on any axioms -/
#guard_msgs in #print axioms fixedBytes_lengthTy
/-- info: 'Solidity.Examples.MutationKills.SourceTyping.ripemd160_ty' does not depend on any axioms -/
#guard_msgs in #print axioms ripemd160_ty
/-- info: 'Solidity.Examples.MutationKills.SourceTyping.ecrecover_v' depends on axioms: [propext] -/
#guard_msgs in #print axioms ecrecover_v
/-- info: 'Solidity.Examples.MutationKills.SourceTyping.addmod_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms addmod_zero
/-- info: 'Solidity.Examples.MutationKills.SourceTyping.mapping_needs_init' does not depend on any axioms -/
#guard_msgs in #print axioms mapping_needs_init
/-- info: 'Solidity.Examples.MutationKills.SourceTyping.storage_pointer_needs_init' does not depend on any axioms -/
#guard_msgs in #print axioms storage_pointer_needs_init
/-- info: 'Solidity.Examples.MutationKills.SourceTyping.commonOf_single' does not depend on any axioms -/
#guard_msgs in #print axioms commonOf_single
/-- info: 'Solidity.Examples.MutationKills.SourceTyping.bytes_newable' does not depend on any axioms -/
#guard_msgs in #print axioms bytes_newable
/-- info: 'Solidity.Examples.MutationKills.SourceTyping.max_uint256_mobile' depends on axioms: [propext] -/
#guard_msgs in #print axioms max_uint256_mobile
/-- info: 'Solidity.Examples.MutationKills.SourceTyping.address_payableTop' does not depend on any axioms -/
#guard_msgs in #print axioms address_payableTop
/-- info: 'Solidity.Examples.MutationKills.SourceTyping.bool_not_ordered' does not depend on any axioms -/
#guard_msgs in #print axioms bool_not_ordered
/-- info: 'Solidity.Examples.MutationKills.SourceTyping.selector_bytes4' does not depend on any axioms -/
#guard_msgs in #print axioms selector_bytes4
/-- info: 'Solidity.Examples.MutationKills.SourceTyping.signature_stringy' depends on axioms: [propext] -/
#guard_msgs in #print axioms signature_stringy
/-- info: 'Solidity.Examples.MutationKills.SourceTyping.fn_abiArg' does not depend on any axioms -/
#guard_msgs in #print axioms fn_abiArg
/-- info: 'Solidity.Examples.MutationKills.SourceTyping.zero_arrayLen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms zero_arrayLen
/-- info: 'Solidity.Examples.MutationKills.SourceTyping.bytes_decodeSrc' does not depend on any axioms -/
#guard_msgs in #print axioms bytes_decodeSrc
/-- info: 'Solidity.Examples.MutationKills.SourceTyping.mapping_storageRef' does not depend on any axioms -/
#guard_msgs in #print axioms mapping_storageRef
/-- info: 'Solidity.Examples.MutationKills.SourceTyping.library_results' depends on axioms: [propext] -/
#guard_msgs in #print axioms library_results
/-- info: 'Solidity.Examples.MutationKills.SourceTyping.external_not_callable' depends on axioms: [propext] -/
#guard_msgs in #print axioms external_not_callable
/-- info: 'Solidity.Examples.MutationKills.SourceTyping.public_extFunctions' does not depend on any axioms -/
#guard_msgs in #print axioms public_extFunctions
/-- info: 'Solidity.Examples.MutationKills.SourceTyping.struct_not_key' does not depend on any axioms -/
#guard_msgs in #print axioms struct_not_key
/-- info: 'Solidity.Examples.MutationKills.SourceTyping.div_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms div_inferred
/-- info: 'Solidity.Examples.MutationKills.SourceTyping.send_inferred' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms send_inferred
/-- info: 'Solidity.Examples.MutationKills.SourceTyping.bytes32_index_inferred' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms bytes32_index_inferred
/-- info: 'Solidity.Examples.MutationKills.SourceTyping.post_require_inferred' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms post_require_inferred
/-- info: 'Solidity.Examples.MutationKills.SourceTyping.return_paren_inferred' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms return_paren_inferred

end Solidity.Examples.MutationKills.SourceTyping
