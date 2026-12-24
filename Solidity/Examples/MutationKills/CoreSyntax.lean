import Solidity.FreshNames
import Solidity.TypeGraph
import Solidity.Update

/-!
# Laws that kill the surviving core-syntax mutants

Each theorem states a property of a definition in `Update.lean`,
`KeySort.lean`, `TypeGraph.lean`, `FreshNames.lean` or `AST.lean` that a small
change of that definition breaks while the modules using it still check.  The
docstring names the definition.
-/

namespace Solidity.MutationKills.CoreSyntax

open Semantics

/-! ## Updates -/

/-- `IntOp.quote`: distinct ledger operators have distinct quotations. -/
theorem quote_injective (op op' : IntOp) (h : op.quote = op'.quote) : op = op' := by
  cases op <;> cases op' <;> first | rfl | (simp only [IntOp.quote, Lean.mkConst, Lean.Expr.const.injEq, Lean.Name.str.injEq,
      String.reduceEq, and_false, and_true] at h)

/-! ## KeY sorts -/

/-- `KeySort.isBase`: the base sorts are exactly the ones a KeY name denotes. -/
theorem isBase_iff (s : KeySort) : s.isBase = true ↔ ∃ n, KeySort.ofName n = some s := by
  constructor
  · exact fun h => ⟨s.name, KeySort.ofName_name s h⟩
  · rintro ⟨n, h⟩
    unfold KeySort.ofName at h
    split at h <;> first | (cases h; rfl) | cases h

/-- `KeySort.name`: a mapping sort is spelled key first, as `MappingSort` does. -/
theorem mapping_name (k v : KeySort) :
    (KeySort.mapping k v).name = "mapping(" ++ k.name ++ " => " ++ v.name ++ ")" := rfl

/-- `KeySort.closureFuel`: one step reaches exactly the declared supersorts. -/
theorem closure_one (a : KeySort) : KeySort.closureFuel 1 a = a.parents := by
  cases a <;> rfl

/-! ## Recursive struct graphs -/

/-- `TypeGraph.Ty.toStr`: a fixed-size array is spelled with its own length. -/
theorem graph_fixed_toStr {n : Nat} (names : Fin n → Name) (E : TypeGraph.Ty n)
    (m : TypeGraph.FixedSize) :
    (TypeGraph.Ty.fixed E m).toStr names = E.toStr names ++ "[" ++ toString m.val ++ "]" := rfl

/-- `TypeGraph.Field.name`: a member position's name is declared at its type. -/
theorem field_name_mem {n : Nat} {fs : List (Name × TypeGraph.Ty n)} {T : TypeGraph.Ty n}
    (p : TypeGraph.Field fs T) : (p.name, T) ∈ fs := by
  induction p with
  | here => exact .head _
  | there p ih => exact .tail _ ih

/-! ## Fresh names -/

/-- `FreshNames.reserved`: against every contract, an alias table that takes a
name of the specification language is reported. -/
theorem spec_word_clashes (n : String) (hn : n ∈ ["old", "oldNet", "result"]) (C : Contract)
    (d : String) : FreshNames.clashes C [(n, d)] ≠ [] := by
  have hr : FreshNames.reserved.contains n = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl <;> decide
  intro h
  simp only [FreshNames.clashes, List.filterMap_cons, List.filterMap_nil, hr, Bool.true_or,
    if_true] at h
  split at h
  · rename_i heq
    repeat' (split at heq)
    all_goals cases heq
  · cases h

/-! ## Types -/

/-- `PrimTy.ofName?`: `uint256` is `uint` and `int256` is `int`. -/
theorem ofName_wide (p : PrimTy) (h : p.isNumeric = true) :
    PrimTy.ofName? (p.toStr ++ "256") = some p := by
  cases p <;> first | rfl | cases h

/-- `FixedCopy.ofTarget`: `T[n]` copies into `T[m]` exactly when it fits,
equal lengths included. -/
theorem fixed_copy_iff (E : Ty) (n m : Nat) :
    (FixedCopy.ofTarget E n (.fixed E m)).isSome = true ↔ n ≤ m := by
  by_cases h : n ≤ m <;> simp only [FixedCopy.ofTarget, ↓reduceDIte, h, Option.isSome_some,
    Option.isSome_none, Bool.false_eq_true]

/-- `Ty.elemIsMapping` does not depend on whether the array's length is fixed. -/
theorem elemIsMapping_fixed (E : Ty) (n : Nat) :
    (Ty.fixed E n).elemIsMapping = (Ty.array E).elemIsMapping := rfl

/-- `Ty.elemIsPrim` does not depend on whether the array's length is fixed. -/
theorem elemIsPrim_fixed (E : Ty) (n : Nat) :
    (Ty.fixed E n).elemIsPrim = (Ty.array E).elemIsPrim := rfl

/-- `RefTy.allowsMemory`: a type may live in memory unless it is a mapping
or an array, at any depth, of one; a struct's members are not looked at. -/
theorem allowsMemory_eq (T : Ty) : T.allowsMemory = T.mapFreeWith (fun _ => true) := by
  match T with
  | .prim _ | .ref (.struct _) | .ref (.mapping ..) => rfl
  | .ref (.array e) => exact allowsMemory_eq e
  | .ref (.fixed e _) => exact allowsMemory_eq e

/-- `tyHasMapping`: a fixed-size array holds a mapping when its element does. -/
theorem hasMapping_fixed (T : Ty) (n : Nat) :
    tyHasMapping (.fixed T n) = tyHasMapping T := by
  simp only [tyHasMapping]

/-- `Ty.defaultOkS`: a fixed-size array's default is as well-formed as its element's. -/
theorem defaultOk_fixed (E : Ty) (n : Nat) : (Ty.fixed E n).defaultOkS = E.defaultOkS := rfl

/-- `RefTy.keySort`: a mapping's key sort is the sort of its key type. -/
theorem mapping_keySort (m : Bool) (K : PrimTy) (V : Ty) :
    (Ty.mapping K V).keySort m = .mapping ((Ty.prim K).keySort false) (V.keySort false) := by
  cases K <;> rfl

/-! ## The struct table -/

/-- `structRank`: a table struct ranks one above its highest member. -/
theorem table_rank : ∀ s ∈ defaultOkStructs,
    structRank s = fieldsRank (structDef s) + 1 := by decide

/-- `structRankCap`: no struct, of the table or spelled, ranks above 16. -/
theorem structRank_le (s : Name) : structRank s ≤ 16 := by
  unfold structRank; split <;> first | decide | exact Nat.min_le_right _ _

/-- `encRank`: a fixed-size array suffix raises a spelled rank by one, up to the cap. -/
theorem encRank_bracket (s : Name) : encRank (s ++ "[3]") = min (encRank s + 1) 16 := by
  have one : ("[3]".data.filter fun c => c == '{' || c == '[').length = 1 := by decide
  simp only [encRank, structRankCap, String.data_append, List.filter_append,
    List.length_append, one]
  omega

/-- `mapFreeStructs`: a table struct is listed exactly when no member holds a mapping. -/
theorem table_mapFree : ∀ s ∈ defaultOkStructs,
    structMapFree s = (structDef s).all (·.2.mapFree) := by decide

/-- `dupKey?` finds no repeated member exactly when the names are distinct. -/
theorem dupKey_none_iff (fs : List (Name × Ty)) :
    dupKey? fs = none ↔ nodupKeysB fs = true := by
  have look : ∀ (k : Name) (l : List (Name × Ty)),
      (lookupBy k l).isNone = !l.any (·.1 == k) := by
    intro k l
    induction l with
    | nil => rfl
    | cons r l ih =>
      obtain ⟨k', T⟩ := r
      by_cases h : k = k'
      · subst h; simp only [lookupBy, ↓reduceIte, Option.isNone_some, List.any_cons, BEq.rfl,
          Bool.true_or, Bool.not_true]
      · have h' : ¬ k' = k := fun e => h e.symm
        simp only [lookupBy, h, if_false, ih, List.any_cons, beq_eq_false_iff_ne.mpr h',
          Bool.false_or]
  induction fs with
  | nil => simp only [dupKey?, nodupKeysB]
  | cons r l ih =>
    obtain ⟨k, T⟩ := r
    simp only [dupKey?, nodupKeysB, look]
    cases l.any (·.1 == k) <;> simp only [Bool.false_eq_true, ↓reduceIte, ih, Bool.not_false,
      Bool.true_and, reduceCtorEq, Bool.not_true, Bool.false_and]

/-! ## Spelled structs -/

/-- `StructEnc.isIdChar`: Solidity's identifier characters, `$` included. -/
theorem isIdChar_iff (c : Char) :
    StructEnc.isIdChar c = true ↔ c.isAlphanum = true ∨ c = '_' ∨ c = '$' := by
  simp only [StructEnc.isIdChar, Bool.or_eq_true, beq_iff_eq, or_assoc]

/-- `StructEnc.digits` splits its input and loses no character. -/
theorem digits_append (cs : List Char) :
    (StructEnc.digits cs).1 ++ (StructEnc.digits cs).2 = cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    unfold StructEnc.digits
    split
    · exact congrArg (c :: ·) ih
    · rfl

/-- `StructEnc.block`: a member list with a nested struct ends at its own brace. -/
theorem block_nested (cs : List Char) :
    StructEnc.block 0 ("a:P{x:uint};b:bool}".data ++ cs) =
      some ("a:P{x:uint};b:bool}".data, cs) := rfl

/-- `StructEnc.primOf`: `int8` to `int256` are all signed. -/
theorem primOf_int : ∀ k < 32,
    StructEnc.primOf ("int".data ++ (toString (8 * (k + 1))).data) = some .int := by
  decide +kernel

/-- `StructEnc.closeParen`: a nested parameter list does not close the outer one. -/
theorem closeParen_nested (cs : List Char) :
    StructEnc.closeParen 0 ("uint,(bool))".data ++ cs) = some cs := rfl

/-- `StructEnc.fnRest`: a function type without a `returns` clause is read whole. -/
theorem fnRest_void (cs : List Char)
    (h : StructEnc.dropPrefix? "returns(".data cs = none) :
    StructEnc.fnRest (")external".data ++ cs) = some cs := by
  change (match StructEnc.dropPrefix? "returns(".data cs with
    | some r => StructEnc.closeParen 0 r
    | none => some cs) = some cs
  rw [h]

/-- `StructEnc.hashKey?`: a `bytes` mapping key is hashed as a `string` one is. -/
theorem hashKey_bytes (cs : List Char) :
    StructEnc.hashKey? ("bytes=>".data ++ cs) = StructEnc.hashKey? ("string=>".data ++ cs) := rfl

/-- `StructEnc.suffixes`: `[]` after a type makes its dynamic array. -/
theorem suffixes_dynamic (k : Nat) (T : Ty) (cs : List Char) :
    StructEnc.suffixes (k + 1) T ("[]".data ++ cs) = StructEnc.suffixes k (.array T) cs := rfl

/-- `StructEnc.narrowWidth`: of `uint8` to `uint256`, all but `uint256` are narrow. -/
theorem narrowWidth_uint : ∀ k < 32,
    StructEnc.narrowWidth ("uint".data ++ (toString (8 * (k + 1))).data) =
      if k < 31 then some (8 * (k + 1)) else none := by decide +kernel

/-- `StructEnc.valueRowsOf`: an address is 160 bits, counted in bytes. -/
theorem address_bytes : StructEnc.valueRowsOf "address".data = [("#address", 160 / 8)] := by
  decide

/-! ## Operators -/

/-- `ModOp.toStr` spells the name `ModOp.ofName?` reads. -/
theorem modOp_roundTrip (op : ModOp) : ModOp.ofName? op.toStr = some op := by
  cases op <;> decide

/-- `BinOp.all`: every operator is read back from its spelling. -/
theorem binOp_roundTrip (op : BinOp) : BinOp.ofSym? op.sym = some op := by
  cases op <;> decide

/-! ## Axioms -/

/-- info: 'Solidity.MutationKills.CoreSyntax.quote_injective' depends on axioms: [propext] -/
#guard_msgs in #print axioms quote_injective
/-- info: 'Solidity.MutationKills.CoreSyntax.isBase_iff' does not depend on any axioms -/
#guard_msgs in #print axioms isBase_iff
/-- info: 'Solidity.MutationKills.CoreSyntax.mapping_name' does not depend on any axioms -/
#guard_msgs in #print axioms mapping_name
/-- info: 'Solidity.MutationKills.CoreSyntax.closure_one' does not depend on any axioms -/
#guard_msgs in #print axioms closure_one
/-- info: 'Solidity.MutationKills.CoreSyntax.graph_fixed_toStr' does not depend on any axioms -/
#guard_msgs in #print axioms graph_fixed_toStr
/-- info: 'Solidity.MutationKills.CoreSyntax.field_name_mem' does not depend on any axioms -/
#guard_msgs in #print axioms field_name_mem
/-- info: 'Solidity.MutationKills.CoreSyntax.spec_word_clashes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms spec_word_clashes
/-- info: 'Solidity.MutationKills.CoreSyntax.ofName_wide' does not depend on any axioms -/
#guard_msgs in #print axioms ofName_wide
/-- info: 'Solidity.MutationKills.CoreSyntax.fixed_copy_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms fixed_copy_iff
/-- info: 'Solidity.MutationKills.CoreSyntax.elemIsMapping_fixed' does not depend on any axioms -/
#guard_msgs in #print axioms elemIsMapping_fixed
/-- info: 'Solidity.MutationKills.CoreSyntax.elemIsPrim_fixed' does not depend on any axioms -/
#guard_msgs in #print axioms elemIsPrim_fixed
/-- info: 'Solidity.MutationKills.CoreSyntax.allowsMemory_eq' does not depend on any axioms -/
#guard_msgs in #print axioms allowsMemory_eq
/-- info: 'Solidity.MutationKills.CoreSyntax.hasMapping_fixed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms hasMapping_fixed
/-- info: 'Solidity.MutationKills.CoreSyntax.defaultOk_fixed' depends on axioms: [propext] -/
#guard_msgs in #print axioms defaultOk_fixed
/-- info: 'Solidity.MutationKills.CoreSyntax.mapping_keySort' does not depend on any axioms -/
#guard_msgs in #print axioms mapping_keySort
/-- info: 'Solidity.MutationKills.CoreSyntax.table_rank' depends on axioms: [propext] -/
#guard_msgs in #print axioms table_rank
/-- info: 'Solidity.MutationKills.CoreSyntax.structRank_le' depends on axioms: [propext] -/
#guard_msgs in #print axioms structRank_le
/-- info: 'Solidity.MutationKills.CoreSyntax.encRank_bracket' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms encRank_bracket
/-- info: 'Solidity.MutationKills.CoreSyntax.table_mapFree' depends on axioms: [propext] -/
#guard_msgs in #print axioms table_mapFree
/-- info: 'Solidity.MutationKills.CoreSyntax.dupKey_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dupKey_none_iff
/-- info: 'Solidity.MutationKills.CoreSyntax.isIdChar_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms isIdChar_iff
/-- info: 'Solidity.MutationKills.CoreSyntax.digits_append' does not depend on any axioms -/
#guard_msgs in #print axioms digits_append
/-- info: 'Solidity.MutationKills.CoreSyntax.block_nested' does not depend on any axioms -/
#guard_msgs in #print axioms block_nested
/-- info: 'Solidity.MutationKills.CoreSyntax.primOf_int' does not depend on any axioms -/
#guard_msgs in #print axioms primOf_int
/-- info: 'Solidity.MutationKills.CoreSyntax.closeParen_nested' does not depend on any axioms -/
#guard_msgs in #print axioms closeParen_nested
/-- info: 'Solidity.MutationKills.CoreSyntax.fnRest_void' does not depend on any axioms -/
#guard_msgs in #print axioms fnRest_void
/-- info: 'Solidity.MutationKills.CoreSyntax.hashKey_bytes' does not depend on any axioms -/
#guard_msgs in #print axioms hashKey_bytes
/-- info: 'Solidity.MutationKills.CoreSyntax.suffixes_dynamic' does not depend on any axioms -/
#guard_msgs in #print axioms suffixes_dynamic
/-- info: 'Solidity.MutationKills.CoreSyntax.narrowWidth_uint' does not depend on any axioms -/
#guard_msgs in #print axioms narrowWidth_uint
/-- info: 'Solidity.MutationKills.CoreSyntax.address_bytes' does not depend on any axioms -/
#guard_msgs in #print axioms address_bytes
/-- info: 'Solidity.MutationKills.CoreSyntax.modOp_roundTrip' does not depend on any axioms -/
#guard_msgs in #print axioms modOp_roundTrip
/-- info: 'Solidity.MutationKills.CoreSyntax.binOp_roundTrip' does not depend on any axioms -/
#guard_msgs in #print axioms binOp_roundTrip

end Solidity.MutationKills.CoreSyntax
