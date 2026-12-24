import Solidity.FreshNames
import Solidity.TypeGraph
import Solidity.Update

/-!
# Laws that kill the surviving core-syntax mutants

Each theorem states a property of a definition in `Update.lean`,
`KeySort.lean`, `TypeGraph.lean`, `FreshNames.lean` or `AST.lean` that a small
change of that definition breaks.  The change went unnoticed by every dependent
module it was tried against, which is not all of them.  The docstring names the
definition.
-/

namespace Solidity.MutationKills.CoreSyntax

open Semantics

/-! ## Ledger operators -/

/-- `IntOp.quote`: distinct ledger operators have distinct quotations. -/
theorem quote_injective (op op' : IntOp) (h : op.quote = op'.quote) : op = op' := by
  cases op <;> cases op' <;> first
    | rfl
    | (simp only [IntOp.quote, Lean.mkConst, Lean.Expr.const.injEq, Lean.Name.str.injEq,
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

/-- `FreshNames.reserved`: an alias table that gives a fresh variable the name
`old`, `oldNet` or `result` is reported, against every contract. -/
theorem spec_word_clashes (n : String) (hn : n ∈ ["old", "oldNet", "result"]) (C : Contract)
    (base : FreshNames) (rows : FreshTable) (d : String) (hd : (n, d) ∈ rows) :
    FreshNames.clashes C rows base ≠ [] := by
  have hr : FreshNames.reserved.contains n = true := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
    rcases hn with rfl | rfl | rfl <;> decide
  intro h
  have h := List.filterMap_eq_nil_iff.mp h (n, d) hd
  simp only [hr, Bool.true_or, if_true] at h
  split at h
  · repeat' (split at h)
    all_goals cases h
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

/-- `encRank`: appending to a spelled struct's name adds a rank for each `{` and
`[` of the added text, up to the cap 16. -/
theorem encRank_append (s t : Name) : encRank (s ++ t) =
    min (encRank s + (t.data.filter fun c => c == '{' || c == '[').length) 16 := by
  simp only [encRank, structRankCap, String.data_append, List.filter_append,
    List.length_append]
  omega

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

/-- `StructEnc.block`: reading at a greater depth `d`, a member list closed by
its own `}` is passed over whole, and the reading goes on at `d`. -/
theorem block_deeper (d : Nat) (cs : List Char) : ∀ (e : Nat) (a r : List Char),
    StructEnc.block e cs = some (a, r) → StructEnc.block (e + d + 1) cs =
      (StructEnc.block d r).map fun p => (a ++ p.1, p.2) := by
  induction cs with
  | nil => intro e a r h; simp only [StructEnc.block, reduceCtorEq] at h
  | cons c cs ih =>
    intro e a r h
    have step : ∀ e', (match StructEnc.block e' cs with
        | some (a, b) => some (c :: a, b)
        | none => none) = some (a, r) →
        (match StructEnc.block (e' + d + 1) cs with
        | some (a, b) => some (c :: a, b)
        | none => none) = (StructEnc.block d r).map fun p => (a ++ p.1, p.2) := by
      intro e' h
      split at h
      · rename_i h'
        cases h
        rw [ih e' _ _ h']
        cases StructEnc.block d _ <;> rfl
      · cases h
    unfold StructEnc.block at h
    rw [StructEnc.block]
    by_cases ho : (c == '{') = true
    · simp only [ho, if_true] at h ⊢
      have := step (e + 1) h
      rwa [show e + 1 + d + 1 = e + d + 1 + 1 by omega] at this
    · by_cases hc : (c == '}') = true
      · simp only [ho, hc, if_true, Bool.false_eq_true, if_false] at h ⊢
        cases e with
        | zero =>
          cases h
          simp only [Nat.zero_add]
          cases StructEnc.block d cs <;> rfl
        | succ e =>
          have := step e h
          rwa [show e + d + 1 = e + 1 + d by omega] at this
      · simp only [ho, hc, Bool.false_eq_true, if_false] at h ⊢
        exact step e h

/-- `StructEnc.block`: a nested struct's braces do not close the outer list. -/
theorem block_nested {cs a r : List Char} (d : Nat) (h : StructEnc.block 0 cs = some (a, r)) :
    StructEnc.block d ('{' :: cs) =
      (StructEnc.block d r).map fun p => ('{' :: a ++ p.1, p.2) := by
  have hd := block_deeper d cs 0 a r h
  rw [Nat.zero_add] at hd
  change (match StructEnc.block (d + 1) cs with
    | some (a, b) => some ('{' :: a, b)
    | none => none) = _
  rw [hd]
  cases StructEnc.block d r <;> rfl

/-- `StructEnc.primOf`: `int8` to `int256` are all signed. -/
theorem primOf_int : ∀ k < 32,
    StructEnc.primOf ("int".data ++ (toString (8 * (k + 1))).data) = some .int := by
  decide +kernel

/-- `StructEnc.closeParen`: reading at a greater depth `d`, a parameter list
closed by its own `)` is passed over whole, and the reading goes on at `d`. -/
theorem closeParen_deeper (d : Nat) (cs : List Char) : ∀ (e : Nat) (r : List Char),
    StructEnc.closeParen e cs = some r →
      StructEnc.closeParen (e + d + 1) cs = StructEnc.closeParen d r := by
  induction cs with
  | nil => intro e r h; simp only [StructEnc.closeParen, reduceCtorEq] at h
  | cons c cs ih =>
    intro e r h
    unfold StructEnc.closeParen at h
    rw [StructEnc.closeParen]
    by_cases hc : (c == ')') = true
    · simp only [hc, if_true] at h ⊢
      cases e with
      | zero => cases h; simp only [Nat.zero_add]
      | succ e =>
        have := ih e r h
        rwa [show e + d + 1 = e + 1 + d by omega] at this
    · by_cases ho : (c == '(') = true
      · simp only [hc, ho, if_true, Bool.false_eq_true, if_false] at h ⊢
        have := ih (e + 1) r h
        rwa [show e + 1 + d + 1 = e + d + 1 + 1 by omega] at this
      · simp only [hc, ho, Bool.false_eq_true, if_false] at h ⊢
        exact ih e r h

/-- `StructEnc.closeParen`: a nested parameter list does not close the outer one. -/
theorem closeParen_nested {cs r : List Char} (d : Nat)
    (h : StructEnc.closeParen 0 cs = some r) :
    StructEnc.closeParen d ('(' :: cs) = StructEnc.closeParen d r := by
  have hd := closeParen_deeper d cs 0 r h
  rw [Nat.zero_add] at hd
  exact hd

/-- `StructEnc.fnRest`: an external function type without a `returns` clause is
read whole, whatever its parameters. -/
theorem fnRest_void {cs r : List Char}
    (hp : StructEnc.closeParen 0 cs = some ("external".data ++ r))
    (h : StructEnc.dropPrefix? "returns(".data r = none) :
    StructEnc.fnRest cs = some r := by
  unfold StructEnc.fnRest
  rw [hp]
  change (match StructEnc.dropPrefix? "returns(".data r with
    | some r => StructEnc.closeParen 0 r
    | none => some r) = some r
  rw [h]

/-- `StructEnc.dropPrefix?` succeeds exactly on the texts with that prefix. -/
theorem dropPrefix_iff (p cs r : List Char) :
    StructEnc.dropPrefix? p cs = some r ↔ cs = p ++ r := by
  induction p generalizing cs with
  | nil => simp only [StructEnc.dropPrefix?, Option.some.injEq, List.nil_append]
  | cons c p ih =>
    cases cs with
    | nil => simp only [StructEnc.dropPrefix?, reduceCtorEq, List.cons_append]
    | cons c' cs =>
      by_cases h : c = c'
      · subst h
        simp only [StructEnc.dropPrefix?, BEq.rfl, if_true, ih, List.cons_append,
          List.cons.injEq, true_and]
      · simp only [StructEnc.dropPrefix?, beq_eq_false_iff_ne.mpr h, Bool.false_eq_true,
          if_false, reduceCtorEq, List.cons_append, List.cons.injEq, Ne.symm h, false_and]

/-- `StructEnc.hashKey?`: the hashed mapping keys are `string` and `bytes`. -/
theorem hashKey_iff (cs r : List Char) : StructEnc.hashKey? cs = some r ↔
    cs = "string=>".data ++ r ∨ cs = "bytes=>".data ++ r := by
  rw [← dropPrefix_iff, ← dropPrefix_iff]
  unfold StructEnc.hashKey?
  cases hs : StructEnc.dropPrefix? "string=>".data cs with
  | some x =>
    have hb : StructEnc.dropPrefix? "bytes=>".data cs = none := by
      rw [(dropPrefix_iff _ _ _).mp hs]; rfl
    simp only [Option.orElse, hb, reduceCtorEq, or_false]
  | none => simp only [Option.orElse, reduceCtorEq, false_or]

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
/-- info: 'Solidity.MutationKills.CoreSyntax.encRank_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms encRank_append
/-- info: 'Solidity.MutationKills.CoreSyntax.dupKey_none_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dupKey_none_iff
/-- info: 'Solidity.MutationKills.CoreSyntax.isIdChar_iff' depends on axioms: [propext] -/
#guard_msgs in #print axioms isIdChar_iff
/-- info: 'Solidity.MutationKills.CoreSyntax.digits_append' does not depend on any axioms -/
#guard_msgs in #print axioms digits_append
/-- info: 'Solidity.MutationKills.CoreSyntax.block_deeper' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms block_deeper
/-- info: 'Solidity.MutationKills.CoreSyntax.block_nested' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms block_nested
/-- info: 'Solidity.MutationKills.CoreSyntax.primOf_int' does not depend on any axioms -/
#guard_msgs in #print axioms primOf_int
/-- info: 'Solidity.MutationKills.CoreSyntax.closeParen_deeper' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms closeParen_deeper
/-- info: 'Solidity.MutationKills.CoreSyntax.closeParen_nested' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms closeParen_nested
/-- info: 'Solidity.MutationKills.CoreSyntax.fnRest_void' does not depend on any axioms -/
#guard_msgs in #print axioms fnRest_void
/-- info: 'Solidity.MutationKills.CoreSyntax.dropPrefix_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms dropPrefix_iff
/-- info: 'Solidity.MutationKills.CoreSyntax.hashKey_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms hashKey_iff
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
