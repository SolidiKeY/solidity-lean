import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.EncodingNesting
import Solidity.Correctness.Elab.KnotStable.HoistDecodeConditional
import Solidity.Correctness.Elab.HoistSliceCopyCongruence
import Solidity.Correctness.Elab.KnotStable.RankPotential.Outputs.Requests
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential
import Solidity.Correctness.Lowering.Total.FunctionTypeParserLaws.Strings

/-! Potentials of what the slice builtins and `abi.decode` generate, against the call that
generates them, for the landed `potential` and every contract. An output of a child enters
through `Within C e e'`, a hypothesis. This is arithmetic only: that these shapes are all that
production generates is the business of the route theorems, not of this file.

Proved below the call, in every contract:
* `#bytesIndex`, `#sliceIndex`, `#sliceAt`, `#sliceLength`, `#sliceDecode`, `#sliceCopy`: every
  expression and statement but the statements that opening a view puts before them;
* `abi.decode`: its internal request; the internal decoder: the copy of its byte string, and the
  blocks of `bool`, `address`, `uint` and `uint256`.

Not below the call:
* the internal decoder of a type read through a conversion `T(w)`, as `int256`, where the byte
  string and the type are names: `int256` (`int256_fails`), and by `conversion_fails` the
  declaration of the value of any narrow integer, `bytesN` or enum. For a value type that is
  neither an enum nor a narrow `int`, `value_iff` is the exact inequality that a potential owes.
* the reader of `n` nested arrays, at any cutoff `n` (`nested_fails`). The written type does not
  bound them: `uint[]…[]` is one name of weight one (`written_arrays`). That the decoder reads
  this spelling as `nestedArray` is not proved here: `AbiTy.of` is `partial`.

Open: the statements that open a view. `prelude_cost` bounds them from the named hypothesis
`Rewrites`, and `prelude_unbounded` shows that some hypothesis on the rewrites is needed. The
rewrites of production are `partial`, so `Rewrites` is not proved for them.

Not covered yet: the decoder's blocks for byte strings, enums,
structs, arrays and nested types, and decoding into a tuple, whose parent is a statement. -/
namespace Solidity.ElabKnotLaws.RankClosed.SliceDecodeCosts
open Semantics RankPotential ElabControlProof ElabAgree ElabAgree.HoistBuiltinDecreases
  Correctness.Lowering.Total.FunctionTypeParserLaws

variable {C : Contract} {sc : ElabScope} {n m : Nat}

/-! ## Calls -/

/-- A call of an ordinary name costs its reserve and its heaviest argument. -/
theorem call_cost {f : String} {k : Nat} (reserve : ElabCallHeight.cost f = k)
    (value : f ≠ callValueName) (address : f ≠ "address") (literal : f ≠ bytesLitName)
    (args : List RawExpr) : hoistCost C (.call f args) = unit C * k + weights C args := by
  simp only [hoistCost, RawExpr.bytesLit?, address, beq_iff_eq, literal, if_false, false_or,
    Option.isSome_none, Bool.false_eq_true, call_weight_of_cost reserve value]

/-- An argument that a call hoists: `b` and `i` of `#bytesIndex`, `ix` and `len` of
`#sliceIndex`, and the byte string of the internal decoder. -/
theorem operand_cost {f : String} {a : RawExpr} {args : List RawExpr} (h : a ∈ args) :
    hoistCost C a < hoistCost C (.call f args) := by
  have := hoistCost_le (C := C) a
  have := weight_le_weights (C := C) h
  have := weights_lt_hoistCost (C := C) f args
  omega

/-- A name that holds an operand is within it, as is the operand's own output. -/
theorem within_name (a : RawExpr) (x : String) : Within C a (.name x) := weight_pos a

/-- **`#bytesIndex`**: the shifted byte, at the captured operands. -/
theorem bytesIndex_shifted {b b' i i' : RawExpr} (k : Nat) (hb : Within C b b')
    (hi : Within C i i') :
    hoistCost C (.binop .mod (.binop .shr b'
      (.binop .mulW (.num 8) (.binop .subW (.num (k - 1)) i'))) (.num 256)) <
      hoistCost C (.call "#bytesIndex" [b, i, .num k]) := by
  rw [call_cost (k := 6) rfl (by decide) (by decide) (by decide)]
  simp only [hoistCost, Within, weight, weights, binary, BinOp.shortCircuits, Bool.false_eq_true,
    if_false, unit] at *
  omega

/-- **`#sliceIndex`**: the declaration that holds the hoisted index. -/
theorem sliceIndex_held {off len ix past ix' : RawExpr} (x : String) (h : Within C ix ix') :
    stmtCost C sc (.decl (.named "uint") x (some ix')) <
      hoistCost C (.call "#sliceIndex" [off, len, ix, past]) := by
  rw [call_cost (k := 3) rfl (by decide) (by decide) (by decide)]
  simp only [Within, weights, unit] at *
  statement_cost

/-- **`#sliceIndex`**: the position in the base, at the index read directly or held. -/
theorem sliceIndex_position {off len ix past ix' : RawExpr} (h : Within C ix ix') :
    hoistCost C (sliceAdd off ix') < hoistCost C (.call "#sliceIndex" [off, len, ix, past]) := by
  have := sliceAdd_weight (C := C) off ix'
  have := hoistCost_le (C := C) (sliceAdd off ix')
  rw [call_cost (k := 3) rfl (by decide) (by decide) (by decide)]
  simp only [Within, weights, unit] at *
  omega

section Opened
variable {t : String} {view : RawExpr} {v : SliceView} {pre : List RawStmt}

/-- **`#sliceAt`**: the subscript of the opened view. -/
theorem sliceAt_element (ix : RawExpr) (h : inlineSliceOpen t view = .ok (v, pre)) :
    hoistCost C (.index (.name v.base) (.call "#sliceIndex"
      [v.off, v.len, ix, .field (.name v.base) "length"])) <
      hoistCost C (.call "#sliceAt" [view, ix]) := by
  have := slice_open_weight (C := C) h
  rw [call_cost (k := 6) rfl (by decide) (by decide) (by decide)]
  simp only [hoistCost, weight, reserve_eq (C := C) (f := "#sliceIndex") (n := 3) rfl (by decide),
    weights, unit]
  omega

/-- **`#sliceLength`**: the opened length. -/
theorem sliceLength_length (h : inlineSliceOpen t view = .ok (v, pre)) :
    hoistCost C v.len < hoistCost C (.call "#sliceLength" [view]) := by
  have := slice_open_weight (C := C) h
  have := hoistCost_le (C := C) v.len
  have := weights_lt_hoistCost (C := C) "#sliceLength" [view]
  simp only [weights] at this
  omega

/-- **`#sliceDecode`**: the decoding of the opened view. -/
theorem sliceDecode_decode (rest : List RawExpr) (h : inlineSliceOpen t view = .ok (v, pre)) :
    hoistCost C (.call "abi.decode" (.call sliceViewName [.name v.base, v.off, v.len] :: rest)) <
      hoistCost C (.call "#sliceDecode" (view :: rest)) := by
  have := slice_open_weight (C := C) h
  rw [call_cost (k := 2) rfl (by decide) (by decide) (by decide),
    call_cost (k := 5) rfl (by decide) (by decide) (by decide), weights_cons, weights_cons,
    call_weight_of_cost (n := 1) rfl (by decide)]
  simp only [weights, weight, unit]
  omega

/-- What the element copier emits, by the weight of what it reads and writes. -/
theorem elementCopy_cost [FreshNames] (E : Ty) (ws : List (String × Nat)) {source target : RawExpr}
    (read : weight C source + 3 < n) (written : weight C target + 1 < n) (room : 8 < n) :
    Obs (sliceElementCopy E ws source target) fun copy => ∀ s ∈ copy, stmtCost C sc s < n := by
  unfold sliceElementCopy
  split
  · refine obs_pure fun s hs => ?_
    cases List.mem_singleton.mp hs
    statement_cost
  · refine obs_any fun _ => obs_any fun _ => obs_pure ?_
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> statement_cost
  · exact obs_throw

/-- **`#sliceCopy`**: the allocation and the copy loop, at the element copy `copy`
that production generated from the opened view. -/
theorem sliceCopy_body [FreshNames] (T : RawTy) (L j r : String) {E : Ty} {ws : List (String × Nat)}
    {copy : List RawStmt} {sc₀ : ElabScope} (h : inlineSliceOpen t view = .ok (v, pre))
    (made : ElabAgree.Out sc₀ (sliceElementCopy E ws (.index (.name v.base) (sliceAdd v.off (.name j)))
      (.index (.name r) (.name j))) copy) :
    ∀ s ∈ sliceCopyBody v T L j r copy, stmtCost C sc s < hoistCost C (.call "#sliceCopy" [view]) := by
  have := slice_open_weight (C := C) h
  have add := sliceAdd_weight (C := C) v.off (.name j)
  have := weight_pos (C := C) view
  rw [call_cost (k := 1) rfl (by decide) (by decide) (by decide)]
  simp only [weights, weight, unit] at *
  obtain ⟨st, memo, st', memo', run⟩ := made
  have inner := elementCopy_cost (C := C) (sc := sc) (E := E) (ws := ws)
    (n := (2 * C.funs.length + 16) * 1 + max (weight C view) 0 - 1)
    (by simp only [weight]; omega) (by simp only [weight]; omega) (by omega) _ _ _ _ _ _ run
  simp only [sliceCopyBody, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · statement_cost
  · statement_cost
  · statement_cost
  · refine stmtCost_lt (by omega) ?_ ?_
    · simp only [ElabV3.statementCallExprs, RawStmt.exprs, RawLoopSpec.exprs, Option.toList,
        List.flatMap_nil, List.nil_append, List.forall_mem_cons, List.not_mem_nil,
        false_implies, implies_true, and_true, weight, binary, BinOp.shortCircuits,
        Bool.false_eq_true, if_false]
      omega
    · simp only [RawStmt.blocks, List.forall_mem_singleton, List.forall_mem_append]
      exact ⟨inner, by statement_cost⟩

end Opened

/-! ## The words a decoder reads -/

/-- Every statement of a block costs less than `n`. -/
abbrev Below (C : Contract) (sc : ElabScope) (n : Nat) (ss : List RawStmt) : Prop :=
  ∀ s ∈ ss, stmtCost C sc s < n

/-- A byte source whose length weighs at most `m`, and whose bytes weigh `e` more than
their position. -/
structure Light (C : Contract) (d : ByteSrc) (m e : Nat) : Prop where
  two : 2 ≤ m
  one : 1 ≤ e
  len : weight C d.len ≤ m
  byte : ∀ p, weight C (abiByte d p) ≤ e + weight C p

/-- A memory `bytes`. -/
theorem memory_light (x : String) : Light C (x : ByteSrc) 2 1 :=
  ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, fun p => by
    have := weight_pos (C := C) p; simp only [abiByte, weight]; omega⟩

/-- An opened view, by the weights of its offset and its length. -/
theorem view_light {base : String} {off : Option RawExpr} {len : RawExpr} (two : 2 ≤ m)
    (ho : ∀ o, off = some o → weight C o ≤ m) (hl : weight C len ≤ m) :
    Light C ⟨base, off, some len⟩ m (5 + m) := by
  refine ⟨two, by omega, hl, fun p => ?_⟩
  have := weight_pos (C := C) p
  unfold abiByte
  cases off with
  | none => simp only [weight]; omega
  | some b =>
    have hb := ho b rfl
    clear ho
    dsimp only
    split <;> simp_all only [weight, binary, BinOp.shortCircuits, Bool.false_eq_true, if_false,
      Option.some.injEq, reduceCtorEq] <;> omega

/-- Every byte read at a fixed distance from `o` weighs at most `y`. -/
def Reads (C : Contract) (d : ByteSrc) (o : RawExpr) (y : Nat) : Prop :=
  ∀ a b, weight C (abiByte d ((o.addN a).addN b)) ≤ y

theorem addN_weight (o : RawExpr) (a : Nat) : weight C (o.addN a) ≤ 4 + weight C o := by
  unfold RawExpr.addN
  split
  · omega
  · have := weight_pos (C := C) o
    split <;> simp only [weight, binary, BinOp.shortCircuits, Bool.false_eq_true, if_false] at * <;> omega

theorem reads {d : ByteSrc} {e : Nat} (light : Light C d m e) (o : RawExpr) :
    Reads C d o (8 + e + weight C o) := fun a b => by
  have := light.byte ((o.addN a).addN b)
  have := addN_weight (C := C) o a
  have := addN_weight (C := C) (o.addN a) b
  omega

/-- A literal position folds, so its bytes stay light. -/
theorem reads_literal {d : ByteSrc} {e : Nat} (light : Light C d m e) (k : Nat) :
    Reads C d (.num k) (max 5 (e + 1)) := fun a b => by
  have num (k a : Nat) : ∃ j, (RawExpr.num k).addN a = .num j := by
    unfold RawExpr.addN; split <;> exact ⟨_, rfl⟩
  obtain ⟨j, h⟩ := num k a
  obtain ⟨l, h'⟩ := num j b
  have := light.byte (.num l)
  rw [h, h']
  simp only [weight] at this ⊢; omega

theorem assemble_below {d : ByteSrc} {o : RawExpr} {y : Nat} (w : String) (k a : Nat)
    (hy : Reads C d o y) (five : 5 ≤ y) (room : y + 5 < n) :
    Below C sc n (abiAssemble d w (o.addN a) k) := by
  have byte := hy a
  have first := byte 0
  rw [show (o.addN a).addN 0 = o.addN a from rfl] at first
  simp only [Below, abiAssemble, List.forall_mem_cons, List.forall_mem_map]
  refine ⟨by statement_cost, fun j _ => ?_⟩
  have := byte (j + 1)
  statement_cost

theorem zeros_below {d : ByteSrc} {o : RawExpr} {y : Nat} (ps : List Nat) (a : Nat)
    (hy : Reads C d o y) (five : 5 ≤ y) (room : y + 5 < n) :
    Below C sc n (abiZeros d (o.addN a) ps) := by
  simp only [Below, abiZeros, List.forall_mem_map]
  intro j _
  have := hy a j
  statement_cost

/-- The names a decoder converts a word with: `int256`, a narrow integer, a `bytesN`, an enum. -/
def Converts (C : Contract) (T : String) : Prop :=
  T = "int256" ∨ (narrowTy? T).isSome = true ∨ (bytesTy? T).isSome = true ∨
    (lookupBy T C.enums).isSome = true

section
attribute [local irreducible] abiAssemble abiZeros
/-- The narrow signed types, whose decoder checks the sign with a conditional. -/
def Signed (T : String) : Prop :=
  T ∉ ["bool", "address", "uint", "uint256"] ∧ ∃ k, narrowTy? T = some (.int, k)

/-- **One word**: its reads, where the sign check of a narrow `int` holds a conditional, and
its value, which is light or a conversion of the assembled word. -/
theorem word_cost {T w : String} {d : ByteSrc} {o v : RawExpr} {ss : List RawStmt} {y : Nat}
    (h : abiDecodeAt T d w o = some (ss, v)) (hy : Reads C d o y) (five : 5 ≤ y)
    (room : y + 5 < n) (sign : Signed T → unit C + y + 17 < n) :
    Below C sc n ss ∧
      (weight C v ≤ y + 4 ∨ ∃ T', Converts C T' ∧ v = .call T' [.name w]) := by
  have self : o.addN 0 = o := rfl
  have zeros := fun ps => zeros_below (C := C) (sc := sc) (n := n) ps 0 hy five room
  have word := fun k => assemble_below (C := C) (sc := sc) (n := n) w k 0 hy five room
  rw [self] at zeros word
  unfold abiDecodeAt at h
  dsimp only at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have := hy 31 0
    rw [show (o.addN 31).addN 0 = o.addN 31 from rfl] at this
    refine ⟨List.forall_mem_append.mpr ⟨zeros _, List.forall_mem_singleton.mpr ?_⟩, .inl ?_⟩
    · statement_cost
    · simp only [weight, binary, BinOp.shortCircuits, Bool.false_eq_true, if_false]; omega
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨List.forall_mem_append.mpr ⟨zeros _, assemble_below _ _ _ hy five room⟩,
      .inl (by simp only [weight]; omega)⟩
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨word 32, .inl (by simp only [weight]; omega)⟩
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨word 32, .inr ⟨_, .inl rfl, rfl⟩⟩
  split at h
  · rename_i narrow
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨List.forall_mem_append.mpr ⟨zeros _, assemble_below _ _ _ hy five room⟩,
      .inr ⟨_, .inr (.inl (by rw [narrow]; rfl)), rfl⟩⟩
  · rename_i k narrow
    have := sign ⟨by simp_all, k, narrow⟩
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨List.forall_mem_append.mpr ⟨?_, assemble_below _ _ _ hy five room⟩,
      .inr ⟨_, .inr (.inl (by rw [narrow]; rfl)), rfl⟩⟩
    simp only [List.forall_mem_map]
    intro j _
    have := hy j 0
    rw [show (o.addN j).addN 0 = o.addN j from rfl] at this
    have := hy (32 - k / 8) 0
    rw [show (o.addN (32 - k / 8)).addN 0 = o.addN (32 - k / 8) from rfl] at this
    statement_cost
  · rename_i bytes _ _
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨List.forall_mem_append.mpr ⟨zeros_below _ _ hy five room, word _⟩,
      .inr ⟨_, .inr (.inr (.inl (by rw [bytes]; rfl))), rfl⟩⟩
  · cases h
end

variable [FreshNames]

/-- The check that the head is present, as production writes it. -/
def headCheck (d : ByteSrc) (words : Nat) : RawStmt :=
  match d.len with
  | .num l => if l < 32 * words then .revert else .require (.binop .ge d.len (.num (32 * words)))
  | _ => .require (.binop .ge d.len (.num (32 * words)))

omit [FreshNames] in
theorem headCheck_cost {d : ByteSrc} (words : Nat) (hn : weight C d.len + 5 < n) :
    stmtCost C sc (headCheck d words) < n := by
  have := weight_pos (C := C) d.len
  unfold headCheck
  split
  · split <;> statement_cost
  · statement_cost

/-! ## The internal decoder at its own cutoff -/

/-- The internal decoding that `abi.decode(b, (Te))` requests. -/
abbrev internal (b Te : RawExpr) (i words : Nat) : RawExpr :=
  .call abiDecodeName [b, Te, .num i, .num words]

omit [FreshNames] in
theorem internal_cost (b Te : RawExpr) (i words : Nat) :
    hoistCost C (internal b Te i words) = unit C + max (weight C b) (max (weight C Te) 1) := by
  rw [call_cost (k := 1) rfl (by decide) (by decide) (by decide)]
  simp only [weights, weight]; omega

omit [FreshNames] in
/-- **`abi.decode`**: its one request. -/
theorem decode_internal (b Te : RawExpr) (words : Nat) :
    hoistCost C (internal b Te 0 words) < hoistCost C (.call "abi.decode" [b, Te]) := by
  have := sixteen_le_unit (C := C)
  have := weight_pos (C := C) b
  rw [internal_cost, call_cost (k := 2) rfl (by decide) (by decide) (by decide)]
  simp only [weights]; omega

omit [FreshNames] in
/-- The copy of the byte string into memory, at the hoisted operand. -/
theorem decode_copy {b b' : RawExpr} (Te : RawExpr) (i words : Nat) (x : String)
    (h : Within C b b') :
    stmtCost C sc (.declMemory (.named "bytes") x (some b')) < hoistCost C (internal b Te i words) := by
  have := sixteen_le_unit (C := C)
  rw [internal_cost]
  simp only [Within] at h
  statement_cost

section Source
variable {sc₀ : ElabScope} {H : RawExpr → ElabM (SProg C × RawExpr)}
  {M : RawExpr → ElabM (SProg C × String)} {b Te : RawExpr} {d : ByteSrc} {i words : Nat}

omit [FreshNames] in
/-- The source of a call is light, and the call leaves room for reads without a conversion. -/
theorem source_light (h : AbiDecodeSource C sc₀ H M b d) (Te : RawExpr) (i words : Nat) :
    ∃ m z, Light C d m z ∧ m + 14 < hoistCost C (internal b Te i words) ∧
      z + 14 < hoistCost C (internal b Te i words) := by
  have := sixteen_le_unit (C := C)
  rw [internal_cost]
  cases h with
  | view base o L h =>
    subst h
    refine ⟨max 2 (max (weight C o) (weight C L)), _,
      view_light (by omega) (fun o' ho => ?_) (by omega), ?_⟩
    · split at ho <;> cases ho; omega
    · rw [call_weight_of_cost (n := 1) rfl (by decide)]
      simp only [weights, weight]; omega
  | memory P Q b' x _ _ _ => exact ⟨2, 1, memory_light x, by omega, by omega⟩

omit [FreshNames] in
/-- **A value type, exactly.** Where the type is no narrow `int`, the block stays below the call
if and only if the declaration of its value does. `1 + hoistCost C v` is the cost of that
declaration, so this is the weakest inequality a potential owes here. -/
theorem value_iff (h : AbiDecodeSource C sc₀ H M b d) {ty w x : String} {ss : List RawStmt}
    {v : RawExpr} (read : abiDecodeAt ty d w (.num (32 * i)) = some (ss, v))
    (unsigned : ¬Signed ty) :
    Below C sc (hoistCost C (internal b Te i words))
      ([headCheck d words] ++ ss ++ [.decl (.named ty) x (some v)]) ↔
      1 + hoistCost C v < hoistCost C (internal b Te i words) := by
  obtain ⟨m, z, light, hm, hz⟩ := source_light h Te i words
  have := light.len
  have hs := (word_cost (C := C) (sc := sc) (n := hoistCost C (internal b Te i words)) read
    (reads_literal light _) (by omega) (by omega) fun h => absurd h unsigned).1
  have cost : stmtCost C sc (.decl (.named ty) x (some v)) = 1 + hoistCost C v := by
    cases v <;> simp only [stmtCost, own, nested, direct, ElabV3.statementCallExprs, RawStmt.exprs,
      Option.toList, charges, charge, Nat.max_zero]
  simp only [Below, List.forall_mem_append, List.forall_mem_singleton, cost]
  exact ⟨fun h => h.2, fun h => ⟨⟨headCheck_cost words (by omega), hs⟩, h⟩⟩

omit [FreshNames] in
/-- **`bool`, `address` and `uint256`**, in every contract. -/
theorem decode_plain (h : AbiDecodeSource C sc₀ H M b d) {ty w x : String} {ss : List RawStmt}
    {v : RawExpr} (read : abiDecodeAt ty d w (.num (32 * i)) = some (ss, v))
    (plain : ty = "bool" ∨ ty = "address" ∨ ty = "uint" ∨ ty = "uint256") :
    Below C sc (hoistCost C (internal b Te i words))
      ([headCheck d words] ++ ss ++ [.decl (.named ty) x (some v)]) := by
  have unsigned : ¬Signed ty := fun h => h.1 (by rcases plain with rfl | rfl | rfl | rfl <;> simp)
  refine (value_iff h read unsigned).mpr ?_
  obtain ⟨m, z, light, hm, hz⟩ := source_light h Te i words
  have byte := reads_literal light (32 * i) 31 0
  rw [show ((RawExpr.num (32 * i)).addN 31).addN 0 = (RawExpr.num (32 * i)).addN 31 from rfl] at byte
  generalize hoistCost C (internal b Te i words) = r at hm hz ⊢
  rcases plain with rfl | rfl | rfl | rfl <;> cases read <;>
    simp only [hoistCost, weight, binary, BinOp.shortCircuits, Bool.false_eq_true, if_false] <;> omega

end Source

/-! ## What the landed potential does not pay for -/

omit [FreshNames] in
/-- **A conversion fails** where the byte string and the type are written as names, as in
`abi.decode(b, (int256))`: the call reserves one unit, and so does the conversion in its block. -/
theorem conversion_fails (x ty T w y : String) (i words : Nat) (address : T ≠ "address")
    (literal : T ≠ bytesLitName) (n : Nat)
    (cutoff : n ≤ hoistCost C (internal (.name x) (.name ty) i words)) :
    ¬stmtCost C sc (.decl (.named ty) y (some (.call T [.name w]))) < n := by
  have := unit_le_reserve (C := C) T [RawExpr.name w].length
  have cost : hoistCost C (.call T [.name w]) = weight C (.call T [.name w]) := by
    simp only [hoistCost, RawExpr.bytesLit?, address, beq_iff_eq, literal, if_false, false_or,
      Option.isSome_none, Bool.false_eq_true]
  rw [internal_cost] at cutoff
  simp only [weight] at cutoff
  simp only [stmtCost, own, nested, direct, ElabV3.statementCallExprs, RawStmt.exprs,
    Option.toList, charges, charge, cost, weight, weights]
  omega

omit [FreshNames] in
/-- **`abi.decode(b, (int256))` at a byte string named `b`**: production's block is not
below the call, in any contract. -/
theorem int256_fails (d : ByteSrc) (x w y : String) (i words : Nat) :
    ∃ ss v, abiDecodeAt "int256" d w (.num (32 * i)) = some (ss, v) ∧
      ¬Below C sc (hoistCost C (internal (.name x) (.name "int256") i words))
        ([headCheck d words] ++ ss ++ [.decl (.named "int256") y (some v)]) :=
  ⟨_, _, rfl, fun below => conversion_fails x "int256" "int256" w y i words (by decide) (by decide) _
    (Nat.le_refl _) (below _ (List.mem_append_right _ (List.mem_singleton.mpr rfl)))⟩

section Prelude
omit [FreshNames]

/-! ## The statements before an opened view -/

/-- A slice state without views, as `inlineSliceOpen` starts from, whose statements cost less
than `n`. -/
def Calm (C : Contract) (sc : ElabScope) (n : Nat) (s : SliceSt) : Prop :=
  s.1 = [] ∧ ∀ r ∈ s.2.2.2, stmtCost C sc r < n

/-- From a calm state `x` ends in one, with a value satisfying `Q`. -/
def Keeps {α : Type} (C : Contract) (sc : ElabScope) (n : Nat) (x : SliceM α) (Q : α → Prop) :
    Prop := ∀ u s, Calm C sc n s → Calm C sc n (x u s).2 ∧ Q (x u s).1.1

theorem Keeps.bind {α β : Type} {x : SliceM α} {f : α → SliceM β} {P : α → Prop} {Q : β → Prop}
    (hx : Keeps C sc n x P) (hf : ∀ a, P a → Keeps C sc n (f a) Q) :
    Keeps C sc n (x >>= f) Q := fun u s h => hf _ (hx u s h).2 _ _ (hx u s h).1

theorem Keeps.pure {α : Type} {a : α} {Q : α → Prop} (h : Q a) :
    Keeps C sc n (Pure.pure a) Q := fun _ _ calm => ⟨calm, h⟩

/-- An opened view whose offset and end weigh at most `m`. -/
abbrev ViewLight (C : Contract) (m : Nat) (v : SliceView) : Prop :=
  weight C v.off ≤ m ∧ weight C v.fin ≤ m

/-- **What opening a view asks of the two rewrites it calls**, which the kernel cannot
evaluate (`sliceNode` and `sliceOpen` are `partial`): the rewritten bounds and an outer view
stay within `m`, and what they emit stays below `n`. -/
structure Rewrites (C : Contract) (sc : ElabScope) (m n : Nat)
    (recur : String → RawExpr → RawExpr → RawExpr → SliceM (Option SliceView))
    (node : RawExpr → SliceM RawExpr) (b i j : RawExpr) : Prop where
  bounds : ∀ e, e = i ∨ e = j → Keeps C sc n (e.mapM node) fun e' => weight C e' ≤ m
  outer : ∀ t f b' i' j', b = .call f [b', i', j'] → f = "#slice" ∨ f = "#sliceRaw" →
    Keeps C sc n (recur t b' i' j') fun v => ∀ w, v = some w → ViewLight C m w

theorem push_calm {ss : Array RawStmt} {s : RawStmt} (h : ∀ r ∈ ss, stmtCost C sc r < n)
    (hs : stmtCost C sc s < n) : ∀ r ∈ ss.push s, stmtCost C sc r < n := by
  intro r hr
  rcases Array.mem_push.mp hr with hr | rfl
  · exact h r hr
  · exact hs

theorem bindBound_cost (t base sfx : String) {x : RawExpr} {ss : Array RawStmt}
    (hx : weight C x + 1 < n) (h : ∀ r ∈ ss, stmtCost C sc r < n) :
    weight C (ElabSliceOpen.bindBound t base sfx x ss).1 ≤ weight C x ∧
      ∀ r ∈ (ElabSliceOpen.bindBound t base sfx x ss).2, stmtCost C sc r < n := by
  unfold ElabSliceOpen.bindBound
  split
  · exact ⟨Nat.le_refl _, h⟩
  · exact ⟨weight_pos x, push_calm h (by statement_cost)⟩

/-- One opening step, at every pair of rewrites that meets `Rewrites`. -/
theorem openWith_calm {recur : String → RawExpr → RawExpr → RawExpr → SliceM (Option SliceView)}
    {node : RawExpr → SliceM RawExpr} {t : String} {b i j : RawExpr} (room : m + 9 < n)
    (one : 2 ≤ m) (hb : weight C b ≤ m) (rw : Rewrites C sc m n recur node b i j) :
    Keeps C sc n (ElabSliceOpen.openWith recur node t b i j) fun _ => True := by
  unfold ElabSliceOpen.openWith
  extract_lets t' toEnd body
  have suffix (outer : SliceView) (ho : ViewLight C m outer) :
      Keeps C sc n (body outer) fun _ => True := by
    dsimp -zeta -zetaHave only [body]
    have len := sliceSub_weight (C := C) outer.fin outer.off
    change weight C outer.len ≤ _ at len
    obtain ⟨hoff, hfin⟩ := ho
    refine (rw.bounds i (.inl rfl)).bind fun i' hi => ?_
    refine Keeps.bind (P := fun e => weight C e ≤ m + 4) ?_ fun j' hj => ?_
    · split
      · exact .pure (by omega)
      · exact fun u s h => ⟨(rw.bounds j (.inr rfl) u s h).1,
          Nat.le_trans (rw.bounds j (.inr rfl) u s h).2 (by omega)⟩
    refine Keeps.bind (P := fun _ => True) (fun u s h => ⟨⟨h.1, ?_⟩, trivial⟩) fun _ _ => .pure trivial
    intro r hr
    rcases Array.mem_append.mp hr with hr | hr
    · exact h.2 r hr
    clear h
    have h1 := bindBound_cost (C := C) (sc := sc) (n := n) t' outer.base "s" (x := i') (ss := #[])
      (by omega) (by simp)
    generalize ElabSliceOpen.bindBound t' outer.base "s" i' #[] = b1 at h1 hr
    have h2 := bindBound_cost (C := C) (sc := sc) (n := n) t' outer.base "e" (x := j') (by omega) h1.2
    generalize ElabSliceOpen.bindBound t' outer.base "e" j' b1.2 = b2 at h2 hr
    generalize checked : (ite (toEnd = true) _ _ : Array RawStmt) = s4 at hr
    have h4 : ∀ r ∈ s4, stmtCost C sc r < n := by
      rw [← checked]
      repeat' split
      all_goals first
        | exact h2.2
        | exact push_calm h2.2 (by statement_cost)
        | exact push_calm (push_calm h2.2 (by statement_cost)) (by statement_cost)
    have a1 := sliceAdd_weight (C := C) outer.off b1.1
    have a2 := sliceAdd_weight (C := C) outer.off b2.1
    have h5 := bindBound_cost (C := C) (sc := sc) (n := n) t' outer.base "o"
      (x := sliceAdd outer.off b1.1) (by omega) h4
    exact (bindBound_cost (C := C) (sc := sc) (n := n) t' outer.base "f"
      (x := sliceAdd outer.off b2.1) (by omega) h5.2).2 r hr
  clear_value body
  have base (x : String) : Keeps C sc n (modifyThe SliceSt fun (vs, origins, k, pre) =>
      (vs, origins, k, pre.push (.declMemory (.named "#sliceBase") x (some b)))) fun _ => True :=
    fun u s h => ⟨⟨h.1, push_calm h.2 (by statement_cost)⟩, trivial⟩
  have whole (x : String) : ViewLight C m { base := x, off := .num 0, fin := .field (.name x) "length" } := by
    constructor <;> simp only [weight] <;> omega
  split
  · rename_i x
    refine Keeps.bind (P := fun s : SliceSt => s.1 = []) (fun u s h => ⟨h, h.1⟩)
      fun s hs => ?_
    split
    · rename_i v found
      rw [hs] at found; cases found
    · exact (base _).bind fun _ _ => suffix _ (whole _)
  · rename_i y off fin
    have := weight_le_weights (C := C) (show off ∈ [.name y, off, fin] by simp)
    have := weight_le_weights (C := C) (show fin ∈ [.name y, off, fin] by simp)
    rw [call_weight] at hb
    exact suffix _ ⟨by dsimp only; omega, by dsimp only; omega⟩
  · refine (rw.outer _ _ _ _ _ rfl (.inl rfl)).bind fun v hv => ?_
    cases v with
    | none => exact .pure trivial
    | some v => exact suffix v (hv v rfl)
  · refine (rw.outer _ _ _ _ _ rfl (.inr rfl)).bind fun v hv => ?_
    cases v with
    | none => exact .pure trivial
    | some v => exact suffix v (hv v rfl)
  · exact (base _).bind fun _ _ => suffix _ (whole _)

/-- **The prelude**: opening a descriptor emits nothing, and opening `b[i:j]` stays below any
`n` that leaves room for the rewritten bounds. -/
theorem prelude_cost {t : String} {view : RawExpr} {v : SliceView} {pre : List RawStmt}
    (h : inlineSliceOpen t view = .ok (v, pre)) (room : m + 9 < n) (two : 2 ≤ m)
    (rewrites : ∀ b i j, view = .call "#sliceRaw" [b, i, j] →
      weight C b ≤ m ∧ Rewrites C sc m n sliceOpen sliceNode b i j) :
    ∀ s ∈ pre, stmtCost C sc s < n := by
  rcases ElabCallHeight.inlineSliceOpen_cases t view v pre h with ⟨_, rfl⟩ | ⟨b, i, j, rfl⟩
  · nofun
  obtain ⟨hb, rw⟩ := rewrites b i j rfl
  have calm := openWith_calm (t := t) room two hb rw (false, false) ([], [], 0, #[])
    ⟨rfl, by simp⟩
  rw [ElabSliceOpen.inlineSliceOpen_raw_eq] at h
  simp only [StateT.run', StateT.run, Functor.map, StateT.map, bind, pure] at h
  generalize ElabSliceOpen.openWith sliceOpen sliceNode t b i j (false, false) ([], [], 0, #[]) = out
    at h calm
  rcases out with ⟨⟨_ | w, u⟩, vs, origins, k, ss⟩
  · cases h
  · cases h
    exact fun s hs => calm.1.2 s (Array.mem_toList_iff.mp hs)

/-- The room there is: a call that opens a view first reserves at least two units over the
parts of a raw slice. -/
theorem prelude_room {f : String} (b i j : RawExpr) (rest : List RawExpr)
    (ordinary : f ≠ callValueName ∧ f ≠ "address" ∧ f ≠ bytesLitName) :
    max (weight C b) (max (weight C i) (weight C j)) + 2 * unit C ≤
      hoistCost C (.call f (.call "#sliceRaw" [b, i, j] :: rest)) := by
  have := unit_le_reserve (C := C) f (RawExpr.call "#sliceRaw" [b, i, j] :: rest).length
  have whole : hoistCost C (.call f (.call "#sliceRaw" [b, i, j] :: rest)) =
      weight C (.call f (.call "#sliceRaw" [b, i, j] :: rest)) := by
    simp only [hoistCost, RawExpr.bytesLit?, ordinary, beq_iff_eq, if_false, false_or,
      Option.isSome_none, Bool.false_eq_true]
  rw [whole, call_weight, weights_cons, call_weight_of_cost (n := 1) rfl (by decide)]
  simp only [weights]; omega

/-- Capturing a bound keeps the statements before it. -/
theorem bindBound_keeps (t base sfx : String) (x : RawExpr) {ss : Array RawStmt} {r : RawStmt}
    (h : r ∈ ss) : r ∈ (ElabSliceOpen.bindBound t base sfx x ss).2 := by
  unfold ElabSliceOpen.bindBound
  split
  · exact h
  · exact Array.mem_push_of_mem _ h

/-- **The prelude needs a hypothesis on the rewrites**: where a bound of a full-length descriptor rewrites to
a call, opening the view declares it, so one statement costs more than that call, whatever the
call weighs. The rewrite is arbitrary here, so this refutes no program of production. -/
theorem prelude_unbounded (recur : String → RawExpr → RawExpr → RawExpr → SliceM (Option SliceView))
    (node : RawExpr → SliceM RawExpr) {t x f : String} {i : RawExpr} {args : List RawExpr}
    {u u' : Bool × Bool} {s s' : SliceSt} (run : i.mapM node u s = ((.call f args, u'), s')) :
    ∃ r ∈ (ElabSliceOpen.openWith recur node t (.call "#sliceDesc" [.name x, .num 0,
      .field (.name x) "length"]) i (.call "#sliceEnd" []) u s).2.2.2.2,
      hoistCost C (.call f args) < stmtCost C sc r := by
  refine ⟨.decl (.named "uint") ("#slice$" ++ t ++ "$view$" ++ "s") (some (.call f args)), ?_, by
    simp only [stmtCost, own, nested, direct, ElabV3.statementCallExprs, RawStmt.exprs,
      Option.toList, charges, charge]
    omega⟩
  unfold ElabSliceOpen.openWith
  generalize i.mapM node = first at run ⊢
  simp only [bind, StateT.bind, pure, StateT.pure, run]
  refine Array.mem_append.mpr (.inr (bindBound_keeps _ _ _ _ (bindBound_keeps _ _ _ _ ?_)))
  have kept : RawStmt.decl (.named "uint") ("#slice$" ++ t ++ "$view$" ++ "s") (some (.call f args)) ∈
      (ElabSliceOpen.bindBound ("#slice$" ++ t) x "s" (.call f args) #[]).2 := Array.mem_push_self
  generalize ElabSliceOpen.bindBound ("#slice$" ++ t) x "s" (.call f args) #[] = b1 at kept ⊢
  have kept := bindBound_keeps ("#slice$" ++ t) x "e"
    (({ base := x, off := .num 0, fin := (RawExpr.name x).field "length" } : SliceView).len) kept
  dsimp only at kept ⊢
  repeat' split
  all_goals first
    | exact kept
    | exact Array.mem_push_of_mem _ kept
    | exact Array.mem_push_of_mem _ (Array.mem_push_of_mem _ kept)

end Prelude

/-! ## Nested types -/

/-- Reading a word of 256 bits always succeeds. -/
theorem wordAt_always (d : ByteSrc) (p : RawExpr) :
    Always (abiWordAt d (.uint 256) p) fun _ => True :=
  fresh_always.bind fun _ _ => by
    rw [show (AbiKind.uint 256).tyName = "uint256" by decide]
    exact .done _

/-- The reader of `uint256` under `k` arrays emits a statement with `k` nested loops. -/
theorem read_nest (d : ByteSrc) (k : Nat) (T : RawTy) (p : RawExpr) (put : RawExpr → RawStmt)
    (below : List (String × Nat)) (key : String) :
    Always (abiReadGen C d (nestedArray k) T p put below key) fun ss => ∃ s ∈ ss, LoopNest k s := by
  induction k generalizing T p put key with
  | zero =>
    have some' {ss : List RawStmt} (hs : ss ≠ []) : ∃ s ∈ ss, LoopNest 0 s := by
      cases ss with
      | nil => exact absurd rfl hs
      | cons s ss => exact ⟨s, List.mem_cons_self, .zero s⟩
    rw [nestedArray, abiReadGen_eq C d _ T p put below key]
    refine (wordAt_always d p).bind fun _ _ => ?_
    dsimp only
    repeat' split
    all_goals first
      | exact Always.bind (Q := fun _ => True) (.pure trivial) fun _ _ =>
          fresh_always.bind fun _ _ => .pure (some' (by simp))
      | exact fresh_always.bind fun _ _ => .pure (some' (by simp))
      | exact .pure (some' (by simp))
  | succ k ih =>
    rw [nestedArray, abiReadGen_eq C d _ T p put below key]
    refine (wordAt_always d p).bind fun _ _ => fresh_always.bind fun _ _ => ?_
    refine Always.bind (Q := fun _ => True) (fun _ st m => ⟨_, (st.1, st.2 + 1), m, rfl, trivial⟩)
      fun _ _ => ?_
    refine .bind (Q := fun ss => ∃ s ∈ ss, LoopNest (k + 1) s) ?_ fun _ ⟨s, hs, h⟩ =>
      .pure ⟨s, by simp [hs], h⟩
    rw [abiSeqReadGen_eq C d _ _ _ _ _ below _]
    refine fresh_always.bind fun _ _ => fresh_always.bind fun _ _ => fresh_always.bind fun _ _ => ?_
    dsimp only
    have loop {xs : List RawStmt} (c : RawExpr) (s1 s3 : RawStmt) (as bs : List RawStmt)
        (h : ∃ s ∈ bs, LoopNest k s) :
        ∃ s ∈ xs ++ [s1, .whileLoop {} c (as ++ bs ++ [s3])], LoopNest (k + 1) s :=
      have ⟨s, hs, h⟩ := h
      ⟨_, List.mem_append_right _ (.tail _ (.head _)), .succ _ _ (s := s) (by simp [hs]) h⟩
    split
    · exact (ih _ _ _ _).bind fun _ h => .pure (loop _ _ _ _ _ h)
    · exact (wordAt_always _ _).bind fun _ _ => fresh_always.bind fun _ _ =>
        (ih _ _ _ _).bind fun _ ⟨s, hs, h⟩ => .pure (loop _ _ _ _ _ ⟨s, by simp [hs], h⟩)

/-- **Nested arrays fail**: at `n` arrays or more the reader always succeeds, with a statement
that does not stay below `n`. -/
theorem nested_fails (d : ByteSrc) {k : Nat} (deep : n ≤ k) (T : RawTy) (p : RawExpr)
    (put : RawExpr → RawStmt) (below : List (String × Nat)) (key : String) :
    Always (abiReadGen C d (nestedArray k) T p put below key) fun ss => ¬Below C sc n ss := by
  intro sc₀ st memo
  obtain ⟨ss, st', memo', run, s, hs, nest⟩ := read_nest d k T p put below key sc₀ st memo
  refine ⟨ss, st', memo', run, fun below => ?_⟩
  have := nest_le (p := potential C) (sc := sc)
    (fun a c body s hs => stmtCost_child (s := .whileLoop a c body) List.mem_cons_self hs) nest
  have := below s hs
  simp only [potential] at *
  omega

/-- The spelling `uint[]…[]` with `k` arrays. -/
def arrayName : Nat → List Char
  | 0 => "uint".data
  | k + 1 => arrayName k ++ "[]".data

/-- The type it spells. -/
def arrayTy : Nat → RawTy
  | 0 => .named "uint"
  | k + 1 => .array (arrayTy k)

omit [FreshNames] in
/-- **The written type does not bound the nesting**: every number of arrays has a spelling that
weighs one. -/
theorem written_arrays (k : Nat) :
    abiTyExpr? (.name ⟨arrayName k⟩) = some (arrayTy k) ∧ weight C (.name ⟨arrayName k⟩) = 1 := by
  refine ⟨?_, by rw [weight]⟩
  induction k with
  | zero =>
    have ends : ¬(String.mk (arrayName 0)).endsWith "[]" = true := by
      rw [show ("[]" : String) = ⟨['[', ']']⟩ from rfl, Str.endsWith_mk]
      decide
    rw [abiTyExpr?_name, if_neg ends]; rfl
  | succ k ih =>
    have ends : (String.mk (arrayName (k + 1))).endsWith "[]" = true := by
      rw [show ("[]" : String) = ⟨['[', ']']⟩ from rfl, Str.endsWith_mk]
      simp [arrayName]
    have drop : (String.mk (arrayName (k + 1))).dropRight 2 = ⟨arrayName k⟩ := by
      rw [Str.dropRight_mk]; simp [arrayName]
    rw [abiTyExpr?_name, if_pos ends, drop, ih]
    rfl

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceDecodeCosts.bytesIndex_shifted' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms bytesIndex_shifted

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceDecodeCosts.sliceIndex_position' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sliceIndex_position

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceDecodeCosts.sliceAt_element' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sliceAt_element

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceDecodeCosts.sliceDecode_decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sliceDecode_decode

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceDecodeCosts.sliceCopy_body' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms sliceCopy_body

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceDecodeCosts.decode_internal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms decode_internal

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceDecodeCosts.value_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms value_iff

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceDecodeCosts.int256_fails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms int256_fails

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceDecodeCosts.prelude_cost' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms prelude_cost

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceDecodeCosts.prelude_unbounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms prelude_unbounded

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceDecodeCosts.nested_fails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms nested_fails

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceDecodeCosts.written_arrays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms written_arrays

end Solidity.ElabKnotLaws.RankClosed.SliceDecodeCosts
