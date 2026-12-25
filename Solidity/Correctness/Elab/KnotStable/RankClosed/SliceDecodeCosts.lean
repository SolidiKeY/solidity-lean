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
  blocks of `bool`, `address`, `uint` and `uint256`, and of `bytes` and `string`.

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

`decode_below` covers every other block of the decoder from the named hypothesis `DecodeRoom`,
which is sufficient, not claimed to be the weakest: whether narrow signed types, structs of values
and arrays of values stay below the call without it is open.

Before the landed potential, `level` counts how deep decode calls nest. Each request keeps it
(`decode_request`, `sliceDecode_request`); the copy of the byte string, if hoisting goes no deeper
(`copy_level`), and each block, at every type, lower it (`decode_drops`), where no enum has the name
of a decode call (`Uncounted`, `enum_fails`). Open: the level of the statements that open a view,
and, for a tuple, all but the level of its component requests (`tuple_request`). -/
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

/-! ## The nested reader and the internal decoder, with room -/

section Bounds
omit [FreshNames]

theorem bounds_below {d : ByteSrc} {o k : RawExpr} {e : Nat} (light : Light C d m e)
    (ho : weight C o + 10 < n) (hk : weight C k + 6 < n) (hm : m + 13 < n) :
    Below C sc n (abiBounds d o k) := by
  have := light.len
  simp only [Below, abiBounds, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true]
  constructor <;> statement_cost

theorem seqBounds_below {d : ByteSrc} {q k : RawExpr} {e : Nat} (stride : Nat) (light : Light C d m e)
    (hq : weight C q + 14 < n) (hk : weight C k + 6 < n) (hm : m + 13 < n) :
    Below C sc n (abiSeqBounds d stride k q) := by
  have := light.len
  unfold abiSeqBounds
  refine List.forall_mem_append.mpr ⟨List.forall_mem_singleton.mpr (by statement_cost), ?_⟩
  split
  · nofun
  · exact List.forall_mem_singleton.mpr (by statement_cost)

/-- A counting loop costs one more than its body. -/
theorem loop_below {i : String} {l : RawExpr} {b : List RawStmt} (hl : weight C l + 6 < n)
    (hn : 12 < n) (body : Below C sc (n - 1) b) :
    stmtCost C sc (.whileLoop {} (.binop .lt (.name i) l) b) < n := by
  refine stmtCost_lt (by omega) ?_ ?_
  · simp only [ElabV3.statementCallExprs, RawStmt.exprs, RawLoopSpec.exprs, Option.toList,
      List.flatMap_nil, List.nil_append, List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, and_true, weight, binary, BinOp.shortCircuits,
      Bool.false_eq_true, if_false]
    omega
  · simpa only [RawStmt.blocks, List.forall_mem_singleton] using body

end Bounds

mutual
/-- How far the nested reader of a type raises a cost: one for each loop, and four for each
struct, whose static members are read at a position one addition longer. -/
def depth : AbiTy → Nat
  | .val _ => 0
  | .bytes => 1
  | .arr e | .fixed e _ => 1 + depth e
  | .tuple _ ms => 4 + depths ms
/-- The maximum over the members of a struct. -/
def depths : List (String × AbiTy) → Nat
  | [] => 0
  | (_, t) :: ms => max (depth t) (depths ms)
end

omit [FreshNames] in
theorem depth_member {f : String} {t : AbiTy} {ms : List (String × AbiTy)} (h : (f, t) ∈ ms) :
    depth t ≤ depths ms := by
  induction ms with
  | nil => cases h
  | cons p ms ih =>
    obtain ⟨g, u⟩ := p
    simp only [depths]
    rcases List.mem_cons.mp h with h | h
    · cases h; omega
    · have := ih h; omega

/-- Room in `n` for every word read at a position of weight at most `q`, below `k` levels. -/
structure Room (C : Contract) (m e q k n : Nat) : Prop where
  reads : unit C + 32 + m + e + q + k < n
  convert : ∀ T w, Converts C T → weight C (.call T [.name w]) + 2 + k < n

omit [FreshNames] in
theorem Room.mono {e q k q' k' n' : Nat} (r : Room C m e q k n)
    (hq : q' + k' + n ≤ q + k + n') (hk : k' + n ≤ k + n') : Room C m e q' k' n' := by
  have := r.reads
  refine ⟨by omega, fun T w h => ?_⟩
  have := r.convert T w h
  omega

/-- One checked word: its statements, and a value that a declaration can hold. -/
theorem wordAt_cost {d : ByteSrc} {p : RawExpr} {k z : Nat} (kind : AbiKind) (light : Light C d m z)
    (room : Room C m z (weight C p) k n) :
    Obs (abiWordAt d kind p) fun out => Below C sc n out.1 ∧ weight C out.2 + 1 < n ∧
      (kind = .uint 256 → ∃ w, out.2 = .name w) := by
  have := room.reads
  have := light.two
  have := light.one
  unfold abiWordAt
  refine obs_any fun w => ?_
  split
  · rename_i ss v h
    obtain ⟨hs, hv⟩ := word_cost (C := C) (sc := sc) (n := n) h (reads light p) (by omega) (by omega)
      (fun _ => by omega)
    refine obs_pure ⟨List.forall_mem_append.mpr
      ⟨bounds_below light (by omega) (by simp only [weight]; omega) (by omega), hs⟩, ?_, ?_⟩
    · dsimp only
      rcases hv with hv | ⟨T, conv, rfl⟩
      · omega
      · have := room.convert T w conv; omega
    · rintro rfl
      rw [show (AbiKind.uint 256).tyName = "uint256" by decide] at h
      cases h
      exact ⟨w, rfl⟩
  · exact obs_throw

omit [FreshNames] in
private theorem forIn_obs {α β : Type} (xs : List α) (b : β) (f : α → β → ElabM (ForInStep β))
    (P : β → Prop) (hb : P b) (hf : ∀ a ∈ xs, ∀ b, P b → Obs (f a b) fun
      | .done b | .yield b => P b) : Obs (forIn xs b f) P := by
  induction xs generalizing b with
  | nil => simpa only [List.forIn_nil] using obs_pure hb
  | cons a xs ih =>
    rw [List.forIn_cons]
    refine obs_bind (hf a List.mem_cons_self b hb) fun step hs => ?_
    cases step with
    | done b => exact obs_pure hs
    | yield b => exact ih b hs fun a ha => hf a (List.mem_cons_of_mem _ ha)

/-- What stores a value `v` of the reader costs at most two more than `v` weighs. -/
abbrev Stores (C : Contract) (sc : ElabScope) (n : Nat) (put : RawExpr → RawStmt) : Prop :=
  ∀ v, weight C v + 1 < n → stmtCost C sc (put v) < n

omit [FreshNames] in
theorem index_stores (x i : String) (hn : 4 < n) :
    Stores C sc n fun v => .assign (.index (.name x) (.name i)) v := fun v hv => by statement_cost

/-- The reader of a sequence, from the reader of its element one level deeper. -/
theorem seqRead_below {d : ByteSrc} {e : AbiTy} {T : RawTy} {L q : RawExpr}
    {put : RawExpr → RawExpr → RawStmt} {below : List (String × Nat)} {key : String} {z : Nat}
    (light : Light C d m z) (hL : weight C L = 1)
    (hq : weight C q + 14 < n)
    (room : Room C m z 1 (1 + depth e) n)
    (element : ∀ pos i, Obs (abiReadGen C d e T (.name pos) (put (.name i)) below key)
      (Below C sc (n - 1))) :
    Obs (abiSeqReadGen C d e T L q put below key) (Below C sc n) := by
  have := room.reads
  have := light.two
  have := light.one
  rw [abiSeqReadGen_eq C d e T L q put below key]
  refine obs_any fun i => obs_any fun pos => obs_any fun qn => ?_
  dsimp only
  have loop {body : List RawStmt} (hbody : Below C sc (n - 1) body) : Below C sc n
      ([.decl (.named "uint") qn (some q)] ++ abiSeqBounds d e.headSize L (.name qn) ++
        [.decl (.named "uint") i (some (.num 0)), .whileLoop {} (.binop .lt (.name i) L)
          ([.decl (.named "uint") pos (some (.binop .add (.name qn)
            (.binop .mul (.num e.headSize) (.name i))))] ++ body ++
            [.assign (.name i) (.binop .add (.name i) (.num 1))])]) := by
    simp only [Below, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    refine ⟨⟨by statement_cost, seqBounds_below _ light (by simp only [weight]; omega) (by omega)
      (by omega)⟩, by statement_cost, loop_below (by omega) (by omega) ?_⟩
    simp only [Below, List.forall_mem_append, List.forall_mem_singleton]
    exact ⟨⟨by statement_cost, hbody⟩, by statement_cost⟩
  split
  · exact obs_bind (element pos i) fun body h => obs_pure (loop h)
  · refine obs_bind (wordAt_cost (C := C) (sc := sc) (n := n - 1) (k := 0) (.uint 256) light
      (room.mono (by simp only [weight]; omega) (by omega))) ?_
    rintro ⟨s1, off⟩ ⟨h1, _, name⟩
    obtain ⟨o, rfl⟩ := name rfl
    refine obs_any fun at0 => obs_bind (element at0 i) fun ss hss => obs_pure (loop ?_)
    simp only [Below, List.forall_mem_append, List.forall_mem_singleton]
    exact ⟨⟨⟨h1, bounds_below light (by simp only [weight]; omega) (by simp only [weight]; omega)
      (by omega)⟩, by statement_cost⟩, hss⟩

/-- **The nested reader** at every type: each statement costs less than any `n` with `Room`
for the type's `depth`. -/
theorem read_below {d : ByteSrc} {z : Nat} (light : Light C d m z) (t : AbiTy) (T : RawTy) (p : RawExpr)
    (put : RawExpr → RawStmt) (below : List (String × Nat)) (key : String) {n : Nat}
    (room : Room C m z (weight C p) (depth t) n) (store : Stores C sc n put) :
    Obs (abiReadGen C d t T p put below key) (Below C sc n) := by
  have := room.reads
  have := light.two
  have := light.one
  have := weight_pos (C := C) p
  have add := addN_weight (C := C) p 32
  have hp : weight C p + 14 < n := by omega
  have hq : weight C (p.addN 32) + 14 < n := by omega
  have named (x : String) : stmtCost C sc (put (.name x)) < n :=
    store _ (by simp only [weight]; omega)
  rw [abiReadGen_eq C d t T p put below key]
  match t with
  | .val k =>
    refine obs_bind (wordAt_cost (C := C) (sc := sc) k light room) ?_
    rintro ⟨ss, v⟩ ⟨hs, hv, _⟩
    dsimp only at hs hv ⊢
    have leaf (T : RawTy) (w : String) (b : Nat) {s : RawStmt} (hp : stmtCost C sc s < n) :
        Below C sc n (ss ++ [.decl T w (some v), .require (.binop .lt (.name w) (.num b)), s]) := by
      simp only [Below, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
        false_implies, implies_true, and_true]
      exact ⟨hs, by statement_cost, by statement_cost, hp⟩
    have plain : Below C sc n (ss ++ [put v]) :=
      List.forall_mem_append.mpr ⟨hs, List.forall_mem_singleton.mpr (store v hv)⟩
    split
    · exact obs_any fun w => obs_pure (leaf _ _ _ (named w))
    · split
      · rename_i E
        split
        · rename_i ms enum
          refine obs_any fun _ => obs_any fun w => obs_pure (leaf _ _ _ (store _ ?_))
          have := room.convert E w (.inr (.inr (.inr (by rw [enum]; rfl))))
          omega
        · exact obs_pure plain
      · exact obs_pure plain
  | .bytes =>
    simp only [depth] at *
    refine obs_bind (wordAt_cost (C := C) (sc := sc) (.uint 256) light room) ?_
    rintro ⟨s1, L⟩ ⟨h1, hL, _⟩
    dsimp only at h1 hL ⊢
    refine obs_any fun k => obs_any fun x => obs_any fun j => obs_pure ?_
    have byte := light.byte (.binop .add (p.addN 32) (.name j))
    simp only [weight, binary, BinOp.shortCircuits, Bool.false_eq_true, if_false] at byte
    simp only [Below, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
      false_implies, implies_true, and_true]
    refine ⟨⟨⟨h1, by statement_cost⟩, bounds_below light (by omega) (by simp only [weight]; omega)
      (by omega)⟩, by statement_cost, by statement_cost,
      loop_below (by simp only [weight]; omega) (by omega) ?_, named _⟩
    simp only [Below, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨by statement_cost, by statement_cost⟩
  | .arr e =>
    simp only [depth] at *
    refine obs_bind (wordAt_cost (C := C) (sc := sc) (.uint 256) light room) ?_
    rintro ⟨s1, L⟩ ⟨h1, hL, _⟩
    dsimp only at h1 hL ⊢
    refine obs_any fun k => obs_any fun x => obs_bind
      (seqRead_below light rfl hq (room.mono (by omega) (by omega)) fun pos i =>
          read_below light e _ _ _ _ _ (room.mono (by simp only [weight]; omega) (by omega))
            (index_stores _ i (by omega))) fun ss hss => obs_pure ?_
    simp only [Below, List.forall_mem_append, List.forall_mem_singleton]
    exact ⟨⟨⟨⟨⟨h1, by statement_cost⟩, seqBounds_below _ light (by omega) (by simp only [weight]; omega)
      (by omega)⟩, by statement_cost⟩, hss⟩, named _⟩
  | .fixed e k =>
    simp only [depth] at *
    refine obs_any fun x => obs_bind
      (seqRead_below light rfl hp (room.mono (by omega) (by omega)) fun pos i =>
          read_below light e _ _ _ _ _ (room.mono (by simp only [weight]; omega) (by omega))
            (index_stores _ i (by omega))) fun ss hss => obs_pure ?_
    simp only [Below, List.forall_mem_append, List.forall_mem_singleton]
    exact ⟨⟨⟨seqBounds_below _ light (by omega) (by simp only [weight]; omega)
      (by omega), by statement_cost⟩, hss⟩, named _⟩
  | .tuple s ms =>
    simp only [depth] at *
    refine obs_any fun x => ?_
    dsimp only
    refine obs_bind (P := fun st => Below C sc n st.2) (forIn_obs _ _ _ _ ?_ ?_) fun st hst =>
      obs_pure (List.forall_mem_append.mpr ⟨hst, List.forall_mem_singleton.mpr (named _)⟩)
    · simp only [Below, List.forall_mem_append, List.forall_mem_singleton]
      exact ⟨bounds_below light (by omega) (by simp only [weight]; omega) (by omega),
        by statement_cost⟩
    · rintro ⟨f, mt⟩ hm ⟨hp, ss⟩ hs
      have small := depth_member hm
      have := List.sizeOf_lt_of_mem hm
      have pos := addN_weight (C := C) p hp
      have store' : Stores C sc n fun v => .assign (.field (.name (toString x)) f) v := fun v hv => by
        statement_cost
      dsimp only at hs ⊢
      split
      · refine obs_bind (wordAt_cost (C := C) (sc := sc) (n := n) (k := 0) (.uint 256) light
          (room.mono (by omega) (by omega))) ?_
        rintro ⟨s1, off⟩ ⟨h1, _, name⟩
        obtain ⟨o, rfl⟩ := name rfl
        refine obs_any fun at0 => obs_bind (read_below light mt _ _ _ _ _
          (room.mono (by simp only [weight]; omega) (by omega)) store') fun r hr => obs_pure ?_
        simp only [Below, List.forall_mem_append, List.forall_mem_singleton]
        exact ⟨⟨⟨⟨hs, h1⟩, bounds_below light (by omega) (by simp only [weight]; omega) (by omega)⟩,
          by statement_cost⟩, hr⟩
      · refine obs_bind (read_below light mt _ _ _ _ _
          (room.mono (by omega) (by omega)) store') fun r hr => obs_pure ?_
        exact List.forall_mem_append.mpr ⟨hs, hr⟩
termination_by sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (simp at this; omega)

/-! ## The internal decoder, block by block -/

omit [FreshNames] in
theorem pairs_mem {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : AbiDecodePairs R xs ys) {y : β} (hy : y ∈ ys) : ∃ x, R x y := by
  induction h with
  | nil => cases hy
  | cons r _ ih => exact (List.mem_cons.mp hy).elim (fun e => ⟨_, e ▸ r⟩) ih

/-- The nesting that the reader of the type written `Te` adds. -/
def typeDepth (C : Contract) (Te : RawExpr) : Nat :=
  match abiDecodeTy? C Te with
  | some (t, _) => depth t
  | none => 0

/-- **The hypothesis that the landed potential does not meet in general**: the cutoff `n` leaves
room for the words of the source, for each conversion, and for the loops of the type. -/
abbrev DecodeRoom (C : Contract) (m z : Nat) (Te : RawExpr) (n : Nat) : Prop :=
  Room C m z 9 (1 + typeDepth C Te) n

/-- A word stored in a member, an element or a declaration. -/
theorem word_below {sc₀ : ElabScope} {d : ByteSrc} {kind : AbiKind} {o : RawExpr}
    {put : RawExpr → RawStmt} {ss : List RawStmt} {q k z : Nat} (light : Light C d m z)
    (room : Room C m z q k n) (hq : weight C o ≤ q) (store : Stores C sc n put)
    (h : AbiDecodeWord sc₀ d kind o put ss) : Below C sc n ss := by
  obtain ⟨w, reads', v, _, read, rfl⟩ := h
  have := room.reads
  obtain ⟨hs, hv⟩ := word_cost (C := C) (sc := sc) (n := n) read (reads light o) (by omega) (by omega)
    fun _ => by omega
  refine List.forall_mem_append.mpr ⟨hs, List.forall_mem_singleton.mpr (store v ?_)⟩
  rcases hv with hv | ⟨T, conv, rfl⟩
  · omega
  · have := room.convert T w conv; omega

/-- **Every block of the internal decoder** but the one of a byte string (`bytesBody_below`):
an enum, a value type, a nested type, a struct of values, and arrays of values. -/
theorem decode_below {sc₀ : ElabScope} {d : ByteSrc} {Te : RawExpr} {i words z : Nat}
    {ss : List RawStmt} (light : Light C d m z) (room : DecodeRoom C m z Te n)
    (block : AbiDecodeStmts C sc₀ Te d i (headCheck d words) ss) : Below C sc n ss := by
  have big := room.reads
  have := light.two
  have := light.one
  have head : stmtCost C sc (headCheck d words) < n :=
    headCheck_cost words (by have := light.len; omega)
  have num (k : Nat) : weight C (.num k) = 1 := by rw [weight]
  have word {T w : String} {ss : List RawStmt} {v : RawExpr}
      (h : abiDecodeAt T d w (.num (32 * i)) = some (ss, v)) : Below C sc n ss ∧ weight C v + 1 < n := by
    obtain ⟨hs, hv⟩ := word_cost (C := C) (sc := sc) (n := n) h (reads light _)
      (by omega) (by rw [num]; omega) fun _ => by rw [num]; omega
    refine ⟨hs, ?_⟩
    rcases hv with hv | ⟨T, conv, rfl⟩
    · rw [num] at hv; omega
    · have := room.convert T w conv; omega
  have nested {t : AbiTy} {T : RawTy} (ht : abiDecodeTy? C Te = some (t, T)) {p : RawExpr}
      (hp : weight C p = 1) : Room C m z (weight C p) (depth t) n := by
    have : typeDepth C Te = depth t := by unfold typeDepth; rw [ht]
    exact room.mono (by omega) (by omega)
  have declares (T : RawTy) (x : String) : Stores C sc n fun v => .declMemory T x (some v) :=
    fun v hv => by statement_cost
  have holds (T : RawTy) (x : String) : Stores C sc n fun v => .decl T x (some v) :=
    fun v hv => by statement_cost
  cases block with
  | enum ty w x ms reads v ht he hr =>
    have := room.convert ty w (.inr (.inr (.inr (by rw [he]; rfl))))
    simp only [Below, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    exact ⟨⟨head, (word hr).1⟩, by statement_cost, holds _ _ _ (by omega)⟩
  | value ty w x reads v ht he hk hr =>
    have := (word hr).2
    simp only [Below, List.forall_mem_append, List.forall_mem_singleton]
    exact ⟨⟨head, (word hr).1⟩, by statement_cost⟩
  | nested t T x ss hg hk ht hb hd hr =>
    obtain ⟨st, memo, st', memo', run⟩ := hr
    exact List.forall_mem_append.mpr ⟨List.forall_mem_singleton.mpr head,
      read_below light t T _ _ _ _ (nested ht (num _)) (declares T x) _ _ _ _ _ _ run⟩
  | nestedDyn t T x at0 s1 ss off hg hk ht hb hd hw hr =>
    obtain ⟨st, memo, st', memo', run⟩ := hr
    obtain ⟨ut, umemo, ut', umemo', wrun⟩ := hw
    have one : weight C (.name at0) = 1 := by rw [weight]
    have := wordAt_cost (C := C) (sc := sc) (.uint 256) light (nested ht (num _)) _ _ _ _ _ _ wrun
    have := this.2.1
    dsimp only at this
    simp only [Below, List.forall_mem_append, List.forall_mem_singleton]
    exact ⟨head, ⟨(wordAt_cost (.uint 256) light (nested ht (num _)) _ _ _ _ _ _ wrun).1,
      by statement_cost⟩, read_below light t T _ _ _ _ (nested ht one) (declares T x) _ _ _ _ _ _ run⟩
  | struct st ty x reads hg hk ht hr =>
    simp only [Below, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true, List.mem_flatten]
    refine ⟨⟨head, by statement_cost⟩, fun s ⟨r, hr', hs⟩ => ?_⟩
    obtain ⟨⟨⟨g, kk⟩, j⟩, h⟩ := pairs_mem hr hr'
    exact word_below light room (by rw [num]; omega) (fun v hv => by statement_cost) h s hs
  | fixed kk k ty x len reads hg hk ht hr =>
    simp only [Below, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true, List.mem_flatten]
    refine ⟨⟨head, by statement_cost⟩, fun s ⟨r, hr', hs⟩ => ?_⟩
    obtain ⟨j, h⟩ := pairs_mem hr hr'
    exact word_below light room (by rw [num]; omega) (fun v hv => by statement_cost) h s hs
  | array kk ty x o L j body hg hk ht hr =>
    have start : weight C ((RawExpr.name o).addN 32) = 5 := rfl
    have hy := reads (C := C) light (.num (32 * i))
    have hy' := reads (C := C) light (.name o)
    rw [num] at hy
    rw [show weight C (.name o) = 1 by rw [weight]] at hy'
    simp only [Below, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    refine ⟨⟨⟨⟨⟨head, assemble_below o 32 0 hy (by omega) (by omega)⟩,
      bounds_below light (by simp only [weight]; omega) (by simp only [weight]; omega) (by omega)⟩,
      assemble_below L 32 0 hy' (by omega) (by omega)⟩,
      seqBounds_below _ light (by omega) (by simp only [weight]; omega) (by omega)⟩,
      by statement_cost, by statement_cost, loop_below (by simp only [weight]; omega) (by omega) ?_⟩
    refine List.forall_mem_append.mpr ⟨word_below (q := 9) (k := 0) light (room.mono (by omega) (by omega))
      (by simp only [weight, start, binary, BinOp.shortCircuits, Bool.false_eq_true, if_false]; omega)
      (fun v hv => by statement_cost) hr, ?_⟩
    exact List.forall_mem_singleton.mpr (by statement_cost)

/-- The block of `abiDecodeBytesWith`: the head word `o`, the length `L`, the copy `x`. -/
def bytesBody (T : String) (d : ByteSrc) (h words : Nat) (o L x j : String) : List RawStmt :=
  [.require (.binop .ge d.len (.num (32 * words)))] ++ abiAssemble d o (.num h) 32 ++
    abiBounds d (.name o) (.num 32) ++ abiAssemble d L (.name o) 32 ++
    abiBounds d ((RawExpr.name o).addN 32) (.name L) ++ [
      .declMemory (.named T) x (some (.newArr (.named T) (.name L))),
      .decl (.named "uint") j (some (.num 0)),
      .whileLoop {} (.binop .lt (.name j) (.name L))
        [.assign (.index (.name x) (.name j)) (abiByte d (.binop .add ((RawExpr.name o).addN 32) (.name j))),
         .assign (.name j) (.binop .add (.name j) (.num 1))]]

/-- It is the block that production elaborates. -/
theorem bytesBody_eq (stmt : RawStmt → ElabM (SProg C)) (T : String) (d : ByteSrc) (h words : Nat) :
    abiDecodeBytesWith C stmt T d h words = (do
      let o := toString (← freshCapture "se")
      let L := toString (← freshCapture "se")
      let x := toString (← freshCapture "mv")
      let j := toString (← freshCapture "se")
      pure (← elabStmtsPWith C stmt (bytesBody T d h words o L x j), x)) := rfl

omit [FreshNames] in
/-- **`bytes` and `string`**: no conversion, no conditional. -/
theorem bytesBody_below {d : ByteSrc} {z : Nat} (light : Light C d m z) (T : String) (h words : Nat)
    (o L x j : String) (hm : m + 14 < n) (hz : z + 14 < n) : Below C sc n (bytesBody T d h words o L x j) := by
  have := light.two
  have := light.one
  have := light.len
  have start : weight C ((RawExpr.name o).addN 32) = 5 := rfl
  have hy := reads (C := C) light (.num h)
  have hy' := reads (C := C) light (.name o)
  have byte := light.byte (.binop .add ((RawExpr.name o).addN 32) (.name j))
  simp only [weight, start, binary, BinOp.shortCircuits, Bool.false_eq_true, if_false] at hy hy' byte
  simp only [Below, bytesBody, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true]
  refine ⟨⟨⟨⟨⟨by statement_cost, assemble_below o 32 0 hy (by omega) (by omega)⟩,
    bounds_below light (by simp only [weight]; omega) (by simp only [weight]; omega) (by omega)⟩,
    assemble_below L 32 0 hy' (by omega) (by omega)⟩,
    bounds_below light (by omega) (by simp only [weight]; omega) (by omega)⟩,
    by statement_cost, by statement_cost, loop_below (by simp only [weight]; omega) (by omega) ?_⟩
  simp only [Below, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨by statement_cost, by statement_cost⟩

section Source
variable {sc₀ : ElabScope} {H : RawExpr → ElabM (SProg C × RawExpr)}
  {M : RawExpr → ElabM (SProg C × String)} {b Te : RawExpr} {d : ByteSrc} {i words : Nat}

omit [FreshNames] in
/-- **`bytes` and `string`**, in every contract. -/
theorem decode_bytes (h : AbiDecodeSource C sc₀ H M b d) (T o L x j : String) :
    Below C sc (hoistCost C (internal b Te i words)) (bytesBody T d (32 * i) words o L x j) := by
  obtain ⟨m, z, light, hm, hz⟩ := source_light h Te i words
  exact bytesBody_below light T _ _ o L x j hm hz

end Source

/-! ## Nesting of decode calls

How deep the calls that decode are nested, as a first component before the landed potential.
It is `exprPotential` at reserves that count these calls and nothing else. The final potential is
not defined here. -/

section Level
omit [FreshNames]

/-- The calls that write a decoder's block, or request one that does. -/
def decoders : List String := ["abi.decode", abiDecodeName, "#sliceDecode"]

/-- Reserves that count nested decode calls and nothing else. -/
def decodeWeights : ElabV3.ExprWeights :=
  ⟨0, 0, fun _ => 0, 0, 0, fun _ => 0, fun f => if f ∈ decoders then 1 else 0, 0, 0⟩

/-- How deep decode calls nest in an expression, and the maximum of a list. -/
abbrev level (e : RawExpr) : Nat := ElabV3.exprPotential decodeWeights e
abbrev levels (es : List RawExpr) : Nat := ElabV3.exprPotentials decodeWeights es

/-- The maximum level of the expressions in a statement, at any depth. -/
def stmtLevel (s : RawStmt) : Nat := levels (s.flatMapDeep ElabV3.statementCallExprs)

/-- Every statement of a block, at any depth, has at most the level `n`. -/
abbrev Flat (n : Nat) (ss : List RawStmt) : Prop := ∀ s ∈ ss, stmtLevel s ≤ n

theorem levels_le {es : List RawExpr} : levels es ≤ n ↔ ∀ e ∈ es, level e ≤ n :=
  ⟨fun h _ he => Nat.le_trans (ElabV3.argument_le _ he) h, ElabV3.potentials_le _ _ _⟩

theorem stmtLevel_le {s : RawStmt} : stmtLevel s ≤ n ↔
    (∀ e ∈ ElabV3.statementCallExprs s, level e ≤ n) ∧ ∀ b ∈ s.blocks, Flat n b := by
  simp only [stmtLevel, levels_le]
  rw [RawStmt.flatMapDeep_eq]
  simp only [List.mem_append, List.mem_flatMap, Flat, stmtLevel, levels_le]
  exact ⟨fun h => ⟨fun e he => h e (.inl he), fun b hb t ht e he => h e (.inr ⟨b, hb, t, ht, he⟩)⟩,
    fun h e he => he.elim (h.1 e) fun ⟨b, hb, t, ht, he⟩ => h.2 b hb t ht e he⟩

theorem uncounted : sliceViewName ∉ decoders ∧ "#sliceDesc" ∉ decoders := by decide

end Level

/-- Compute levels, down to those of the variables. -/
local macro "level_omega" : tactic => `(tactic| (
  simp only [level, levels, ElabV3.exprPotential, ElabV3.exprPotentials, decodeWeights, uncounted,
    if_false, Nat.zero_add] at *
  try omega))

/-- Split a block into its statements. -/
local macro "each_stmt" : tactic => `(tactic|
  simp only [Flat, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true])

/-- The level of a statement without blocks. -/
local macro "stmt_level" : tactic => `(tactic| (
  refine stmtLevel_le.mpr ⟨?_, by
    simp only [RawStmt.blocks, List.not_mem_nil, false_implies, implies_true]⟩
  simp only [ElabV3.statementCallExprs, RawStmt.exprs, Option.toList, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, and_true]
  try level_omega))

section Blocks
omit [FreshNames]

theorem loop_level {i : String} {l : RawExpr} {b : List RawStmt} (hl : level l ≤ n)
    (body : Flat n b) : stmtLevel (.whileLoop {} (.binop .lt (.name i) l) b) ≤ n := by
  refine stmtLevel_le.mpr ⟨?_, by simpa only [RawStmt.blocks, List.forall_mem_singleton] using body⟩
  simp only [ElabV3.statementCallExprs, RawStmt.exprs, RawLoopSpec.exprs, Option.toList,
    List.flatMap_nil, List.nil_append, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true]
  level_omega

theorem addN_level (o : RawExpr) (k : Nat) : level (o.addN k) ≤ level o := by
  unfold RawExpr.addN
  split <;> first | exact Nat.le_refl _ | (split <;> level_omega)

/-- A byte source whose length and offset have at most the level `n`. -/
structure Source (n : Nat) (d : ByteSrc) : Prop where
  len : level d.len ≤ n
  byte : ∀ o, level o ≤ n → level (abiByte d o) ≤ n

/-- **No enum has the name of a decode call**, since an enum is read by a call of its name. Each
use must supply this: nothing in `Contract` excludes the name (`enum_fails`). -/
abbrev Uncounted (C : Contract) : Prop := ∀ f ∈ decoders, lookupBy f C.enums = none

/-- No decode call has the name of a narrow integer or a `bytesN`. -/
theorem decoder_name (f : String) (h : f ∈ decoders) : narrowTy? f = none ∧ bytesTy? f = none := by
  have other (l : List Char) (u : l.take 4 ≠ "uint".data) (i : l.take 3 ≠ "int".data)
      (b : l.take 5 ≠ "bytes".data) : narrowTy? ⟨l⟩ = none ∧ bytesTy? ⟨l⟩ = none := by
    have starts {p : List Char} (h : l.take p.length ≠ p) : (String.mk l).startsWith ⟨p⟩ = false :=
      (Str.startsWith_mk l p).trans (decide_eq_false h)
    unfold narrowTy? bytesTy?
    rw [show (String.mk l).startsWith "uint" = false from starts u,
      show (String.mk l).startsWith "int" = false from starts i,
      show (String.mk l).startsWith "bytes" = false from starts b]
    exact ⟨by dsimp only [Bool.false_eq_true, if_false]; split <;> rfl, rfl⟩
  simp only [decoders, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> exact other _ (by decide) (by decide) (by decide)

/-- A conversion of a word is not counted. -/
theorem convert_level (plain : Uncounted C) {T : String} (conv : Converts C T) (w : String) :
    level (.call T [.name w]) = 0 := by
  have : T ∉ decoders := fun h => by
    rcases conv with rfl | h' | h' | h'
    · exact absurd h (by decide)
    · rw [(decoder_name T h).1] at h'; cases h'
    · rw [(decoder_name T h).2] at h'; cases h'
    · rw [plain T h] at h'; cases h'
  simp only [level, ElabV3.exprPotential, ElabV3.exprPotentials, decodeWeights, this, if_false,
    Nat.max_self]

section Words
variable {d : ByteSrc} {o k q : RawExpr} (src : Source n d)
include src

theorem assemble_level (w : String) (m : Nat) (ho : level o ≤ n) :
    Flat n (abiAssemble d w o m) := by
  refine List.forall_mem_cons.mpr ⟨?_, List.forall_mem_map.mpr fun j _ => ?_⟩
  · have := src.byte o ho; stmt_level
  · have := src.byte _ (Nat.le_trans (addN_level o (j + 1)) ho); stmt_level

theorem zeros_level (ps : List Nat) (ho : level o ≤ n) : Flat n (abiZeros d o ps) :=
  List.forall_mem_map.mpr fun p _ => by
    have := src.byte _ (Nat.le_trans (addN_level o p) ho); stmt_level

theorem bounds_level (ho : level o ≤ n) (hk : level k ≤ n) : Flat n (abiBounds d o k) := by
  have := src.len
  unfold abiBounds; each_stmt
  constructor <;> stmt_level

theorem seqBounds_level (stride : Nat) (hq : level q ≤ n) (hk : level k ≤ n) :
    Flat n (abiSeqBounds d stride k q) := by
  have := src.len
  unfold abiSeqBounds
  refine List.forall_mem_append.mpr ⟨List.forall_mem_singleton.mpr (by stmt_level), ?_⟩
  split
  · nofun
  · exact List.forall_mem_singleton.mpr (by stmt_level)

theorem headCheck_level (words : Nat) : stmtLevel (headCheck d words) ≤ n := by
  have := src.len
  unfold headCheck
  split
  · split <;> stmt_level
  · stmt_level

/-- One word: its reads, and its value. -/
theorem decodeAt_level (plain : Uncounted C) {T w : String} {v : RawExpr} {ss : List RawStmt}
    (ho : level o ≤ n) (h : abiDecodeAt T d w o = some (ss, v)) : Flat n ss ∧ level v ≤ n := by
  have at' (j : Nat) : level (o.addN j) ≤ n := Nat.le_trans (addN_level o j) ho
  have byte (j : Nat) := src.byte _ (at' j)
  have conv {T : String} (h : Converts C T) : level (.call T [.name w]) ≤ n :=
    convert_level plain h w ▸ Nat.zero_le _
  have name : level (.name w) ≤ n := Nat.zero_le _
  unfold abiDecodeAt at h
  dsimp only at h
  split at h
  · cases h
    have := byte 31
    exact ⟨List.forall_mem_append.mpr ⟨zeros_level src _ ho, List.forall_mem_singleton.mpr
      (by stmt_level)⟩, by level_omega⟩
  split at h
  · cases h
    exact ⟨List.forall_mem_append.mpr ⟨zeros_level src _ ho, assemble_level src _ _ (at' _)⟩, name⟩
  split at h
  · cases h; exact ⟨assemble_level src _ _ ho, name⟩
  split at h
  · cases h; exact ⟨assemble_level src _ _ ho, conv (.inl rfl)⟩
  split at h
  · rename_i narrow
    cases h
    exact ⟨List.forall_mem_append.mpr ⟨zeros_level src _ ho, assemble_level src _ _ (at' _)⟩,
      conv (.inr (.inl (by rw [narrow]; rfl)))⟩
  · rename_i k narrow
    cases h
    refine ⟨List.forall_mem_append.mpr ⟨List.forall_mem_map.mpr fun j _ => ?_,
      assemble_level src _ _ (at' _)⟩, conv (.inr (.inl (by rw [narrow]; rfl)))⟩
    have := byte j; have := byte (32 - k / 8); stmt_level
  · rename_i bytes _ _
    cases h
    exact ⟨List.forall_mem_append.mpr ⟨zeros_level src _ (at' _), assemble_level src _ _ ho⟩,
      conv (.inr (.inr (.inl (by rw [bytes]; rfl))))⟩
  · cases h

/-- The block of `bytes` and `string`. -/
theorem bytesBody_level (T : String) (h words : Nat) (o L x j : String) :
    Flat n (bytesBody T d h words o L x j) := by
  have := src.len
  have := src.byte (.binop .add ((RawExpr.name o).addN 32) (.name j)) (Nat.zero_le _)
  unfold bytesBody; each_stmt
  refine ⟨⟨⟨⟨⟨by stmt_level, assemble_level src _ _ (Nat.zero_le _)⟩,
    bounds_level src (Nat.zero_le _) (Nat.zero_le _)⟩, assemble_level src _ _ (Nat.zero_le _)⟩,
    bounds_level src (Nat.zero_le _) (Nat.zero_le _)⟩, by stmt_level, by stmt_level,
    loop_level (Nat.zero_le _) ?_⟩
  each_stmt
  exact ⟨by stmt_level, by stmt_level⟩

end Words
end Blocks

section Nested
variable {d : ByteSrc}

/-- What stores a value adds no level. -/
abbrev Puts (n : Nat) (put : RawExpr → RawStmt) : Prop := ∀ v, level v ≤ n → stmtLevel (put v) ≤ n

theorem wordAt_level (src : Source n d) (plain : Uncounted C) (kind : AbiKind) {p : RawExpr}
    (hp : level p ≤ n) : Obs (abiWordAt d kind p) fun out => Flat n out.1 ∧ level out.2 ≤ n := by
  unfold abiWordAt
  refine obs_any fun w => ?_
  split
  · rename_i ss v h
    have ⟨hs, hv⟩ := decodeAt_level src plain hp h
    exact obs_pure ⟨List.forall_mem_append.mpr ⟨bounds_level src hp (Nat.zero_le _), hs⟩, hv⟩
  · exact obs_throw

theorem seqRead_level (src : Source n d) (plain : Uncounted C) {e : AbiTy} {T : RawTy}
    {L q : RawExpr} {put : RawExpr → RawExpr → RawStmt} {below : List (String × Nat)} {key : String}
    (hL : level L ≤ n) (hq : level q ≤ n)
    (element : ∀ pos i, Obs (abiReadGen C d e T (.name pos) (put (.name i)) below key) (Flat n)) :
    Obs (abiSeqReadGen C d e T L q put below key) (Flat n) := by
  rw [abiSeqReadGen_eq C d e T L q put below key]
  refine obs_any fun i => obs_any fun pos => obs_any fun qn => ?_
  dsimp only
  have loop {body : List RawStmt} (hbody : Flat n body) : Flat n
      ([.decl (.named "uint") qn (some q)] ++ abiSeqBounds d e.headSize L (.name qn) ++
        [.decl (.named "uint") i (some (.num 0)), .whileLoop {} (.binop .lt (.name i) L)
          ([.decl (.named "uint") pos (some (.binop .add (.name qn)
            (.binop .mul (.num e.headSize) (.name i))))] ++ body ++
            [.assign (.name i) (.binop .add (.name i) (.num 1))])]) := by
    each_stmt
    refine ⟨⟨by stmt_level, seqBounds_level src _ (Nat.zero_le _) hL⟩, by stmt_level,
      loop_level hL ?_⟩
    each_stmt
    exact ⟨⟨by stmt_level, hbody⟩, by stmt_level⟩
  split
  · exact obs_bind (element pos i) fun body h => obs_pure (loop h)
  · refine obs_bind (wordAt_level src plain (.uint 256) (Nat.zero_le _)) fun ⟨s1, off⟩ ⟨h1, hoff⟩ =>
      obs_any fun at0 => obs_bind (element at0 i) fun ss hss => obs_pure (loop ?_)
    dsimp only at h1 hoff ⊢
    each_stmt
    exact ⟨⟨⟨h1, bounds_level src (Nat.zero_le _) hoff⟩, by stmt_level⟩, hss⟩

/-- **The nested reader** at every type, whatever its depth. -/
theorem read_level (src : Source n d) (plain : Uncounted C) (t : AbiTy) (T : RawTy) (p : RawExpr)
    (put : RawExpr → RawStmt) (below : List (String × Nat)) (key : String) (hp : level p ≤ n)
    (store : Puts n put) : Obs (abiReadGen C d t T p put below key) (Flat n) := by
  have add (k : Nat) : level (p.addN k) ≤ n := Nat.le_trans (addN_level p k) hp
  have named (x : String) : stmtLevel (put (.name x)) ≤ n := store _ (Nat.zero_le _)
  have index (x i : String) : Puts n fun v => .assign (.index (.name x) (.name i)) v :=
    fun v hv => by stmt_level
  rw [abiReadGen_eq C d t T p put below key]
  match t with
  | .val k =>
    refine obs_bind (wordAt_level src plain k hp) fun ⟨ss, v⟩ ⟨hs, hv⟩ => ?_
    dsimp only at hs hv ⊢
    have leaf (T : RawTy) (w : String) (b : Nat) {s : RawStmt} (hp : stmtLevel s ≤ n) :
        Flat n (ss ++ [.decl T w (some v), .require (.binop .lt (.name w) (.num b)), s]) := by
      each_stmt
      exact ⟨hs, by stmt_level, by stmt_level, hp⟩
    have direct : Flat n (ss ++ [put v]) :=
      List.forall_mem_append.mpr ⟨hs, List.forall_mem_singleton.mpr (store v hv)⟩
    split
    · exact obs_any fun w => obs_pure (leaf _ _ _ (named w))
    · split
      · split
        · rename_i ms enum
          exact obs_any fun _ => obs_any fun w => obs_pure (leaf _ _ _ (store _
            (convert_level plain (.inr (.inr (.inr (by rw [enum]; rfl)))) w ▸ Nat.zero_le _)))
        · exact obs_pure direct
      · exact obs_pure direct
  | .bytes =>
    refine obs_bind (wordAt_level src plain (.uint 256) hp) fun ⟨s1, L⟩ ⟨h1, hL⟩ => ?_
    dsimp only at h1 hL ⊢
    refine obs_any fun k => obs_any fun x => obs_any fun j => obs_pure ?_
    have byte := src.byte (.binop .add (p.addN 32) (.name j)) (by have := add 32; level_omega)
    each_stmt
    refine ⟨⟨⟨h1, by stmt_level⟩, bounds_level src (add 32) (Nat.zero_le _)⟩, by stmt_level,
      by stmt_level, loop_level (Nat.zero_le _) ?_, named _⟩
    each_stmt
    exact ⟨by stmt_level, by stmt_level⟩
  | .arr e =>
    refine obs_bind (wordAt_level src plain (.uint 256) hp) fun ⟨s1, L⟩ ⟨h1, hL⟩ => ?_
    dsimp only at h1 hL ⊢
    refine obs_any fun k => obs_any fun x => obs_bind
      (seqRead_level src plain (Nat.zero_le _) (add 32) fun pos i =>
        read_level src plain e _ _ _ _ _ (Nat.zero_le _) (index _ i)) fun ss hss => obs_pure ?_
    each_stmt
    exact ⟨⟨⟨⟨⟨h1, by stmt_level⟩, seqBounds_level src _ (add 32) (Nat.zero_le _)⟩, by stmt_level⟩,
      hss⟩, named _⟩
  | .fixed e k =>
    refine obs_any fun x => obs_bind
      (seqRead_level src plain (Nat.zero_le _) hp fun pos i =>
        read_level src plain e _ _ _ _ _ (Nat.zero_le _) (index _ i)) fun ss hss => obs_pure ?_
    each_stmt
    exact ⟨⟨⟨seqBounds_level src _ hp (Nat.zero_le _), by stmt_level⟩, hss⟩, named _⟩
  | .tuple s ms =>
    refine obs_any fun x => ?_
    dsimp only
    refine obs_bind (P := fun st => Flat n st.2) (forIn_obs _ _ _ _ ?_ ?_) fun st hst =>
      obs_pure (List.forall_mem_append.mpr ⟨hst, List.forall_mem_singleton.mpr (named _)⟩)
    · exact List.forall_mem_append.mpr ⟨bounds_level src hp (Nat.zero_le _),
        List.forall_mem_singleton.mpr (by stmt_level)⟩
    · rintro ⟨f, mt⟩ hm ⟨at', ss⟩ hs
      have := List.sizeOf_lt_of_mem hm
      have member : Puts n fun v => .assign (.field (.name (toString x)) f) v := fun v hv => by
        stmt_level
      dsimp only at hs ⊢
      split
      · refine obs_bind (wordAt_level src plain (.uint 256) (add at')) fun ⟨s1, off⟩ ⟨h1, hoff⟩ =>
          obs_any fun at0 => obs_bind (read_level src plain mt _ _ _ _ _ (Nat.zero_le _) member)
            fun r hr => obs_pure ?_
        dsimp only at h1 hoff ⊢
        each_stmt
        exact ⟨⟨⟨⟨hs, h1⟩, bounds_level src hp hoff⟩, by stmt_level⟩, hr⟩
      · exact obs_bind (read_level src plain mt _ _ _ _ _ (add at') member) fun r hr =>
          obs_pure (List.forall_mem_append.mpr ⟨hs, hr⟩)
termination_by sizeOf t
decreasing_by
  all_goals simp_wf
  all_goals first | omega | (simp at this; omega)

/-- A word stored in a member, an element or a declaration. -/
theorem word_level {sc₀ : ElabScope} (src : Source n d) (plain : Uncounted C) {kind : AbiKind}
    {o : RawExpr} {put : RawExpr → RawStmt} {ss : List RawStmt} (ho : level o ≤ n)
    (store : Puts n put) (h : AbiDecodeWord sc₀ d kind o put ss) : Flat n ss := by
  obtain ⟨w, reads, v, _, read, rfl⟩ := h
  have ⟨hs, hv⟩ := decodeAt_level src plain ho read
  exact List.forall_mem_append.mpr ⟨hs, List.forall_mem_singleton.mpr (store v hv)⟩

/-- Every block of the internal decoder but the one of a byte string (`bytesBody_level`). -/
theorem decode_level {sc₀ : ElabScope} {Te : RawExpr} {i words : Nat} {ss : List RawStmt}
    (src : Source n d) (plain : Uncounted C)
    (block : AbiDecodeStmts C sc₀ Te d i (headCheck d words) ss) : Flat n ss := by
  have head := headCheck_level src words
  have zero {e : RawExpr} (h : level e = 0) : level e ≤ n := h ▸ Nat.zero_le _
  have declares (T : RawTy) (x : String) : Puts n fun v => .declMemory T x (some v) :=
    fun v hv => by stmt_level
  cases block with
  | enum ty w x ms reads v ht he hr =>
    have := zero (convert_level plain (.inr (.inr (.inr (by rw [he]; rfl)))) w)
    each_stmt
    exact ⟨⟨head, (decodeAt_level src plain (zero rfl) hr).1⟩, by stmt_level, by stmt_level⟩
  | value ty w x reads v ht he hk hr =>
    have ⟨hs, hv⟩ := decodeAt_level src plain (zero rfl) hr
    each_stmt
    exact ⟨⟨head, hs⟩, by stmt_level⟩
  | nested t T x ss hg hk ht hb hd hr =>
    obtain ⟨st, memo, st', memo', run⟩ := hr
    exact List.forall_mem_append.mpr ⟨List.forall_mem_singleton.mpr head,
      read_level src plain t T _ _ _ _ (zero rfl) (declares T x) _ _ _ _ _ _ run⟩
  | nestedDyn t T x at0 s1 ss off hg hk ht hb hd hw hr =>
    obtain ⟨st, memo, st', memo', run⟩ := hr
    obtain ⟨ut, umemo, ut', umemo', wrun⟩ := hw
    have ⟨h1, hoff⟩ := wordAt_level src plain _ (zero rfl) _ _ _ _ _ _ wrun
    dsimp only at h1 hoff
    each_stmt
    exact ⟨head, ⟨h1, by stmt_level⟩,
      read_level src plain t T _ _ _ _ (zero rfl) (declares T x) _ _ _ _ _ _ run⟩
  | struct st ty x reads hg hk ht hr =>
    each_stmt
    refine ⟨⟨head, by stmt_level⟩, fun s hs => ?_⟩
    obtain ⟨r, hr', hs⟩ := List.mem_flatten.mp hs
    obtain ⟨⟨⟨g, kk⟩, j⟩, h⟩ := pairs_mem hr hr'
    exact word_level src plain (zero rfl) (fun v hv => by stmt_level) h s hs
  | fixed kk k ty x len reads hg hk ht hr =>
    each_stmt
    simp only [List.mem_flatten]
    refine ⟨⟨head, by stmt_level⟩, fun s ⟨r, hr', hs⟩ => ?_⟩
    obtain ⟨j, h⟩ := pairs_mem hr hr'
    exact word_level src plain (zero rfl) (fun v hv => by stmt_level) h s hs
  | array kk ty x o L j body hg hk ht hr =>
    each_stmt
    refine ⟨⟨⟨⟨⟨head, assemble_level src _ _ (zero rfl)⟩, bounds_level src (zero rfl) (zero rfl)⟩,
      assemble_level src _ _ (zero rfl)⟩, seqBounds_level src _ (zero rfl) (zero rfl)⟩,
      by stmt_level, by stmt_level, loop_level (zero rfl) (List.forall_mem_append.mpr
        ⟨word_level src plain (zero rfl) (fun v hv => by stmt_level) hr,
          List.forall_mem_singleton.mpr (by stmt_level)⟩)⟩

end Nested

/-! ### Against the calls -/

section Calls
omit [FreshNames]
variable {b b' Te view : RawExpr} {i words : Nat}

/-- A decode call is one level above its arguments. -/
theorem decoder_level {f : String} (counted : f ∈ decoders) (args : List RawExpr) :
    level (.call f args) = 1 + levels args := by
  simp only [level, levels, ElabV3.exprPotential, decodeWeights, counted, if_true]

/-- The copy of the byte string, where its hoisted value `b'` is no deeper than `b`. The landed
half is `decode_copy`. -/
theorem copy_level (deep : level b' ≤ level b) (x : String) :
    stmtLevel (.declMemory (.named "bytes") x (some b')) < level (internal b Te i words) := by
  rw [decoder_level (by decide), Nat.add_comm, Nat.lt_succ_iff]
  stmt_level

/-- **`abi.decode`** requests the internal decoder at its own level. -/
theorem decode_request (b Te : RawExpr) (words : Nat) :
    level (internal b Te 0 words) = level (.call "abi.decode" [b, Te]) := by
  rw [decoder_level (by decide), decoder_level (by decide)]
  level_omega

/-- **`#sliceDecode`** requests `abi.decode` at no more than its own level.
The statements that open the view are not covered. -/
theorem sliceDecode_request {t : String} {v : SliceView} {pre : List RawStmt} (rest : List RawExpr)
    (h : inlineSliceOpen t view = .ok (v, pre)) :
    level (.call "abi.decode" (.call sliceViewName [.name v.base, v.off, v.len] :: rest)) ≤
      level (.call "#sliceDecode" (view :: rest)) := by
  have sub (e o : RawExpr) : level (sliceSub e o) ≤ max (level e) (level o) := by
    unfold sliceSub; split <;> level_omega
  have len : level v.len ≤ _ := sub v.fin v.off
  rw [decoder_level (by decide), decoder_level (by decide)]
  rcases ElabCallHeight.inlineSliceOpen_cases t view v pre h with ⟨rfl, _⟩ | ⟨b, i, j, rfl⟩
  · level_omega
  · have atom (e : RawExpr) (h : ElabSliceOpen.BoundAtom e) : level e = 0 := by
      unfold ElabSliceOpen.BoundAtom at h
      split at h <;> first | rfl | cases h
    obtain ⟨ho, hf⟩ := ElabSliceOpen.inlineSliceOpen_raw_atoms t b i j v pre h
    have := atom _ ho; have := atom _ hf; level_omega

/-- **Decoding into a tuple**: each component that production requests is no deeper than the
`abi.decode` in the declaration. The landed half is not proved here. -/
theorem tuple_request (x : String) (ts : List RawExpr) (d : RawExpr) (i : Nat) :
    level ((abiDecodeHeads C x ts (if d.isSliceView then d else .name x)).2 i) ≤
      level (.call "abi.decode" [d, .tuple ts]) := by
  have type : level ts[i]! ≤ levels ts := by
    by_cases h : i < ts.length
    · rw [getElem!_pos ts i h]; exact ElabV3.argument_le _ (List.getElem_mem h)
    · rw [getElem!_neg ts i h]; exact Nat.zero_le _
  rw [abiDecodeHeads, decoder_level (by decide), decoder_level (by decide)]
  split <;> level_omega

variable {sc₀ : ElabScope} {H : RawExpr → ElabM (SProg C × RawExpr)}
  {M : RawExpr → ElabM (SProg C × String)} {d : ByteSrc}

/-- The source of a call is no deeper than the call's arguments. -/
theorem source_level (h : AbiDecodeSource C sc₀ H M b d) :
    Source (levels [b, Te, .num i, .num words]) d := by
  cases h with
  | view base o L h =>
    subst h
    constructor
    · simp only [ByteSrc.len, Option.getD]; level_omega
    · intro p hp
      unfold abiByte
      split <;> dsimp only <;> try (split <;> rename_i off _ <;> cases off)
      all_goals level_omega
  | memory P Q b' x _ _ _ => exact ⟨Nat.zero_le _, fun p hp => by unfold abiByte; level_omega⟩

/-- **Every block of the decoder is below its call**, at any type and any depth: its statements
are one level lower. A pair with `level` first needs no `DecodeRoom` for this step. -/
theorem decode_drops [FreshNames] (source : AbiDecodeSource C sc₀ H M b d) (plain : Uncounted C)
    {sc₁ : ElabScope} {ss : List RawStmt}
    (block : AbiDecodeStmts C sc₁ Te d i (headCheck d words) ss ∨
      ∃ T o L x j, ss = bytesBody T d (32 * i) words o L x j) :
    ∀ s ∈ ss, stmtLevel s < level (internal b Te i words) := by
  have src := source_level (Te := Te) (i := i) (words := words) source
  intro s hs
  rw [decoder_level (by decide), Nat.add_comm, Nat.lt_succ_iff]
  rcases block with block | ⟨T, o, L, x, j, rfl⟩
  · exact decode_level src plain block s hs
  · exact bytesBody_level src T _ _ o L x j s hs

/-- **An enum with the name of a decode call fails**: the decoder's block for it declares a value
as deep as the call. No Solidity source is claimed to have such an enum. -/
theorem enum_fails [FreshNames] {ty w y : String} {ms : List Name} {reads : List RawStmt} {v : RawExpr}
    (counted : ty ∈ decoders) (he : lookupBy ty C.enums = some ms)
    (hr : abiDecodeAt "uint8" d w (.num (32 * i)) = some (reads, v))
    (fw : AbiDecodeFresh sc₀ "se" w) (fy : AbiDecodeFresh sc₀ "se" y) (x : String) :
    ∃ ss, AbiDecodeStmts C sc₀ (.name ty) d i (headCheck d words) ss ∧
      ∃ s ∈ ss, ¬stmtLevel s < level (internal (.name x) (.name ty) i words) := by
  refine ⟨_, .enum ty w y ms reads v rfl he hr fw fy, _,
    List.mem_append_right _ (.tail _ (.head _)), fun h => ?_⟩
  have := (stmtLevel_le.mp (Nat.le_refl (stmtLevel
    (.decl (.named ty) y (some (.call ty [.name w])))))).1 _ (List.mem_singleton.mpr rfl)
  rw [decoder_level counted] at this
  rw [decoder_level (by decide)] at h
  level_omega

end Calls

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

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceDecodeCosts.read_below' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms read_below

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceDecodeCosts.decode_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms decode_bytes

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceDecodeCosts.decode_below' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms decode_below

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceDecodeCosts.decode_drops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms decode_drops

/-- info: 'Solidity.ElabKnotLaws.RankClosed.SliceDecodeCosts.enum_fails' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms enum_fails

end Solidity.ElabKnotLaws.RankClosed.SliceDecodeCosts
