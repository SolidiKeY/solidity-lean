import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.EncodingNesting
import Solidity.Correctness.Elab.KnotStable.HoistDecodeConditional
import Solidity.Correctness.Elab.HoistSliceCopyCongruence
import Solidity.Correctness.Elab.KnotStable.RankPotential.Outputs.Requests
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential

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

Not covered yet: the statements that open a view, the decoder's blocks for byte strings, enums,
structs, arrays and nested types, and decoding into a tuple, whose parent is a statement. -/
namespace Solidity.ElabKnotLaws.RankClosed.SliceDecodeCosts
open Semantics RankPotential ElabControlProof ElabAgree ElabAgree.HoistBuiltinDecreases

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

end Solidity.ElabKnotLaws.RankClosed.SliceDecodeCosts
