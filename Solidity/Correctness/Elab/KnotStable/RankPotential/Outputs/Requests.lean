import Solidity.Correctness.Elab.KnotStable.RankPotential.Weight

/-! The expressions that the call arms of `hoistWith` build and hoist again weigh
no more than the call they replace. Each inequality is about raw syntax: the
units of `ElabCallHeight.cost` pay for the operators a replacement adds. -/
namespace Solidity.ElabKnotLaws.RankPotential
open Semantics

variable {C : Contract}

theorem weights_cons (a : RawExpr) (args : List RawExpr) :
    weights C (a :: args) = max (weight C a) (weights C args) := by simp only [weights]

/-- Only `#callValue` reserves for the number of its arguments. -/
theorem reserve_eq {f : String} {n : Nat} (cost : ElabCallHeight.cost f = n)
    (ordinary : f ≠ callValueName) (count : Nat) : callReserve C f count = unit C * n := by
  simp only [callReserve, cost, if_neg ordinary, Nat.add_zero]

theorem call_weight_of_cost {f : String} {n : Nat} (cost : ElabCallHeight.cost f = n)
    (ordinary : f ≠ callValueName) (args : List RawExpr) :
    weight C (.call f args) = unit C * n + weights C args := by
  simp only [weight, reserve_eq cost ordinary]

theorem argument_weight (f : String) {a : RawExpr} {args : List RawExpr} (h : a ∈ args) :
    weight C a ≤ weight C (.call f args) := by
  have := weight_le_weights (C := C) h
  simp only [weight]; omega

/-- The direct call of a function value's name, whatever the name. -/
theorem redirect_weight (g : String) (rest : List RawExpr) :
    weight C (.call g rest) ≤ weight C (.call callValueName (.name g :: rest)) := by
  have cost : ElabCallHeight.cost g ≤ 9 := by
    unfold ElabCallHeight.cost; split <;> first | decide | (split <;> decide)
  have units := Nat.mul_le_mul_left (unit C) cost
  have top : ElabCallHeight.cost callValueName = 9 := rfl
  simp only [weight, weights_cons, callReserve, if_true, top, List.length_cons]
  split <;> omega

theorem sliceAdd_weight (o k : RawExpr) :
    weight C (sliceAdd o k) ≤ 4 + max (weight C o) (weight C k) := by
  unfold sliceAdd
  split <;> simp only [weight, binary, BinOp.shortCircuits, Bool.false_eq_true, if_false] <;> omega

theorem sliceSub_weight (e o : RawExpr) :
    weight C (sliceSub e o) ≤ 4 + max (weight C e) (weight C o) := by
  unfold sliceSub
  split <;> simp only [weight, binary, BinOp.shortCircuits, Bool.false_eq_true, if_false] <;> omega

/-- An opened view's offset and length are bounded by the view. -/
theorem slice_open_weight {t : String} {view : RawExpr} {v : SliceView} {pre : List RawStmt}
    (h : inlineSliceOpen t view = .ok (v, pre)) :
    weight C v.off ≤ weight C view ∧ weight C v.len ≤ weight C view := by
  have len := sliceSub_weight (C := C) v.fin v.off
  change weight C v.len ≤ _ at len
  rcases ElabCallHeight.inlineSliceOpen_cases t view v pre h with ⟨rfl, _⟩ | ⟨b, i, j, rfl⟩
  · rw [call_weight_of_cost (n := 1) rfl (by decide)]
    simp only [weights, unit]; omega
  · have atom (e : RawExpr) (h : ElabSliceOpen.BoundAtom e) : weight C e ≤ 2 := by
      unfold ElabSliceOpen.BoundAtom at h
      split at h <;> simp_all only [weight] <;> omega
    obtain ⟨ho, hf⟩ := ElabSliceOpen.inlineSliceOpen_raw_atoms t b i j v pre h
    have := atom _ ho
    have := atom _ hf
    rw [call_weight_of_cost (n := 1) rfl (by decide)]
    simp only [unit]; omega

/-- The indexing that replaces `#sliceAt`. -/
theorem slice_at_weight {t : String} {view k : RawExpr} {v : SliceView} {pre : List RawStmt}
    (h : inlineSliceOpen t view = .ok (v, pre)) :
    weight C (.index (.name v.base) (.call "#sliceIndex"
      [v.off, v.len, k, .field (.name v.base) "length"])) ≤
      weight C (.call "#sliceAt" [view, k]) := by
  have := slice_open_weight (C := C) h
  simp only [weight, reserve_eq (C := C) (f := "#sliceIndex") (n := 3) rfl (by decide),
    reserve_eq (C := C) (f := "#sliceAt") (n := 6) rfl (by decide), weights, unit]
  omega

theorem slice_length_weight {t : String} {view : RawExpr} {v : SliceView} {pre : List RawStmt}
    (h : inlineSliceOpen t view = .ok (v, pre)) :
    weight C v.len ≤ weight C (.call "#sliceLength" [view]) :=
  Nat.le_trans (slice_open_weight h).2 (argument_weight _ List.mem_cons_self)

/-- The decoding that replaces `#sliceDecode`. -/
theorem slice_decode_weight {t : String} {view : RawExpr} {v : SliceView} {pre : List RawStmt}
    (rest : List RawExpr) (h : inlineSliceOpen t view = .ok (v, pre)) :
    weight C (.call "abi.decode" (.call sliceViewName [.name v.base, v.off, v.len] :: rest)) ≤
      weight C (.call "#sliceDecode" (view :: rest)) := by
  have := slice_open_weight (C := C) h
  have := weight_pos (C := C) view
  rw [call_weight_of_cost (n := 2) rfl (by decide),
    call_weight_of_cost (n := 5) rfl (by decide), weights_cons, weights_cons,
    call_weight_of_cost (n := 1) rfl (by decide)]
  simp only [weights, weight, unit]
  omega

/-- The offset addition that replaces `#sliceIndex`, at a held index. -/
theorem slice_index_weight (off len past : RawExpr) {k k' : RawExpr}
    (hk : weight C k' ≤ weight C k) :
    weight C (sliceAdd off k') ≤ weight C (.call "#sliceIndex" [off, len, k, past]) := by
  have := sliceAdd_weight (C := C) off k'
  rw [call_weight_of_cost (n := 3) rfl (by decide)]
  simp only [weights, unit]
  omega

/-- The shift and mask that replace `#bytesIndex`, at held operands. -/
theorem bytes_index_weight {b i b' i' : RawExpr} (n : Nat) (hb : weight C b' ≤ weight C b)
    (hi : weight C i' ≤ weight C i) :
    weight C (.binop .mod (.binop .shr b'
      (.binop .mulW (.num 8) (.binop .subW (.num (n - 1)) i'))) (.num 256)) ≤
      weight C (.call "#bytesIndex" [b, i, .num n]) := by
  rw [call_weight_of_cost (n := 6) rfl (by decide)]
  simp only [weight, weights, binary, BinOp.shortCircuits, Bool.false_eq_true, if_false, unit]
  omega

/-- The two hashes that replace `erc7201`. -/
theorem erc7201_weight (a : RawExpr) :
    let first : RawExpr := .call "uint256" [.call "keccak256" [a]]
    let before : RawExpr := .binop .subW first (.num 1)
    let second : RawExpr := .call "uint256" [.call "keccak256" [.call "abi.encode" [before]]]
    weight C (.binop .band second (.num (2 ^ 256 - 256))) ≤ weight C (.call "erc7201" [a]) := by
  simp only [weight, reserve_eq (C := C) (f := "uint256") (n := 1) rfl (by decide),
    reserve_eq (C := C) (f := "keccak256") (n := 1) rfl (by decide),
    reserve_eq (C := C) (f := "abi.encode") (n := 1) rfl (by decide),
    reserve_eq (C := C) (f := "erc7201") (n := 8) rfl (by decide),
    weights, binary, BinOp.shortCircuits, Bool.false_eq_true, if_false, unit]
  omega

/-- The internal request of `abi.decode`. -/
theorem decode_weight (b T : RawExpr) (n : Nat) :
    weight C (.call abiDecodeName [b, T, .num 0, .num n]) ≤
      weight C (.call "abi.decode" [b, T]) := by
  have := weight_pos (C := C) b
  rw [call_weight_of_cost (n := 1) rfl (by decide), call_weight_of_cost (n := 2) rfl (by decide)]
  simp only [weights, weight]
  omega

/-- The cast that reads a byte prefix's captured word. -/
theorem prefix_cast_weight (f : String) (a : RawExpr) {n : Nat} (hn : n ≤ 32) (w : String) :
    weight C (.call (tyName .uint (8 * n)) [.name w]) ≤ weight C (.call f [a]) := by
  have table : ∀ k : Fin 33, ElabCallHeight.cost (tyName .uint (8 * k.val)) = 1 ∧
    tyName .uint (8 * k.val) ≠ callValueName := by decide
  have here := table ⟨n, by omega⟩
  have := weight_pos (C := C) a
  have := unit_le_reserve (C := C) f [a].length
  rw [call_weight_of_cost here.1 here.2]
  simp only [weights, weight]
  omega

end Solidity.ElabKnotLaws.RankPotential
