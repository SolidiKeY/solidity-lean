import Solidity.Correctness.Elab.KnotStable.RankPotential.Builtin

/-! The inequalities of the generic call tail (`CallTailBounds`) at `potential`. -/
namespace Solidity.ElabKnotLaws.RankPotential
open Semantics ElabV2 ElabAgree
variable {C : Contract} {charge : Bool} {sc : ElabScope}

/-- The statements a structural node writes stay below the node. -/
private theorem generated_lt {e : RawExpr} {s : RawStmt}
    (g : HoistCallTailDecreases.Generated (Within C charge) e s) :
    stmtCharge C sc charge s < weight C e := by
  cases g with
  | @power a b a' b' _ T r i ha hb hs =>
    have := weight_pos (C := C) a
    refine power_lt (m := max (weight C a) (weight C b)) (fun c => ?_) (fun c => ?_) (by omega) ?_ hs
    · have := output_weight ha c; omega
    · have := output_weight hb c; omega
    · simp only [weight, binary]; omega
  | @shortCircuit op a b a' _ x short ha hs =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    simp only [weight, short_binary short]
    rcases hs with rfl | rfl
    · each_root
    · split <;> each_root
  | @ternary c a b c' _ T x hc hs =>
    have := weight_pos (C := C) c
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    simp only [weight]
    rcases hs with rfl | rfl | rfl <;> each_root
  | @assign l r r' hr => have := output_weight hr; simp only [weight]; each_root
  | opAssign op l r => simp only [weight]; each_root

/-- Whatever hoisting an expression requests costs at most the expression. -/
private theorem request_le {e : RawExpr} {i : Call}
    (r : HoistCallTailDecreases.Requests C (Within C charge) e i) :
    potential C charge i sc ≤ weight C e := by
  induction r with
  | call => exact Nat.le_refl _
  | named f ns args =>
    refine Nat.le_of_lt (named_weight (fun a ha => ?_) (memberCount_named C f ns args))
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp ha
    cases h : lookupBy g (ns.zip args) with
    | none => exact .inr rfl
    | some a => exact .inl (List.of_mem_zip (lookupBy_eq_some_mem h)).2
  | operand ha _ ih => exact Nat.le_trans ih (Nat.le_of_lt (operand_weight ha))
  | generated g => exact Nat.le_of_lt (generated_lt g)

/-- A dispatch over candidates compares a tag once per candidate. -/
private theorem tree_charge {tag : RawExpr} {ys : List String} {dst : String} {fail : RawStmt}
    (hf : fail ∈ [.revert, .revertRaw (.bytesLit ((encodePanic 0x51).map UInt8.toNat))])
    (cands : List (String × Nat)) (hc : ∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true) :
    let t := HoistCallTailDecreases.dispatchTree tag (ys.map .name) dst fail cands
    roots C sc charge (t.flatMapDeep ElabV3.statementCallExprs) ≤ 4 + weight C tag ∧
      CalleeKernel.stmtWeight t ≤ 2 * cands.length + 1 := by
  have pos := weight_pos (C := C) tag
  induction cands with
  | nil =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    have := bytes_root (C := C) (sc := sc) (charge := charge) ((encodePanic 0x51).map UInt8.toNat)
    rcases hf with rfl | rfl <;>
      simp only [HoistCallTailDecreases.dispatchTree, List.foldr_nil, RawStmt.flatMapDeep,
        ElabV3.statementCallExprs, RawStmt.exprs, List.append_nil, roots, CalleeKernel.stmtWeight,
        List.length_nil] <;> omega
  | cons c cands ih =>
    have ⟨ih, size⟩ := ih fun c h => hc c (List.mem_cons_of_mem _ h)
    have hd := hc c List.mem_cons_self
    have test : root C sc charge (.binop .eqB tag (.num c.2)) ≤ 4 + weight C tag :=
      Nat.le_trans (root_le _) (by
        simp only [weight, binary, BinOp.shortCircuits, Bool.false_eq_true, if_false]; omega)
    have dest : root C sc charge (.name dst) ≤ 1 := root_le _
    have call : root C sc charge (.call c.1 (ys.map .name)) ≤ 3 := by
      have := names_weights (C := C) ys
      cases charge <;> simp only [root, hd, or_true, if_true, Bool.false_eq_true, if_false] <;> omega
    simp only [HoistCallTailDecreases.dispatchTree, List.foldr_cons] at ih size ⊢
    simp only [RawStmt.flatMapDeep, ElabV3.statementCallExprs, RawStmt.exprs, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, roots,
      CalleeKernel.stmtWeight, CalleeKernel.listWeight, List.length_cons]
    omega

/-- The called function value and its arguments weigh less than the call by a unit. -/
private theorem callee_weight {f : String} {args : List RawExpr} {h : RawExpr} {rest : List RawExpr}
    (callee : HoistCallTailDecreases.Callee sc f args h rest) :
    unit C + weight C h ≤ weight C (.call f args) + 1 ∧
      unit C + weights C rest ≤ weight C (.call f args) ∧
      (weight C h = 1 ∨ unit C + weight C h ≤ weight C (.call f args)) := by
  have := unit_le_reserve (C := C) f args.length
  rcases callee with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> simp only [weight, weights, true_or, and_true] <;>
    omega

/-- **The call tail.** -/
theorem potential_callTailBounds (C : Contract) (charge : Bool) :
    HoistCallTailDecreases.CallTailBounds C (Within C charge) (potential C charge) where
  argument sc f args a i ha r := by
    have := request_le (sc := sc) r
    have := weight_le_weights (C := C) ha
    have := unit_le_reserve (C := C) f args.length
    show _ < weight C (.call f args)
    simp only [weight, unit] at *; omega
  callRet sc f args args' res w resNew h := by
    have := unit_le_reserve (C := C) f args.length
    have prepared (c : charge = true) : weights C args' ≤ weights C args :=
      weights_le.mpr fun b hb => by
        rcases h b hb with ha | ⟨a, ha, out⟩
        · exact weight_le_weights ha
        · exact Nat.le_trans (output_weight out c) (weight_le_weights ha)
    show (if charge then 1 + weights C args' else 0) < weight C (.call f args)
    simp only [weight, unit] at *
    split
    · have := prepared ‹_›; omega
    · omega
  lateCopy sc f args T y x := by
    have := unit_le_reserve (C := C) f args.length
    show stmtCharge C sc charge _ < weight C (.call f args)
    simp only [weight, unit] at *; each_root
  structCapture sc f args a n m y ha := by
    have := unit_le_reserve (C := C) f args.length
    have := weight_le_weights (C := C) ha
    show stmtCharge C sc charge _ < weight C (.call f args)
    simp only [weight, unit] at *
    unfold ElabV3.StructLiterals.capture
    split <;> each_root
  structWrite sc f args values x s hv hs := by
    have := unit_le_reserve (C := C) f args.length
    have hp : weights C values ≤ max 1 (weights C args) := by
      rcases hv with rfl | ⟨ys, rfl⟩
      · omega
      · have := names_weights (C := C) ys; omega
    show stmtCharge C sc charge _ < weight C (.call f args)
    simp only [ElabV3.StructLiterals.writes, List.mem_cons, List.mem_map] at hs
    simp only [weight, unit] at *
    rcases hs with rfl | ⟨⟨m, a⟩, hm, rfl⟩
    · each_root
    · have := weight_le_weights (C := C) (List.of_mem_zip hm).2
      each_root
  push sc b b' T x h := by
    have := unit_le_reserve (C := C) callValueName [RawExpr.field b "push"].length
    show stmtCharge C sc charge _ < weight C (.call callValueName [.field b "push"])
    simp only [weight, weights, unit] at *
    each_root
  redirect sc g rest h := by
    have := Nat.mul_le_mul_left (unit C) (ElabV3.call_cost_le g)
    have h9 : ElabCallHeight.cost callValueName = 9 := rfl
    simp only [potential, weight, weights, callReserve, h9, if_true, List.length_cons]
    split <;> omega
  dispatchCapture sc f args h rest callee T y e s he hs := by
    have ⟨h1, h2, _⟩ := callee_weight (C := C) callee
    have : weight C e + 2 < weight C (.call f args) := by
      have : 16 ≤ unit C := by unfold unit; omega
      rcases he with rfl | he | ⟨z, rfl⟩
      · omega
      · have := weight_le_weights (C := C) he; omega
      · have := weight_pos (C := C) h; simp only [weight] at *; omega
    show stmtCharge C sc charge s < weight C (.call f args)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    generalize weight C (.call f args) = n at *
    rcases hs with rfl | rfl | rfl | rfl <;> each_root
  dispatchTree sc f args h rest callee tag dst fail ys cands ht len count hc hf := by
    have ⟨h1, _, h3⟩ := callee_weight (C := C) callee
    have ⟨charged, size⟩ := tree_charge (C := C) (charge := charge) (tag := tag) (ys := ys)
      (dst := dst) hf cands hc
    show stmtCharge C sc charge _ < weight C (.call f args)
    have : weight C tag = 1 ∨ unit C + weight C tag ≤ weight C (.call f args) := by
      rcases ht with rfl | ⟨t, rfl⟩
      · exact h3
      · exact .inl (by simp only [weight])
    have := weight_pos (C := C) h
    simp only [stmtCharge, unit] at *
    omega

end Solidity.ElabKnotLaws.RankPotential
