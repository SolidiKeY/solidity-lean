import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Builtin

/-! `potential` at the generic call tail: `TailBounds`, which is `CallTailBounds` with two
fields restricted to the calls production hands to the tail. -/
namespace Solidity.ElabKnotLaws.RankPotential
open Semantics ElabV2 ElabAgree HoistCallTailDecreases

variable {C : Contract} {sc : ElabScope}

/-- `address(…)`, or a literal of bytes. Production answers both before any dispatch or call result;
`address` only where no function has that name. -/
def Early (f : String) (args : List RawExpr) : Prop :=
  f = "address" ∨ (RawExpr.call f args).bytesLit?.isSome = true

/-- `CallTailBounds` with `callRet` and `dispatchTree` restricted; the other fields are the
landed ones. A result (`callRet`) is not asked of an `Early` call whose name is undeclared, nor of
`#callValue` with more arguments than it was written with (`prepared_length_conflict`). A dispatch
(`dispatchTree`) is not asked of an `Early` call: byte literals have a conflict
(`dispatch_literal_conflict`), `address` has none stated. The landed `callTailBelow` takes
`CallTailBounds`; it cannot use this until it asks the two fields as restricted here. -/
structure TailBounds (C : Contract) (R : RawExpr → RawExpr → Prop) (p : Call → ElabScope → Nat) :
    Prop where
  argument : ∀ sc f args a i, a ∈ args → Requests C R a i → p i sc < p (.hoist (.call f args)) sc
  callRet : ∀ sc f args args' res w resNew, Prepared R args args' →
    (Early f args → sc.funs.any (·.1 == f) = true) →
    (f = callValueName → args'.length ≤ args.length) →
    p (.callRet f args' res w false false resNew false) sc < p (.hoist (.call f args)) sc
  lateCopy : ∀ sc f args T y x,
    p (.stmt (.declMemory T y (some (.name x)))) sc < p (.hoist (.call f args)) sc
  structCapture : ∀ sc f args a n m y, a ∈ args →
    p (.stmt (ElabV3.StructLiterals.capture n (m, a) y)) sc < p (.hoist (.call f args)) sc
  structWrite : ∀ sc f args values x s, (values = args ∨ ∃ ys : List String, values = ys.map .name) →
    s ∈ ElabV3.StructLiterals.writes C f values x → p (.stmt s) sc < p (.hoist (.call f args)) sc
  push : ∀ sc b b' T x, R b b' → p (.stmt (.declStoragePush T x b')) sc <
    p (.hoist (.call callValueName [.field b "push"])) sc
  redirect : ∀ sc g rest, sc.funs.any (·.1 == g) = true →
    p (.hoist (.call g rest)) sc < p (.hoist (.call callValueName (.name g :: rest))) sc
  dispatchCapture : ∀ sc f args h rest, Callee sc f args h rest → ∀ T y e s,
    (e = h ∨ e ∈ rest ∨ ∃ z, e = .name z) →
    s ∈ [.decl T y (some e), .declMemory T y (some e), .declStorage T y (some e),
      .declMemory T y none] → p (.stmt s) sc < p (.hoist (.call f args)) sc
  dispatchTree : ∀ sc f args h rest, Callee sc f args h rest → ¬ Early f args →
    ∀ tag dst fail (ys : List String) cands, (tag = h ∨ tag ∈ rest ∨ ∃ t, tag = .name t) →
    ys.length = rest.length → cands.length ≤ C.funs.length →
    (∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true) →
    fail ∈ [.revert, .revertRaw (.bytesLit ((encodePanic 0x51).map UInt8.toNat))] →
    p (.stmt (CallArm.memoryChain tag dst (ys.map .name) fail cands)) sc <
      p (.hoist (.call f args)) sc

/-- `TailBounds` asks no more than `CallTailBounds`. -/
theorem tailBounds_of {R : RawExpr → RawExpr → Prop} {p : Call → ElabScope → Nat}
    (b : CallTailBounds C R p) : TailBounds C R p :=
  { b with
    callRet := fun sc f args args' res w n h _ _ => b.callRet sc f args args' res w n h
    dispatchTree := fun sc f args h rest callee _ => b.dispatchTree sc f args h rest callee }

/-- A statement that a structural node writes costs less than the node. -/
private theorem generated_lt {e : RawExpr} {s : RawStmt}
    (g : HoistCallTailDecreases.Generated (Within C) e s) : stmtCost C sc s < weight C e := by
  have u := sixteen_le_unit (C := C)
  cases g with
  | @power a b a' b' _ T r i ha hb hs =>
    have pa := weight_pos (C := C) a
    have out {a a' : RawExpr} (h : Output (Within C) a a') : weight C a' ≤ weight C a := by
      rcases h with ⟨x, rfl⟩ | h
      · exact weight_pos a
      · exact h
    refine power_lt (m := max (weight C a) (weight C b))
      (Nat.le_trans (out ha) (Nat.le_max_left ..)) (Nat.le_trans (out hb) (Nat.le_max_right ..)) ?_ hs
    simp only [weight, binary]; omega
  | @shortCircuit op a b a' _ x short ha hs =>
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    simp only [weight, short_binary short, Within] at *
    rcases hs with rfl | rfl
    · statement_cost
    · split <;> statement_cost
  | @ternary c a b c' _ T x hc hs =>
    have := weight_pos (C := C) c
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    simp only [weight, Within] at *
    rcases hs with rfl | rfl | rfl <;> statement_cost
  | @assign l r r' hr =>
    have hr : weight C r' ≤ weight C r := by
      rcases hr with ⟨x, rfl⟩ | h
      · exact weight_pos r
      · exact h
    simp only [weight]; statement_cost
  | opAssign op l r => simp only [weight]; statement_cost

/-- What hoisting an expression requests costs at most the expression's weight. -/
private theorem request_le {e : RawExpr} {i : Call} (r : Requests C (Within C) e i) :
    potential C i sc ≤ weight C e := by
  induction r with
  | call f args => exact hoistCost_le (.call f args)
  | named f ns args =>
    refine Nat.le_trans (hoistCost_le (.call f _))
      (Nat.le_of_lt (named_weight (fun a ha => ?_) (memberCount_named C f ns args)))
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp ha
    cases h : lookupBy g (ns.zip args) with
    | none => exact .inr rfl
    | some a => exact .inl (List.of_mem_zip (lookupBy_eq_some_mem h)).2
  | operand ha _ ih => exact Nat.le_trans ih (Nat.le_of_lt (operand_weight ha))
  | generated g => exact Nat.le_of_lt (generated_lt g)

/-- The assignment of a declared candidate, called on names, is light. -/
theorem candidate_charge {g : String} {as : List RawExpr} (h : sc.funs.any (·.1 == g) = true)
    (names : weights C as ≤ 1) : charge C sc true (.call g as) ≤ 9 := by
  simp only [charge, root, h, or_true, if_true]
  split <;> omega

private theorem raw_cost (e : RawExpr) :
    stmtCost C sc (.revertRaw e) = 1 + max (max (hoistCost C e) 0) 0 := rfl

/-- A chain with a test per candidate costs one more for each. -/
theorem tree_cost {tag : RawExpr} {as : List RawExpr} {dst : String} {fail : RawStmt}
    (hf : fail = .revert ∨ fail = .revertRaw (.bytesLit ((encodePanic 0x51).map UInt8.toNat)))
    (names : weights C as ≤ 1) (cands : List (String × Nat))
    (hc : ∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true) :
    stmtCost C sc (CallArm.memoryChain tag dst as fail cands) ≤ cands.length + 10 + weight C tag := by
  induction cands with
  | nil =>
    have := bytes_cost (C := C) ((encodePanic 0x51).map UInt8.toNat)
    rcases hf with rfl | rfl
    · show 1 + max 0 0 ≤ _; omega
    · show stmtCost C sc (.revertRaw _) ≤ _; rw [raw_cost]; omega
  | cons c cands ih =>
    have ih := ih fun c h => hc c (List.mem_cons_of_mem _ h)
    have call := candidate_charge (C := C) (hc c List.mem_cons_self) names
    have pos := weight_pos (C := C) tag
    have test : hoistCost C (.binop .eqB tag (.num c.2)) = 4 + max (weight C tag) 1 := by
      simp only [hoistCost, weight, binary, BinOp.shortCircuits, Bool.false_eq_true, if_false]
    have assign : stmtCost C sc (.assign (.name dst) (.call c.1 as)) ≤ 10 := by
      show 1 + max (max 1 (max (charge C sc true (.call c.1 as)) 0)) 0 ≤ _
      omega
    have : stmtCost C sc (CallArm.memoryChain tag dst as fail (c :: cands)) =
        1 + max (max (hoistCost C (.binop .eqB tag (.num c.2))) 0)
          (max (max (stmtCost C sc (.assign (.name dst) (.call c.1 as))) 0)
            (max (stmtCost C sc (CallArm.memoryChain tag dst as fail cands)) 0)) := rfl
    simp only [List.length_cons]
    omega

/-- **The requests of the Hoist arm at the call tail.** -/
theorem potential_tailBounds (C : Contract) : TailBounds C (Within C) (potential C) where
  argument sc f args a i ha r := by
    have := request_le (sc := sc) r
    have := weight_le_weights (C := C) ha
    have := weights_lt_hoistCost (C := C) f args
    show _ < hoistCost C (.call f args)
    omega
  callRet sc f args args' res w resNew h early count := by
    have low : weights C args' ≤ weights C args := weights_le.mpr fun b hb => by
      rcases h b hb with ha | ⟨a, ha, ⟨x, rfl⟩ | out⟩
      · exact weight_le_weights ha
      · exact Nat.le_trans (weight_pos a) (weight_le_weights ha)
      · exact Nat.le_trans out (weight_le_weights ha)
    show callCost C sc f args' < hoistCost C (.call f args)
    have := weights_lt_hoistCost (C := C) f args
    unfold callCost
    split
    · omega
    · rename_i known
      have pos := unit_le_reserve (C := C) f args'.length
      have : hoistCost C (.call f args) = weight C (.call f args) := by
        rw [hoistCost, if_neg]
        intro e
        refine known ⟨?_, early e⟩
        rintro rfl
        rcases e with e | e
        · exact absurd e (by decide)
        · simp [RawExpr.bytesLit?, callValueName, bytesLitName] at e
      rw [this, call_weight, call_weight]
      unfold unit at pos
      simp only [callReserve] at *
      split
      · have := count ‹_›; simp only [*, if_true] at pos ⊢; omega
      · simp only [*, if_false] at pos ⊢; omega
  lateCopy sc f args T y x := by
    have := weights_lt_hoistCost (C := C) f args
    show stmtCost C sc _ < hoistCost C (.call f args)
    statement_cost
  structCapture sc f args a n m y ha := by
    have := weights_lt_hoistCost (C := C) f args
    have := weight_le_weights (C := C) ha
    show stmtCost C sc _ < hoistCost C (.call f args)
    unfold ElabV3.StructLiterals.capture
    split <;> statement_cost
  structWrite sc f args values x s hv hs := by
    have := weights_lt_hoistCost (C := C) f args
    have hp : weights C values ≤ max 1 (weights C args) := by
      rcases hv with rfl | ⟨ys, rfl⟩
      · omega
      · have := names_weights (C := C) ys; omega
    show stmtCost C sc _ < hoistCost C (.call f args)
    simp only [ElabV3.StructLiterals.writes, List.mem_cons, List.mem_map] at hs
    rcases hs with rfl | ⟨⟨m, a⟩, hm, rfl⟩
    · statement_cost
    · have := weight_le_weights (C := C) (List.of_mem_zip hm).2
      statement_cost
  push sc b b' T x h := by
    have := weights_lt_hoistCost (C := C) callValueName [RawExpr.field b "push"]
    show stmtCost C sc _ < hoistCost C (.call callValueName [.field b "push"])
    simp only [weights, weight, Within] at *
    statement_cost
  redirect sc g rest h := by
    refine Nat.lt_of_le_of_lt (hoistCost_le (.call g rest)) ?_
    have := Nat.mul_le_mul_left (unit C) (ElabV3.call_cost_le g)
    have h9 : ElabCallHeight.cost callValueName = 9 := rfl
    show _ < weight C (.call callValueName (.name g :: rest))
    simp only [weight, weights, callReserve, h9, if_true, List.length_cons]
    split <;> omega
  dispatchCapture sc f args h rest callee T y e s he hs := by
    have := weights_lt_hoistCost (C := C) f args
    have : weight C e ≤ max 1 (weights C args) := by
      (rcases callee with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rcases he with rfl | he | ⟨z, rfl⟩ <;>
        first | simp only [weight, weights] | skip) <;> first | omega | (have := weight_le_weights (C := C) he; omega)
    show stmtCost C sc s < hoistCost C (.call f args)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> statement_cost
  dispatchTree sc f args h rest callee late tag dst fail ys cands ht _ count hc hf := by
    have chain := tree_cost (C := C) (tag := tag) (dst := dst) (by simpa using hf) (names_weights ys)
      cands hc
    have : weight C tag ≤ max 1 (weights C args) := by
      (rcases callee with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rcases ht with rfl | ht | ⟨z, rfl⟩ <;>
        first | simp only [weight, weights] | skip) <;>
        first | omega | (have := weight_le_weights (C := C) ht; omega)
    have := unit_le_reserve (C := C) f args.length
    show stmtCost C sc _ < hoistCost C (.call f args)
    rw [hoistCost, if_neg (show ¬(_ ∨ _) from late), call_weight]
    unfold unit at this
    omega

end Solidity.ElabKnotLaws.RankPotential
