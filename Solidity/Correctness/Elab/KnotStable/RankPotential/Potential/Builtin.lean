import Solidity.Correctness.Elab.KnotStable.HoistStructuralDecreases
import Solidity.Correctness.Elab.KnotStable.HoistBuiltinDecreases.BoundsV2
import Solidity.Correctness.Elab.KnotStable.RankPotential.Conflicts
import Solidity.Correctness.Elab.KnotStable.RankPotential.Potential.Charge

/-! `potential` at the built-in calls (`potential_memberBounds`), and what every potential
within `MemberBounds` meets: the bounds of the structural traversal and version 2 of
the built-in bounds. -/
namespace Solidity.ElabKnotLaws.RankPotential
open Semantics ElabV2 ElabAgree ElabCaptureProof

variable {C : Contract} {sc : ElabScope} {R : RawExpr → RawExpr → Prop} {p : Call → ElabScope → Nat}

/-- **The structural traversal** needs no more than `MemberBounds`. -/
theorem MemberBounds.structural (b : MemberBounds C R p) (sc : ElabScope) :
    HoistStructuralDecreases.StructuralBounds C R p sc where
  operand _ nc a ha := b.request sc _ a (.operand ha) fun _ _ _ he => by
    subst he; simp [HoistBuiltinDecreases.operands] at ha
  named f ns args := b.request sc _ _ (.namedCall C f ns args) (memberCount_named C f ns args)
  statement e _ s g := b.statement sc e s g

/-- **Version 2 of the built-in bounds**, at the requests production makes. -/
theorem MemberBounds.version2 (b : MemberBounds C R p) :
    HoistBuiltinDecreases.BuiltinBoundsV2 (HoistBuiltinDecreases.MemberRequest C)
      (HoistBuiltinDecreases.Generated R) p where
  request sc e a r := b.request sc e a r.request (by
    cases r with
    | operand h => intro _ _ _ he; subst he; simp [HoistBuiltinDecreases.operands] at h
    | named f ns args => exact memberCount_named C f ns args
    | ecrecover => intro _ _ _ he; cases he)
  statement := b.statement

private theorem nums_weights (ns : List Nat) : weights C (ns.map .num) ≤ 1 :=
  weights_le.mpr fun a ha => by obtain ⟨n, _, rfl⟩ := List.mem_map.mp ha; simp only [weight]; omega

theorem names_weights (ys : List String) : weights C (ys.map .name) ≤ 1 :=
  weights_le.mpr fun a ha => by obtain ⟨n, _, rfl⟩ := List.mem_map.mp ha; simp only [weight]; omega

theorem bytes_cost (bs : List Nat) : hoistCost C (.bytesLit bs) ≤ 9 := by
  have := nums_weights (C := C) bs
  have lit : (RawExpr.call bytesLitName (bs.map .num)).bytesLit?.isSome = true := by
    simp only [RawExpr.bytesLit?, beq_self_eq_true, if_true, Option.isSome_iff_exists]
    refine ⟨bs, ?_⟩
    induction bs with
    | nil => rfl
    | cons b bs ih => simp [ih (nums_weights _)]
  simp only [RawExpr.bytesLit, hoistCost, lit, or_true, if_true]
  omega

theorem short_binary {op : BinOp} (h : op.shortCircuits = true) : binary C op = unit C + 8 := by
  cases op <;> first | rfl | cases h

theorem sixteen_le_unit : 16 ≤ unit C := by unfold unit; omega

private theorem atom_weight {e : RawExpr} (h : CaptureAtom e) : weight C e ≤ unit C + 1 := by
  have := sixteen_le_unit (C := C)
  rcases captureAtom_cases e h with ⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨b, rfl⟩ | ⟨x, rfl⟩ | ⟨bs, rfl⟩
  case inr.inr.inr.inr =>
    have := nums_weights (C := C) bs
    have : weight C (.bytesLit bs) = unit C * 1 + 0 + weights C (bs.map .num) := rfl
    omega
  all_goals simp only [weight]; omega

/-- Compare a concrete statement with `n`, its expressions by weight. -/
scoped syntax "statement_cost" : tactic
macro_rules
  | `(tactic| statement_cost) => `(tactic| (
    refine stmtCost_lt ?_ ?_ ?_
    all_goals
      try simp only [ElabV3.statementCallExprs, RawStmt.exprs, RawStmt.blocks, RawLoopSpec.exprs,
        List.map_nil, List.flatMap_nil, List.nil_append, List.cons_append, List.append_nil, Option.toList,
        List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, true_and]
      try repeat' apply And.intro
      all_goals first
        | (try simp only [weight, binary, BinOp.shortCircuits, Bool.false_eq_true, if_false]
           omega)
        | statement_cost))

/-- The power loop, over operands as heavy as `m`. -/
theorem power_lt {a b : RawExpr} {T : RawTy} {r i : String} {s : RawStmt} {m n : Nat}
    (ha : weight C a ≤ m) (hb : weight C b ≤ m) (hn : unit C + 20 + m < n)
    (hs : s ∈ HoistCallTailDecreases.powerBlock T r i a b) : stmtCost C sc s < n := by
  have := nums_weights (C := C) ((encodePanic 0x11).map UInt8.toNat)
  have lit : weight C (.bytesLit ((encodePanic 0x11).map UInt8.toNat)) ≤ unit C + 1 := by
    show unit C * 1 + 0 + weights C _ ≤ _; omega
  simp only [HoistCallTailDecreases.powerBlock, List.mem_cons, List.not_mem_nil, or_false] at hs
  generalize RawExpr.bytesLit ((encodePanic 0x11).map UInt8.toNat) = e at hs lit
  clear this
  rcases hs with rfl | rfl <;> statement_cost

theorem operand_weight {e a : RawExpr} (h : a ∈ HoistCallTailDecreases.operands e) :
    weight C a < weight C e := by
  cases e <;> simp only [HoistCallTailDecreases.operands, List.mem_cons, List.not_mem_nil,
    or_false] at h
  case binop op _ _ =>
    have := four_le_binary (C := C) op
    rcases h with rfl | rfl <;> simp only [weight] <;> omega
  all_goals first
    | (subst h; simp only [weight]; omega)
    | (rcases h with rfl | rfl <;> simp only [weight] <;> omega)
    | (rcases h with rfl | rfl | rfl <;> simp only [weight] <;> omega)

/-- Off calls, hoisting costs the weight. -/
theorem hoistCost_eq {e : RawExpr} (nc : ∀ f args, e ≠ .call f args) :
    hoistCost C e = weight C e := by
  cases e <;> first | rfl | exact absurd rfl (nc _ _)

/-- A call over arguments of the source and zeros weighs less than the named construction. -/
theorem named_weight {f : String} {ns : List String} {args args' : List RawExpr}
    (h : ∀ a ∈ args', a ∈ args ∨ a = .num 0) (count : MemberCount C (.named f ns args) (.call f args')) :
    weight C (.call f args') < weight C (.named f ns args) := by
  have : weights C args' ≤ max 1 (weights C args) := weights_le.mpr fun a ha => by
    rcases h a ha with ha | rfl
    · have := weight_le_weights (C := C) ha; omega
    · simp only [weight]; omega
  simp only [weight, callReserve]
  split
  · subst f; have := count _ _ _ rfl rfl; omega
  · omega

private theorem encode_weight (args : List RawExpr) :
    weight C (.call "abi.encode" args) = unit C + weights C args := by
  rw [call_weight, callReserve, show ElabCallHeight.cost "abi.encode" = 1 from rfl,
    if_neg (by decide), Nat.mul_one, Nat.add_zero]

private theorem recover_cost (args : List RawExpr) :
    hoistCost C (.call "ecrecover" args) = 2 * unit C + weights C args := by
  have lit : (RawExpr.call "ecrecover" args).bytesLit? = none := by
    rw [RawExpr.bytesLit?, if_neg (by decide)]
  rw [hoistCost, lit, if_neg (by simp), call_weight, callReserve,
    show ElabCallHeight.cost "ecrecover" = 2 from rfl, if_neg (by decide), Nat.mul_comm, Nat.add_zero]

/-- **The Hoist arm at the requests `BuiltinBounds` lists**: `MemberBounds` holds in full. -/
theorem potential_memberBounds (C : Contract) : MemberBounds C (Within C) (potential C) where
  request sc e a r count := by
    show hoistCost C a < hoistCost C e
    have low := hoistCost_le (C := C) a
    cases r with
    | @operand e a h =>
      by_cases called : ∃ f args, e = .call f args
      · obtain ⟨f, args, rfl⟩ := called
        have := weight_le_weights (C := C) (show a ∈ args from h)
        have := weights_lt_hoistCost (C := C) f args
        omega
      · have nc : ∀ f args, e ≠ .call f args := fun f args h => called ⟨f, args, h⟩
        rw [hoistCost_eq nc]
        refine Nat.lt_of_le_of_lt low (operand_weight ?_)
        cases e <;> first | exact h | exact absurd rfl (nc _ _)
    | named f ns args args' h => exact Nat.lt_of_le_of_lt low (named_weight h count)
    | ecrecover args =>
      have h1 := encode_weight (C := C) args
      have h2 := recover_cost (C := C) args
      have := sixteen_le_unit (C := C)
      omega
  statement sc e s g := by
    show stmtCost C sc s < hoistCost C e
    have u := sixteen_le_unit (C := C)
    have callee {f : String} (args : List RawExpr) (adr : f ≠ "address") (lit : f ≠ bytesLitName) :
        unit C + weights C args ≤ hoistCost C (.call f args) := by
      have := unit_le_reserve (C := C) f args.length
      simp only [hoistCost, RawExpr.bytesLit?, adr, beq_iff_eq, lit, if_false, false_or,
        Option.isSome_none, Bool.false_eq_true, call_weight]
      omega
    cases g with
    | @power a b x y ss s hx hy body hs =>
      cases body with
      | intro n r i =>
        refine power_lt (m := unit C + 1) (T := .named (tyName .uint n)) (r := r) (i := i)
          (atom_weight hx) (atom_weight hy) ?_ hs
        have := weight_pos (C := C) a
        simp only [hoistCost, weight, binary]; omega
    | @shortLeft op a a' b x short h =>
      simp only [hoistCost, weight, short_binary short, Within] at *
      statement_cost
    | shortRight a b x short =>
      simp only [hoistCost, weight, short_binary short]
      split <;> statement_cost
    | @conditional c c' a b ss s h body hs =>
      have pos := weight_pos (C := C) c
      simp only [hoistCost, weight, Within] at *
      cases body <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      all_goals
        first
          | (rcases hs with rfl | rfl <;> statement_cost)
          | (subst hs; statement_cost)
    | @assign r r' v l h held =>
      have hv : weight C v ≤ max (weight C r) (unit C + 1) := by
        rcases held with rfl | atom
        · simp only [Within] at h; omega
        · have := atom_weight (C := C) atom; omega
      simp only [hoistCost, weight]
      statement_cost
    | opAssign op l r => simp only [hoistCost, weight]; statement_cost
    | @array T args x s hs =>
      have := callee (f := "#array") args (by decide) (by decide)
      simp only [inlineArrayBody, List.mem_cons, List.mem_map] at hs
      rcases hs with rfl | ⟨⟨a, i⟩, hm, rfl⟩
      · statement_cost
      · have := weight_le_weights (C := C) (List.mem_zipIdx' hm |>.2 ▸ List.getElem_mem _ : a ∈ args)
        statement_cost
    | @bytes f x args bs s literal hs =>
      have := weights_lt_hoistCost (C := C) f args
      simp only [bytesLiteralBody, List.mem_cons, List.mem_map] at hs
      rcases hs with rfl | ⟨⟨a, i⟩, hm, rfl⟩ <;> statement_cost
    | @hashBytes kind a a' x h =>
      have := callee (f := kind.toStr) [a] (by cases kind <;> decide) (by cases kind <;> decide)
      simp only [weights, Within] at *
      statement_cost
    | @recoverBytes args a' x h =>
      have h1 := encode_weight (C := C) args
      have h2 := recover_cost (C := C) args
      simp only [Within, h1] at h
      rw [h2]
      statement_cost
    | hashWord kind args T x b g =>
      have := callee (f := kind.toStr) args (by cases kind <;> decide) (by cases kind <;> decide)
      statement_cost

end Solidity.ElabKnotLaws.RankPotential
