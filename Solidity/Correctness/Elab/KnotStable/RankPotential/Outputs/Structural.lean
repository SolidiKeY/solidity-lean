import Solidity.Correctness.Elab.KnotStable.RankPotential.Weight
import Solidity.Correctness.Elab.KnotStable.HoistCallTailDecreases.Operands

/-! Hoisting an expression that is no ordinary call never raises its `weight`,
where the hoister called for its operands does not.

One lemma per group of constructors, over an arbitrary record `rc`: the arms of
`hoistWith` rebuild the constructor over hoisted or source operands, return one
operand (assignments), return what the requested call does (named constructions),
or return a captured name, whose weight is 1. Nothing here proves
`Solidity.Goals.elabKernelTotal`. -/
namespace Solidity.ElabKnotLaws.RankPotential
open Semantics ElabControlProof

/-- Every successful result of `x` weighs at most `n`. -/
abbrev Weighs (C : Contract) (n : Nat) (x : ElabM (SProg C × RawExpr)) : Prop :=
  Obs x (fun out => weight C out.2 ≤ n)

variable {C : Contract}

theorem Weighs.mono {n m : Nat} {x : ElabM (SProg C × RawExpr)} (h : Weighs C n x) (le : n ≤ m) :
    Weighs C m x := fun sc st memo out st' memo' run =>
  Nat.le_trans (h sc st memo out st' memo' run) le

theorem name_weighs (e : RawExpr) (P : SProg C) (x : String) :
    Weighs C (weight C e) (pure (P, .name x)) := obs_pure (weight_pos e)

/-- A producer that returns a name is bounded by any expression. -/
theorem named_weighs (e : RawExpr) {x : ElabM (SProg C × RawExpr)}
    (h : Obs x (fun out => ∃ y, out.2 = .name y)) : Weighs C (weight C e) x :=
  fun sc st memo out st' memo' run => by
    obtain ⟨y, hy⟩ := h sc st memo out st' memo' run
    exact hy ▸ weight_pos e

variable [FreshNames]

omit [FreshNames] in
private theorem captured {a b : RawExpr} (h : (∃ x, b = .name x) ∨ b = a) :
    weight C b ≤ weight C a := by
  rcases h with ⟨x, rfl⟩ | rfl
  · exact weight_pos a
  · exact Nat.le_refl _

theorem captureExpr_weighs (e : RawExpr) : Weighs C (weight C e) (captureExpr C e) :=
  fun sc st memo out st' memo' run =>
    captured (ElabCallArgsGood.captureExpr_shape C e sc st memo out st' memo' run).symm

theorem captureBefore_weighs (e : RawExpr) (later : List RawExpr) :
    Weighs C (weight C e) (captureBefore C e later) := fun sc st memo out st' memo' run =>
  captured (ElabCallArgsGood.captureBefore_shape C e later sc st memo out st' memo' run).symm

theorem forceArg_weighs (e : RawExpr) (expected : Option PrimTy) :
    Weighs C (weight C e) (forceArg C e expected) := fun sc st memo out st' memo' run =>
  captured (ElabAgree.HoistCallTailDecreases.forceArg_output (R := fun a b => b = a) rfl expected
    sc st memo out st' memo' run)

theorem narrowCapture_weighs (e : RawExpr) : Weighs C (weight C e) (narrowCapture C e) := by
  unfold narrowCapture
  repeat' first
    | exact obs_pure (Nat.le_refl _)
    | exact name_weighs e _ _
    | exact obs_throw
    | (with_reducible apply obs_any; intro x)
    | split

/-- Walk an arm: bind the listed bounds where they apply, forget every other
stage, and close each returned expression by arithmetic. -/
scoped syntax "weigh " term,+ : tactic
scoped macro_rules
  | `(tactic| weigh $hs,*) => `(tactic| repeat' first
    | with_reducible exact obs_throw
    | with_reducible exact name_weighs _ _ _
    | (first $[| (with_reducible apply obs_bind $(hs.getElems); rintro ⟨_, _⟩ _)]*)
    | (with_reducible apply obs_pure; simp only [weight] at *; omega)
    | (with_reducible apply obs_any; intro _)
    | split)

omit [FreshNames] in
/-- Folding a constant never raises the weight. -/
theorem foldConst_weight (e out : RawExpr) (h : e.foldConst = .ok out) :
    weight C out ≤ weight C e := by
  rcases ElabHoist.foldConst_same_or_lit e out h with rfl | lit
  · exact Nat.le_refl _
  have pos := weight_pos (C := C) e
  have high := ElabCallHeight.foldConst_height_le e out h
  unfold RawExpr.isLit at lit
  split at lit
  · simpa only [weight] using pos
  · simp only [ElabCallHeight.height] at high
    cases e with
    | num | name | bool | env => simp only [ElabCallHeight.height] at high; omega
    | call f args =>
      have := unit_le_reserve (C := C) f args.length
      simp only [weight, unit] at *; omega
    | binop op => have := four_le_binary (C := C) op; simp only [weight]; omega
    | tuple | named | assign | opAssign | ternary | modular => simp only [weight]; omega
    | index a | field a | unop _ a | incDec _ a | newArr _ a =>
      have := weight_pos (C := C) a; simp only [weight]; omega
  · cases lit

/-- Two operands hoisted in the contract's order keep their positions. -/
theorem hoistBinopWith_weighs {H : RawExpr → ElabM (SProg C × RawExpr)} (op : BinOp)
    {a b : RawExpr} (ha : Weighs C (weight C a) (H a)) (hb : Weighs C (weight C b) (H b)) :
    Weighs C (weight C (.binop op a b)) (hoistBinopWith C H op a b) := by
  have pair {a b : RawExpr} (ha : Weighs C (weight C a) (H a)) (hb : Weighs C (weight C b) (H b)) :
      Obs (hoistPairWith C H a b)
        (fun out => weight C out.2.1 ≤ weight C a ∧ weight C out.2.2 ≤ weight C b) := by
    have keep : Weighs C (weight C b) (pure ([], b)) := obs_pure (Nat.le_refl _)
    unfold hoistPairWith
    dsimp only
    weigh ha, captureExpr_weighs _, captureBefore_weighs _ _, hb, keep
  unfold hoistBinopWith
  cases C.evalOrder.binaryLeftToRight <;> simp only [if_true, Bool.false_eq_true, if_false]
  · refine obs_bind (pair hb ha) fun ⟨_, _, _⟩ _ => obs_pure ?_
    simp only [weight] at *; omega
  · refine obs_bind (pair ha hb) fun ⟨_, _, _⟩ _ => obs_pure ?_
    simp only [weight] at *; omega

omit [FreshNames] in
/-- The positional call built from a named construction weighs no more. -/
theorem named_request_weight (f : String) (ns : List String) (args : List RawExpr) :
    weight C (.call f (((C.structFields f).map (·.1)).map fun g =>
      (lookupBy g (ns.zip args)).getD (.num 0))) ≤ weight C (.named f ns args) := by
  have : weights C (((C.structFields f).map (·.1)).map fun g =>
      (lookupBy g (ns.zip args)).getD (.num 0)) ≤ max 1 (weights C args) := by
    refine weights_le.mpr fun a ha => ?_
    obtain ⟨g, -, rfl⟩ := List.mem_map.mp ha
    cases hl : lookupBy g (ns.zip args) with
    | none => simp only [Option.getD_none, weight]; omega
    | some e =>
      have := weight_le_weights (C := C) (List.of_mem_zip (lookupBy_eq_some_mem hl)).2
      simp only [Option.getD_some]; omega
  simp only [weight, List.length_map]
  omega

section Arms
variable {rc : ElabRec C}

/-- The operands an arm hoists: smaller expressions, and ordinary calls. -/
abbrev Operands (rc : ElabRec C) (e : RawExpr) : Prop :=
  ∀ a, a.nodes < e.nodes ∨ (∃ f args, a = .call f args) → Weighs C (weight C a) (rc.hoist a)

/-- Run the hoister to the arm of the folded expression. -/
local macro "enter_arm " hf:ident : tactic => `(tactic| (
  unfold hoistWith
  rw [show (liftM (RawExpr.foldConst _) : ElabM RawExpr) = pure _ by rw [$hf:ident]; rfl]
  simp -zeta only [pure_bind]
  try dsimp +zetaDelta only))

/-- A binary operator returns the rebuilt operator or a name. -/
private theorem binop_weighs {e : RawExpr} {op : BinOp} {a b : RawExpr}
    (hf : e.foldConst = .ok (.binop op a b)) (hh : Operands rc (.binop op a b))
    (hb : rc.hoistBinop = hoistBinopWith C rc.hoist) :
    Weighs C (weight C (.binop op a b)) (hoistWith C rc e) := by
  have ha := hh a (.inl (by simp only [RawExpr.nodes]; omega))
  have hb' := hh b (.inl (by simp only [RawExpr.nodes]; omega))
  have both := hoistBinopWith_weighs op ha hb'
  rw [← hb] at both
  enter_arm hf
  weigh ha, both, narrowCapture_weighs _

/-- A conditional keeps its branches or returns the name of their join. -/
private theorem ternary_weighs {e : RawExpr} {c a b : RawExpr}
    (hf : e.foldConst = .ok (.ternary c a b)) (hh : Operands rc (.ternary c a b)) :
    Weighs C (weight C (.ternary c a b)) (hoistWith C rc e) := by
  have hc := hh c (.inl (by simp only [RawExpr.nodes]; omega))
  enter_arm hf
  with_reducible apply obs_bind hc
  rintro ⟨P, c'⟩ hc'
  have name := name_weighs (C := C) (.ternary c a b)
  have keep (Q : SProg C) : Weighs C (weight C (.ternary c a b)) (pure (Q, .ternary c' a b)) :=
    obs_pure (by simp only [weight] at *; omega)
  repeat' first
    | with_reducible exact name _ _
    | with_reducible exact keep _
    | with_reducible exact obs_throw
    | (with_reducible apply obs_any; intro _)
    | split

/-- `addmod` and `mulmod` return the rebuilt operator in either schedule. -/
private theorem modular_weighs {e : RawExpr} {op : ModOp} {a b k : RawExpr}
    (hf : e.foldConst = .ok (.modular op a b k)) (hh : Operands rc (.modular op a b k))
    (hargs : rc.hoistArgs = hoistArgsWith C rc.hoist) :
    Weighs C (weight C (.modular op a b k)) (hoistWith C rc e) := by
  have hk := hh k (.inl (by simp only [RawExpr.nodes]; omega))
  have list (args : List RawExpr) (sub : ∀ x ∈ args, x ∈ [a, b, k]) :
      Obs (rc.hoistArgs args) (fun out => ∀ x ∈ out.2,
        weight C x ≤ max (weight C a) (max (weight C b) (weight C k))) := by
    rw [hargs]
    refine ElabCallArgsGood.ordinary_good C (fun x => weight C x ≤ _)
      (fun x => by have := weight_pos (C := C) a; simp only [weight]; omega) _ args fun x hx => ?_
    have hx := sub x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    all_goals exact (hh _ (.inl (by simp only [RawExpr.nodes]; omega))).mono (by omega)
  have h1 := list [a, b, k] fun _ h => h
  have h2 := list [b, a] (by simp)
  enter_arm hf
  repeat' first
    | with_reducible exact obs_throw
    | (with_reducible apply obs_bind hk; rintro ⟨_, _⟩ _)
    | (with_reducible apply obs_bind h1; rintro ⟨_, _⟩ _)
    | (with_reducible apply obs_bind h2; rintro ⟨_, _⟩ _)
    | (with_reducible apply obs_bind (captureExpr_weighs _); rintro ⟨_, _⟩ _)
    | (with_reducible apply obs_pure
       simp_all only [weight, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
         forall_eq]
       omega)
    | (with_reducible apply obs_any; intro _)
    | split

/-- `a.f` and `a[b]` are rebuilt; a unary operator may be captured as a name. -/
private theorem field_weighs {e a : RawExpr} {f : String} (hf : e.foldConst = .ok (.field a f))
    (ha : Weighs C (weight C a) (rc.hoist a)) :
    Weighs C (weight C (.field a f)) (hoistWith C rc e) := by
  enter_arm hf
  weigh ha, captureExpr_weighs _

private theorem index_weighs {e a b : RawExpr} (hf : e.foldConst = .ok (.index a b))
    (ha : Weighs C (weight C a) (rc.hoist a)) (hb : Weighs C (weight C b) (rc.hoist b)) :
    Weighs C (weight C (.index a b)) (hoistWith C rc e) := by
  enter_arm hf
  weigh ha, hb, captureExpr_weighs _, forceArg_weighs _ _

private theorem unop_weighs {e a : RawExpr} {op : UnOp} (hf : e.foldConst = .ok (.unop op a))
    (ha : Weighs C (weight C a) (rc.hoist a)) :
    Weighs C (weight C (.unop op a)) (hoistWith C rc e) := by
  enter_arm hf
  weigh ha, narrowCapture_weighs _

/-- An assignment's value is its held right side, a compound one's its target. -/
private theorem assign_weighs {e l r : RawExpr} (hf : e.foldConst = .ok (.assign l r))
    (hr : Weighs C (weight C r) (rc.hoist r)) :
    Weighs C (weight C (.assign l r)) (hoistWith C rc e) := by
  enter_arm hf
  weigh hr, captureExpr_weighs _, forceArg_weighs _ _

private theorem opAssign_weighs {e l r : RawExpr} {op : BinOp}
    (hf : e.foldConst = .ok (.opAssign op l r)) :
    Weighs C (weight C (.opAssign op l r)) (hoistWith C rc e) := by
  enter_arm hf
  weigh captureExpr_weighs _

/-- An increment and an allocation return a name. -/
private theorem incDec_weighs {e a : RawExpr} {op : IncDec}
    (hf : e.foldConst = .ok (.incDec op a)) :
    Weighs C (weight C (.incDec op a)) (hoistWith C rc e) := by
  enter_arm hf
  weigh captureExpr_weighs _

private theorem newArr_weighs {e a : RawExpr} {T : RawTy} (hf : e.foldConst = .ok (.newArr T a)) :
    Weighs C (weight C (.newArr T a)) (hoistWith C rc e) := by
  enter_arm hf
  weigh captureExpr_weighs _

/-- A named construction returns what its positional call does. -/
private theorem named_arm_weighs {e : RawExpr} {f : String} {ns : List String} {args : List RawExpr}
    (hf : e.foldConst = .ok (.named f ns args)) (hh : Operands rc (.named f ns args)) :
    Weighs C (weight C (.named f ns args)) (hoistWith C rc e) := by
  have request := (hh _ (.inr ⟨f, _, rfl⟩)).mono (named_request_weight f ns args)
  enter_arm hf
  repeat' first
    | with_reducible exact request
    | with_reducible exact obs_throw
    | (with_reducible apply obs_any; intro _)
    | split

/-- **The structural arms**: hoisting an expression that is no ordinary call
weighs at most the expression, if hoisting smaller expressions and ordinary
calls does. A tuple has no successful result. -/
theorem structural_weighs (hb : rc.hoistBinop = hoistBinopWith C rc.hoist)
    (hargs : rc.hoistArgs = hoistArgsWith C rc.hoist) (e : RawExpr)
    (noncall : ∀ f args, e ≠ .call f args) (hh : Operands rc e) :
    Weighs C (weight C e) (hoistWith C rc e) := by
  cases hf : e.foldConst with
  | error err =>
    unfold hoistWith
    rw [show (liftM e.foldConst : ElabM RawExpr) = throw err by rw [hf]; rfl]
    exact obs_throw
  | ok s =>
  have small := ElabHoist.foldConst_nodes_le e s hf
  replace hh : Operands rc s := fun a ha => hh a (ha.imp_left (Nat.lt_of_lt_of_le · small))
  refine Weighs.mono ?_ (foldConst_weight e s hf)
  cases s with
  | num | name | bool | env => enter_arm hf; exact obs_pure (Nat.le_refl _)
  | tuple => enter_arm hf; exact obs_throw
  | call f args =>
    rcases ElabHoist.foldConst_same_or_lit e _ hf with same | lit
    · exact (noncall _ _ same.symm).elim
    · cases lit
  | field a => exact field_weighs hf (hh a (.inl (by simp only [RawExpr.nodes]; omega)))
  | unop op a => exact unop_weighs hf (hh a (.inl (by simp only [RawExpr.nodes]; omega)))
  | index a b =>
    exact index_weighs hf (hh a (.inl (by simp only [RawExpr.nodes]; omega)))
      (hh b (.inl (by simp only [RawExpr.nodes]; omega)))
  | assign l r => exact assign_weighs hf (hh r (.inl (by simp only [RawExpr.nodes]; omega)))
  | binop => exact binop_weighs hf hh hb
  | ternary => exact ternary_weighs hf hh
  | modular => exact modular_weighs hf hh hargs
  | opAssign => exact opAssign_weighs hf
  | incDec => exact incDec_weighs hf
  | newArr => exact newArr_weighs hf
  | named => exact named_arm_weighs hf hh

end Arms
end Solidity.ElabKnotLaws.RankPotential
