import Solidity.Correctness.Elab.KnotStable.HoistStructuralDecreases

/-! The structural inequalities are satisfiable: by a potential that also ranks
a declaration and an `if` above the expression they hoist, for calls whose
outputs grow by one capture, and by a coarser one for arbitrary call outputs.
Neither is the elaborator's rank: no other arm of the knot is discharged here. -/
namespace Solidity.Examples.ElabTotal.HoistStructuralDecreases
open Semantics ElabAgree ElabAgree.HoistStructuralDecreases ElabV3 ElabCaptureProof
  HoistBranchConditional
open ElabAgree.HoistCallTailDecreases (operands)

variable (C : Contract)

/-- Reserves large enough for each arm's generated statements. -/
def weights : ExprWeights where
  atom := 1
  unary := 1
  binary := fun op => if op == .pow then 100 else 10
  ternary := 8
  assignment := 8
  compound := fun _ => 8
  call := fun _ => 1
  named := 2
  tuple := 1

/-- Statements weigh their syntax nodes and their largest expression. -/
def potential : ElabV2.Call → ElabScope → Nat
  | .hoist e, _ => exprPotential weights e
  | .stmt s, _ => CalleeKernel.stmtWeight s + exprPotentials weights (s.flatMapDeep RawStmt.exprs)
  | .callRet .., _ => 0

/-- A call may return an expression one capture larger than itself. -/
def Grows (c v : RawExpr) : Prop := exprPotential weights v ≤ exprPotential weights c + 1

private theorem hoisted_le {e v : RawExpr} (h : Hoisted C Grows e v) :
    exprPotential weights v ≤ exprPotential weights e + 1 :=
  h.potential_le weights (fun _ => Nat.le_refl 1) (by decide) (by decide) fun _ _ g => g

private theorem operand_lt (e a : RawExpr) (h : a ∈ operands e) :
    exprPotential weights a < exprPotential weights e := by
  cases e <;> simp only [operands, List.mem_cons, List.not_mem_nil, or_false] at h
  case binop op _ _ =>
    have : 0 < weights.binary op := by cases op <;> decide
    simp only [exprPotential]
    rcases h with rfl | rfl <;> omega
  all_goals
    simp only [exprPotential, weights]
    rcases h with rfl | rfl | rfl <;> omega

private theorem named_lt (e c : RawExpr) (h : NamedCall C e c) :
    exprPotential weights c < exprPotential weights e := by
  cases h with
  | @intro f ns args _ _ =>
    have := named_selection_potential weights ((C.structFields f).map (·.1)) ns args
    simp only [exprPotential, weights] at *
    omega

private theorem power_lt {a b a' b' : RawExpr} {ss : List RawStmt} {s : RawStmt}
    (ha : CaptureAtom a') (hb : CaptureAtom b') (body : PowerBody a' b' ss) (mem : s ∈ ss) :
    potential (.stmt s) sc < exprPotential weights (.binop .pow a b) := by
  have budget := powerBody_potential_le_budget weights a' b' ss ha hb body
  have part := potentials_le weights (s.flatMapDeep RawStmt.exprs) _
    fun e he => argument_le weights (List.mem_flatMap.mpr ⟨s, mem, he⟩)
  have small : powerBodyPotentialBudget weights = 60 := by decide
  have reserve : weights.binary .pow = 100 := rfl
  have weight : CalleeKernel.stmtWeight s ≤ 8 := by
    cases body
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl <;> simp [CalleeKernel.stmtWeight, CalleeKernel.listWeight]
  simp only [potential, exprPotential]
  omega

private theorem generated_lt (e : RawExpr) (s : RawStmt) (h : Generated C Grows e s) :
    potential (.stmt s) sc < exprPotential weights e := by
  cases h with
  | power ha hb body mem => exact power_lt ha hb body mem
  | @shortCircuit op a b a' x _ short out mem =>
    have := hoisted_le C out
    have reserve : weights.binary op = 10 := by cases op <;> first | rfl | cases short
    simp only [shortCircuitBody, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    all_goals
      simp only [potential, CalleeKernel.stmtWeight, CalleeKernel.listWeight, RawStmt.flatMapDeep,
        RawStmt.exprs, Option.toList, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.cons_append, List.nil_append, exprPotentials, exprPotential, reserve]
      try split
      all_goals
        simp only [exprPotential, weights] at *
        omega
  | ternaryValue | ternaryMemory =>
    simp only [potential, CalleeKernel.stmtWeight, RawStmt.flatMapDeep, RawStmt.exprs,
      Option.toList, List.append_nil, exprPotentials, exprPotential, weights]
    omega
  | ternaryIf out =>
    have := hoisted_le C out
    simp only [potential, CalleeKernel.stmtWeight, CalleeKernel.listWeight, RawStmt.flatMapDeep,
      RawStmt.exprs, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
      List.nil_append, exprPotentials, exprPotential]
    simp only [weights] at *
    omega
  | assign atom =>
    have := captureAtom_potential_le weights _ atom
    simp only [potential, CalleeKernel.stmtWeight, RawStmt.flatMapDeep, RawStmt.exprs,
      List.append_nil, exprPotentials, exprPotential]
    simp only [weights] at *
    omega
  | opAssign =>
    simp only [potential, CalleeKernel.stmtWeight, RawStmt.flatMapDeep, RawStmt.exprs,
      List.append_nil, exprPotentials, exprPotential]
    simp only [weights]
    omega

/-- All inequalities hold together, at every contract and scope. -/
theorem satisfiable (sc : ElabScope) : StructuralBounds C Grows potential sc where
  operand := operand_lt
  named := named_lt C
  generated := generated_lt C

/-- The same potential ranks both consumers of a returned operand above it, so
bounded outputs are compatible with the ordering `total_outputs_conflict` refutes. -/
theorem consumers (sc : ElabScope) (x : String) (e : RawExpr) (t f : List RawStmt) :
    potential (.hoist e) sc < potential (.stmt (.decl (.named "bool") x (some e))) sc ∧
    potential (.hoist e) sc < potential (.stmt (.ite e t f)) sc := by
  simp only [potential, CalleeKernel.stmtWeight, RawStmt.flatMapDeep, RawStmt.exprs,
    Option.toList, List.append_nil, List.cons_append, List.nil_append, exprPotentials]
  omega

/-- Statements at zero: enough for this branch under arbitrary call outputs, but
below everything they hoist, so not a candidate for the statement arm. -/
def coarse : ElabV2.Call → ElabScope → Nat
  | .hoist e, _ => exprPotential weights e + 1
  | _, _ => 0

theorem satisfiable_any (sc : ElabScope) : StructuralBounds C (fun _ _ => True) coarse sc where
  operand e a h := Nat.succ_lt_succ (operand_lt e a h)
  named e c h := Nat.succ_lt_succ (named_lt C e c h)
  generated _ _ _ := Nat.succ_pos _

variable [FreshNames]

/-- The branch for an arbitrary knot, with no premise left. -/
theorem arbitrary_knot (k : DecodeKnot C) (e : RawExpr) (noncall : ∀ f args, e ≠ .call f args)
    (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    HoistConditional.HoistEntryBelow (weightedRank C coarse) (weightedRank C coarse (.hoist e) sc)
      k e sc st memo :=
  hoistEntryBelow_structural (satisfiable_any C sc) (fun _ _ _ _ _ _ _ _ => trivial) e noncall st memo

/-- The declaration half of `total_outputs_conflict` is an actual edge, not an
artefact of the relation `Hoisted`: a knot that answers `f()` with `f() && f()` makes the traversal of `f() && f()` reach a
declaration initialised by that same expression. -/
theorem returned_operand_reached (sc : ElabScope) (st : ECtx × Nat) (memo : CallMemo) :
    let call : RawExpr := .call "f" []
    let e : RawExpr := .binop .and call call
    ∃ k : DecodeKnot C, ∃ site x, site.entry = .stmt (.decl (.named "bool") x (some e)) ∧
      DecodeReached k (fun K => (callBodyRec C K).hoist e) sc st memo site := by
  intro call e
  let x := toString (Var.fresh "se" st.2)
  let k : DecodeKnot C := fun i => match i with
    | .hoist _ => pure ([], e)
    | .stmt _ => throw "statement"
    | .callRet .. => throw "call"
  have run (K : DecodeKnot C) (err : String)
      (first : K (.hoist call) sc st memo = .ok ((([], e), st), memo))
      (second : K (.stmt (.decl (.named "bool") x (some e))) sc (st.1, st.2 + 1) memo = .error err) :
      (callBodyRec C K).hoist e sc st memo = .error err := by
    have calls : call.hasCall = true := by simp [call, RawExpr.hasCall, RawExpr.any]
    have fold : e.foldConst = .ok e := rfl
    have entry : (callBodyRec C K).hoist call = K (.hoist call) := HoistConditional.structural_entry K call
    rw [HoistConditional.structural_entry]
    change hoistWith C (callBodyRec C K) e sc st memo = _
    open_arm fold
    change ((callBodyRec C K).hoist call sc st memo).bind _ = _
    rw [entry, first]
    simp only [calls, Bool.true_or, if_true, Except.bind]
    change ((K (.stmt (.decl (.named "bool") x (some e))) sc (st.1, st.2 + 1) memo).bind _).bind _ = _
    rw [second]
    rfl
  obtain ⟨sites, traced⟩ := decodeActualHoist_trace C k e sc st memo
  apply Classical.byContradiction
  intro none
  open Classical in
  let μ : ElabV2.Call → ElabScope → Nat := fun i _ =>
    if ∃ x, i = .stmt (.decl (.named "bool") x (some e)) then 1 else 0
  have same := traced.cut_run μ 1 fun site mem => by
    have off : ¬ ∃ x, site.entry = .stmt (.decl (.named "bool") x (some e)) :=
      fun ⟨x, h⟩ => none ⟨k, site, x, h, sites, traced, mem⟩
    show (if _ then 1 else 0) < 1
    rw [if_neg off]
    decide
  have failed := run k "statement" rfl rfl
  have refused := run (ElabV2.cut μ 1 k) "" (by
      have low : WellFoundedRelation.rel (μ (.hoist call) sc) 1 := by
        show (if _ then 1 else 0) < 1
        rw [if_neg (by rintro ⟨_, h⟩; cases h)]
        decide
      simp only [ElabV2.cut, if_pos low]
      rfl) (by
      have high : ¬ WellFoundedRelation.rel (μ (.stmt (.decl (.named "bool") x (some e))) sc) 1 := by
        show ¬ (if _ then 1 else 0) < 1
        rw [if_pos ⟨x, rfl⟩]
        decide
      simp only [ElabV2.cut, if_neg high]
      rfl)
  have absurd := Except.error.inj (failed.symm.trans (same.trans refused))
  exact (by decide : ("statement" : String) ≠ "") absurd

/-- info: 'Solidity.ElabAgree.HoistStructuralDecreases.structural_below' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.ElabAgree.HoistStructuralDecreases.structural_below
/-- info: 'Solidity.ElabAgree.HoistStructuralDecreases.structural_below_any' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.ElabAgree.HoistStructuralDecreases.structural_below_any
/-- info: 'Solidity.ElabAgree.HoistStructuralDecreases.hoistEntryBelow_structural' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.ElabAgree.HoistStructuralDecreases.hoistEntryBelow_structural
/-- info: 'Solidity.ElabAgree.HoistStructuralDecreases.total_outputs_conflict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.ElabAgree.HoistStructuralDecreases.total_outputs_conflict
/-- info: 'Solidity.ElabAgree.HoistStructuralDecreases.Hoisted.potential_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Solidity.ElabAgree.HoistStructuralDecreases.Hoisted.potential_le
/-- info: 'Solidity.Examples.ElabTotal.HoistStructuralDecreases.satisfiable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms satisfiable
/-- info: 'Solidity.Examples.ElabTotal.HoistStructuralDecreases.consumers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms consumers
/-- info: 'Solidity.Examples.ElabTotal.HoistStructuralDecreases.satisfiable_any' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms satisfiable_any
/-- info: 'Solidity.Examples.ElabTotal.HoistStructuralDecreases.arbitrary_knot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms arbitrary_knot
/-- info: 'Solidity.Examples.ElabTotal.HoistStructuralDecreases.returned_operand_reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms returned_operand_reached

end Solidity.Examples.ElabTotal.HoistStructuralDecreases
