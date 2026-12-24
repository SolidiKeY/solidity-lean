import Solidity.Correctness.Elab.KnotStable.CallDecreases.Assembly
import Solidity.Syntax.Elab.MeasureV3.StatementChildren

/-! `CallBounds` is satisfiable, and what stands between it and `rankV3`. -/
namespace Solidity.Examples.ElabTotal.CallDecreases
open Solidity Semantics ElabV2 ElabV3 ElabAgree ElabAgree.CallDispatchConditional
open ElabKnotLaws.CallArm

section Concrete
variable (C : Contract) [FreshNames]

/-- Expression potential of a whole statement, plus its structural size. -/
def stmtPot (s : RawStmt) : Nat :=
  exprPotentials v2Weights (s.flatMapDeep RawStmt.exprs) + CalleeKernel.stmtWeight s

/-- A concrete potential: a call pays for its arguments, for one test per
function of the contract and for a constant. The argument count makes the call
through a parenthesised name decrease. -/
def pot : Call → ElabScope → Nat
  | .stmt s, _ => stmtPot s
  | .hoist e, _ => exprPotential v2Weights e
  | .callRet _ args _ _ _ _ _ _, _ =>
      40 + 12 * C.funs.length + args.length + exprPotentials v2Weights args

omit [FreshNames] in
/-- The potential also decreases from a statement to each child of its blocks,
so its value on the generated chains is not vacuous. -/
theorem pot_child {s child : RawStmt} {b : List RawStmt} (hb : b ∈ s.blocks) (hc : child ∈ b)
    (sc sc' : ElabScope) : pot C (.stmt child) sc' < pot C (.stmt s) sc := by
  have h₁ := statement_child_potential_le v2Weights hb hc
  have h₂ := (ElabV2.mem_le hc).2
  have h₃ := (ElabV2.block_le hb).2
  simp only [pot, stmtPot]
  omega

omit [FreshNames] in
private theorem pots_append (xs ys : List RawExpr) : exprPotentials v2Weights (xs ++ ys) =
    max (exprPotentials v2Weights xs) (exprPotentials v2Weights ys) := by
  induction xs with
  | nil => simp [exprPotentials]
  | cons x xs ih => simp only [List.cons_append, exprPotentials, ih, Nat.max_assoc]

omit [FreshNames] in
private theorem operand_pot {args : List RawExpr} {e : RawExpr} (h : Operand args e) :
    exprPotential v2Weights e ≤ exprPotentials v2Weights args + 1 := by
  rcases h with h | ⟨z, rfl⟩
  · exact Nat.le_succ_of_le (argument_le v2Weights h)
  · simp [exprPotential, v2Weights]

omit [FreshNames] in
private theorem operands_pot {args as : List RawExpr} (h : ∀ a ∈ as, Operand args a) :
    exprPotentials v2Weights as ≤ exprPotentials v2Weights args + 1 :=
  potentials_le v2Weights as _ fun a ha => operand_pot (h a ha)

omit [FreshNames] in
private theorem call_pot (g : String) : v2Weights.call g ≤ 9 := call_cost_le g

omit [FreshNames] in
private theorem candidateCall_pot (res : Option (Var × PrimTy)) [FreshNames] (g : String)
    (as : List RawExpr) :
    stmtPot (candidateCall res as g) ≤ exprPotentials v2Weights as + 11 := by
  have := call_pot g
  rcases res with _ | ⟨x, q⟩ <;>
    simp only [candidateCall, stmtPot, RawStmt.flatMapDeep, RawStmt.exprs, exprPotentials,
      exprPotential, CalleeKernel.stmtWeight, List.append_nil] <;>
    simp only [v2Weights] at * <;> omega

omit [FreshNames] in
private theorem extCall_pot {r g as s} (h : GeneratedExtCall r g as s) :
    exprPotentials v2Weights (s.flatMapDeep RawStmt.exprs) ≤
        max (exprPotential v2Weights r) (exprPotentials v2Weights as) + 1 ∧
      CalleeKernel.stmtWeight s ≤ 5 := by
  cases h <;>
    simp only [RawStmt.flatMapDeep, RawStmt.exprs, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, pots_append, exprPotentials, exprPotential,
      show v2Weights.atom = 1 from rfl, CalleeKernel.stmtWeight, CalleeKernel.listWeight] <;>
    omega

omit [FreshNames] in
private theorem memoryChain_pot {args as : List RawExpr} {tag : RawExpr} (dst : String)
    {fail : RawStmt} (cands : List (String × Nat)) (ht : Operand args tag)
    (ha : exprPotentials v2Weights as ≤ 1) (hf : fail = .revert ∨ fail = panicRevert) :
    exprPotentials v2Weights ((memoryChain tag dst as fail cands).flatMapDeep RawStmt.exprs) ≤
        exprPotentials v2Weights args + 12 ∧
      CalleeKernel.stmtWeight (memoryChain tag dst as fail cands) ≤ 2 * cands.length + 1 := by
  have ht := operand_pot ht
  induction cands with
  | nil =>
    have hb : exprPotentials v2Weights
        (((encodePanic 0x51).map UInt8.toNat).map RawExpr.num) ≤ 1 := by
      refine potentials_le v2Weights _ _ fun a ha => ?_
      obtain ⟨n, _, rfl⟩ := List.mem_map.mp ha
      exact Nat.le_refl _
    have := call_pot bytesLitName
    rcases hf with rfl | rfl
    · simp [memoryChain, RawStmt.flatMapDeep, RawStmt.exprs, exprPotentials,
        CalleeKernel.stmtWeight]
    · simp only [memoryChain, panicRevert, RawExpr.bytesLit, RawStmt.flatMapDeep, RawStmt.exprs,
        exprPotentials, exprPotential, CalleeKernel.stmtWeight, List.foldr_nil, List.append_nil,
        List.length_nil]
      omega
  | cons c cands ih =>
    have := call_pot c.1
    change exprPotentials v2Weights (RawStmt.flatMapDeep RawStmt.exprs
        (.ite (.binop .eqB tag (.num c.2)) [.assign (.name dst) (.call c.1 as)]
          [memoryChain tag dst as fail cands])) ≤ _ ∧
      CalleeKernel.stmtWeight (.ite (.binop .eqB tag (.num c.2))
        [.assign (.name dst) (.call c.1 as)] [memoryChain tag dst as fail cands]) ≤ _
    simp only [RawStmt.flatMapDeep, RawStmt.exprs, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, pots_append, exprPotentials, exprPotential, CalleeKernel.stmtWeight,
      CalleeKernel.listWeight, List.length_cons]
    simp only [show v2Weights.atom = 1 from rfl, show v2Weights.binary .eqB = 1 from rfl]
    omega

omit [FreshNames] in
private theorem selectorChain_pot {r sl : String} {args as : List RawExpr} {n : Nat}
    {s : RawStmt} (h : SelectorChain r sl as n s) (ha : ∀ a ∈ as, Operand args a) :
    exprPotentials v2Weights (s.flatMapDeep RawStmt.exprs) ≤
        exprPotentials v2Weights args + 3 ∧
      CalleeKernel.stmtWeight s ≤ 6 * n + 5 := by
  have ha := operands_pot ha
  induction h with
  | other hs =>
    have := extCall_pot hs
    simp only [exprPotentials, exprPotential, show v2Weights.atom = 1 from rfl] at this
    omega
  | test g sel _ hs ih =>
    have := extCall_pot hs
    simp only [RawStmt.flatMapDeep, RawStmt.exprs, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, pots_append, exprPotentials, exprPotential, CalleeKernel.stmtWeight,
      CalleeKernel.listWeight, show v2Weights.atom = 1 from rfl,
      show v2Weights.binary .eqB = 1 from rfl] at *
    omega

/-- **`CallBounds` is satisfiable**: `pot` grants the reserve to every parent.
It is a witness for the Call arm only, not a candidate for the full rank: no
such potential has the decrease `CallEdge` below. -/
theorem pot_bounds (f : String) (args : List RawExpr) (res : Option (Var × PrimTy)) (w : Nat)
    (targets ctor resNew selfFrame : Bool) (sc : ElabScope) :
    CallBounds C (pot C) sc f args res w resNew
      (pot C (.callRet f args res w targets ctor resNew selfFrame) sc) := by
  constructor
  case capture =>
    intro e he T y
    have := operand_pot he
    simp only [pot, stmtPot, RawStmt.flatMapDeep, RawStmt.exprs, Option.toList, exprPotentials,
      CalleeKernel.stmtWeight, List.append_nil]
    omega
  case destination =>
    intro T y
    simp only [pot, stmtPot, RawStmt.flatMapDeep, RawStmt.exprs, Option.toList, exprPotentials,
      CalleeKernel.stmtWeight, List.append_nil]
    omega
  case memoryChain =>
    intro tag dst as cands fail ht hn _ hl _ hf
    have := memoryChain_pot dst cands ht
      (exprPotentials_v2Weights as ▸ hn.heights_le) hf
    simp only [pot, stmtPot]
    omega
  case named =>
    rintro g as rfl
    simp only [pot, List.length_cons, exprPotentials]
    omega
  case captured =>
    rintro h as k rfl
    have := candidateCall_pot res (seName k) as
    simp only [pot, List.length_cons, exprPotentials]
    omega
  case member =>
    rintro r r' g as s rfl hr hs
    have := extCall_pot hs
    have hr : exprPotential v2Weights r' ≤ exprPotential v2Weights r + 1 := by
      rcases hr with rfl | rfl
      · omega
      · simp [exprPotential, v2Weights]
    simp only [pot, stmtPot, List.length_cons, exprPotentials, exprPotential]
    omega
  case candidate =>
    intro g as _ hn _
    have := candidateCall_pot res g as
    have : exprPotentials v2Weights as ≤ 1 :=
      exprPotentials_v2Weights as ▸ hn.heights_le
    simp only [pot]
    omega
  case address | selector | receiver =>
    intros
    have := call_pot "address"
    simp only [pot, stmtPot, RawStmt.flatMapDeep, RawStmt.exprs, Option.toList, exprPotentials,
      exprPotential, CalleeKernel.stmtWeight, List.append_nil]
    simp only [v2Weights] at *
    omega
  case selectorChain =>
    intro r sl as n s ha _ hl hs
    have := selectorChain_pot hs ha
    simp only [pot, stmtPot]
    omega

/-- Hence the site decreases hold at `pot`, for the measured knot and every parent. -/
theorem pot_reached (f : String) (args : List RawExpr) (res : Option (Var × PrimTy)) (w : Nat)
    (t c rn sf : Bool) (sc : ElabScope) :
    ReachedDecreases C (pot C) (knotWith (weightedRank C (pot C)) C) sc f args res w t c rn sf :=
  reachedDecreases C (pot_bounds C f args res w t c rn sf sc)

end Concrete

/-! ## The generated call repeats the parent

`pot` does not decrease from the statement `g();` to the call it makes, and no
potential can do so while granting every parent its reserve. The clauses of
`ReachedDecreases` admit a dispatch through any name `f`, also one of a
function in scope, whose candidates then include `f` itself. `elabCallRetCore`
never dispatches there: it asks for `funs.all (·.1 != f)` or `callValueName`.
These theorems do not prove that `RankDecreases` is unsatisfiable: they exclude
potentials that also have `CallEdge`, and `reached_conflict` assumes the run. -/

section Cycle
variable {C : Contract} [FreshNames]

/-- The decrease a statement arm needs at `g();`. -/
def CallEdge (p : Call → ElabScope → Nat) (g : String) (sc : ElabScope) : Prop :=
  p (.callRet g [] none 256 false false false false) sc < p (.stmt (.call (.name g) [])) sc

/-- **Conflicting inequalities**: the reserve of the parent `g()`, for `g` in
scope, contradicts the decrease from the statement `g();` to that parent. -/
theorem bounds_conflict {p : Call → ElabScope → Nat} {g : String} {sc : ElabScope}
    (hg : sc.funs.any (·.1 == g) = true)
    (b : CallBounds C p sc g [] none 256 false
      (p (.callRet g [] none 256 false false false false) sc)) : ¬ CallEdge p g sc := by
  have h : p (.stmt (.call (.name g) [])) sc < _ :=
    b.candidate g [] hg (fun _ h => nomatch h) rfl
  exact Nat.lt_asymm h

/-- The memory clause has the same conflict: the chain generated for the parent
`g()` contains `dst = g();`, so a potential that decreases from an `if` to its
branch and from that assignment to its call contradicts the reserve. -/
theorem memory_conflict {p : Call → ElabScope → Nat} {g dst : String} {sc : ElabScope} {n : Nat}
    (hg : sc.funs.any (·.1 == g) = true) (hC : 0 < C.funs.length)
    (b : CallBounds C p sc g [] none 256 false
      (p (.callRet g [] none 256 false false false false) sc))
    (branch : p (.stmt (.assign (.name dst) (.call g []))) sc <
      p (.stmt (memoryChain (.name g) dst [] .revert [(g, n)])) sc) :
    ¬ p (.callRet g [] none 256 false false false false) sc <
      p (.stmt (.assign (.name dst) (.call g []))) sc := by
  have h := b.memoryChain (.name g) dst [] [(g, n)] .revert (.inr ⟨g, rfl⟩)
    (fun _ h => nomatch h) (Nat.le_refl _) hC (by simpa using hg) (.inl rfl)
  omega

/-- The conflict is in `ReachedDecreases` itself, not only in `CallBounds`: when
the internal prefix returns the parent's own name as first candidate and its test
checks, the clause asks for the same decrease. The `#guard`s below evaluate
such a run (`sigTy?` ends in a `partial` definition, so the kernel cannot). -/
theorem reached_conflict {p : Call → ElabScope → Nat} {k : Knot Call (Call.Res C)}
    {g ty : String} {sc : ElabScope} {st st₁ : ECtx × Nat} {memo m₁ : CallMemo}
    {n : Nat} {cs : List (String × Nat)} {tag : RawExpr} {Γ₀ : ECtx}
    (top : sc.top = false)
    (d : ReachedDecreases C p k sc g [] none 256 false false false false)
    (parts : fnParts? ty = some ([], [], false))
    (run : Returned (internalDispatchPrefix C g ty [] [] [] none 256 false) sc st memo
      ((g, n) :: cs, [], tag, [], Γ₀) st₁ m₁)
    {c} (check : Returned (checkIn C (ECtx.toNCtx st₁.1) .bool (.binop .eqB tag (.num n)))
      sc st₁ m₁ c st₁ m₁) : ¬ CallEdge p g sc := by
  have hsc : { sc with top := false } = sc := by cases sc; cases top; rfl
  have h := (d.internalCandidates ty [] [] parts st memo _ _ _ _ _ st₁ m₁ run
    [] st₁ m₁ rfl _ st₁ m₁ rfl).1
  simp only [CandidateDecrease, hsc] at h
  have h : WellFoundedRelation.rel (sc.callRank C, p (.stmt (.call (.name g) [])) sc)
      (sc.callRank C, p (.callRet g [] none 256 false false false false) sc) := h c st₁ m₁ check
  intro edge
  have irrefl : ∀ a : Nat × Nat × Nat, ¬ WellFoundedRelation.rel a a := fun a =>
    WellFoundedRelation.wf.induction (C := fun a => ¬ WellFoundedRelation.rel a a) a
      fun a ih h => ih a h h
  cases h with
  | left _ _ h => exact irrefl _ h
  | right _ h => exact Nat.lt_asymm h edge

end Cycle

/-! ## The guarded condition avoids the conflict of `bounds_conflict`

With the reserve asked only of the parents that satisfy `Dispatches`, one
potential has both that reserve and `CallEdge` at the functions in scope: `potV2`
charges those parents as `pot` does, and every other call nothing, since entering
a body lowers the scope component. `CallEdge` is about `g()` without arguments,
and the decreases of `memory_conflict` are not studied here. `potV2` is a witness for the Call arm
only, not a candidate for the full rank. -/

section Guarded
variable (C : Contract) [FreshNames]

/-- `pot`, with a zero charge for a call outside `Dispatches`. -/
def potV2 : Call → ElabScope → Nat
  | .callRet f args res w targets ctor resNew selfFrame, sc =>
      if Dispatches sc f ctor then
        pot C (.callRet f args res w targets ctor resNew selfFrame) sc
      else 0
  | i, sc => pot C i sc

omit [FreshNames] in
private theorem potV2_le (i : Call) (sc : ElabScope) : potV2 C i sc ≤ pot C i sc := by
  cases i with
  | callRet =>
    simp only [potV2]
    split
    · exact Nat.le_refl _
    · exact Nat.zero_le _
  | _ => exact Nat.le_refl _

/-- `potV2` grants the reserve to every parent that satisfies `Dispatches`. -/
theorem potV2_bounds (f : String) (args : List RawExpr) (res : Option (Var × PrimTy)) (w : Nat)
    (targets ctor resNew selfFrame : Bool) (sc : ElabScope) (hd : Dispatches sc f ctor) :
    CallBounds C (potV2 C) sc f args res w resNew
      (potV2 C (.callRet f args res w targets ctor resNew selfFrame) sc) := by
  have b := pot_bounds C f args res w targets ctor resNew selfFrame sc
  simp only [potV2, if_pos hd]
  exact { b with named := fun g as he => Nat.lt_of_le_of_lt (potV2_le C _ sc) (b.named g as he) }

/-- Hence the Call field of `RankDecreasesV2` holds at `potV2`. -/
theorem potV2_reached (f : String) (args : List RawExpr) (res : Option (Var × PrimTy)) (w : Nat)
    (t c rn sf : Bool) (sc : ElabScope) :
    ReachedDecreasesV2 C (potV2 C) (knotWith (weightedRank C (potV2 C)) C) sc
      f args res w t c rn sf :=
  reachedDecreasesV2 C (potV2_bounds C f args res w t c rn sf sc)

omit [FreshNames] in
/-- `potV2` also decreases from the statement `g();` to its call, at every
function `g` in scope: `bounds_conflict` does not carry over to the guard. The
excluded name `callValueName` is no identifier. -/
theorem potV2_edge {g : String} {sc : ElabScope} (hg : sc.funs.any (·.1 == g) = true)
    (hn : g ≠ callValueName) : CallEdge (potV2 C) g sc := by
  have hd : ¬ Dispatches sc g false := by
    rintro ⟨_, h | h⟩
    · exact hn h
    · obtain ⟨x, hx, he⟩ := List.any_eq_true.mp hg
      have := List.all_eq_true.mp h x hx
      simp_all
  simp only [CallEdge, potV2, if_neg hd, pot, stmtPot, CalleeKernel.stmtWeight]
  omega

end Guarded

local instance : FreshNames := .ofPrefixes "se" "sp" "ie" "mv"

private def sample : Contract := { vars := [], funs := [("g", { params := [], body := [] })] }
private def scope : ElabScope := { funs := sample.funs, top := false }

-- `potV2_edge` applies to a function in scope, and that call is outside `Dispatches`.
#guard scope.funs.any (·.1 == "g") && "g" != callValueName && !decide (Dispatches scope "g" false)
-- A name out of scope satisfies `Dispatches`, so the guarded condition is not empty
-- (here the arm would still refuse: `"h"` has no function type).
#guard decide (Dispatches scope "h" false)

private def start : ECtx × Nat := ([("g", .val .uint 256)], 0)

-- The hypotheses of `reached_conflict` at `sample`: the parent is `g()` itself.
#guard fnParts? "function()" == some ([], [], false)
-- The test is checked from the state and memo that the prefix returned.
#guard match internalDispatchPrefix sample "g" "function()" [] [] [] none 256 false
    scope start {} with
  | .ok (((cands, pre, .name "g", [], _), st₁), m₁) =>
    cands == [("g", 1)] && pre.isEmpty &&
      match checkIn sample (ECtx.toNCtx st₁.1) .bool (.binop .eqB (.name "g") (.num 1))
          scope st₁ m₁ with
      | .ok ((_, st₂), m₂) => st₂.1.map (·.1) == st₁.1.map (·.1) && st₂.2 == st₁.2 &&
          m₂.starts == m₁.starts
      | _ => false
  | _ => false

/-- Callbacks that succeed everywhere but at the entries marked `bad`. -/
private def hooks (bad : Call → Bool) : Knot Call (Call.Res sample) := fun i =>
  if bad i then throw "cut" else match i with
    | .stmt _ => pure []
    | .hoist e => pure ([], e)
    | .callRet .. => pure ([], none, [])

private def returns (bad : Call → Bool) (i : Call) : Bool :=
  (knotF sample (hooks bad) i scope start {}).isOk

-- The statement arm at `g();` does reach that call, so `CallEdge` is needed.
#guard returns (fun _ => false) (.stmt (.call (.name "g") []))
#guard !returns (fun | .callRet "g" [] none 256 false false false false => true | _ => false)
  (.stmt (.call (.name "g") []))
-- The call arm at `g()` enters the body and never reaches the clause's site.
#guard returns (fun | .stmt (.call ..) => true | _ => false)
  (.callRet "g" [] none 256 false false false false)

/-- info: 'Solidity.Examples.ElabTotal.CallDecreases.pot_reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms pot_reached

/-- info: 'Solidity.Examples.ElabTotal.CallDecreases.reached_conflict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms reached_conflict

/-- info: 'Solidity.Examples.ElabTotal.CallDecreases.potV2_reached' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms potV2_reached

/-- info: 'Solidity.Examples.ElabTotal.CallDecreases.potV2_edge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms potV2_edge

end Solidity.Examples.ElabTotal.CallDecreases
