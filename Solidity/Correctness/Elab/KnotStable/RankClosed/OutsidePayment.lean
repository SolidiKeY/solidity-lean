import Solidity.Correctness.Elab.KnotStable.RankClosed.CallLexLift
import Solidity.Correctness.Elab.KnotStable.RankClosed.LoopPayment

/-!
# The Call arm's dispatches and the payment for loops

`LoopPayment.payment` charges a `callRet` the largest charge of an argument, and the statement that a
dispatch generates the largest charge of an expression in it, plus one for each source loop, of which
a dispatch writes none. This file compares the two at the calls
that `CallLexLift.CallClauses` names, from their parent `.callRet f args res w t c rn sf` at the same
scope.

* `capture`, `destination`, `memoryChain`, `named`, `captured`, `member`, `candidate`, `address`,
  `selector`, `receiver`, `selectorChain`: one inequality for each clause.
* A dispatch writes a call of a function in scope (`memoryChain`, `candidate`) or of a generated name
  (`captured`), and the name `#sliceCopy` is charged three. `Uncharged sc` says that neither is that
  name. `noRise`: under it no clause raises the payment, at any parent. `noRise_iff`: below the top it
  is the weakest such condition; `noRise_top_iff`: at the top only the declared names matter, and
  those only if the contract has a function.
* `uncharged_iff`: names from `FreshNames.ofPrefixes`, the default ones included, never spell
  `#sliceCopy`, so there only the declared names of the scope are left as a premise.
  `fresh_sliceCopy`: the laws of `FreshNames` alone do not exclude it.
* `memoryChain_payment`, `candidateCall_payment`: the exact charges, whatever the called names are. So
  `memoryChain_rises_iff`, `candidate_rises_iff` and `captured_rises_iff` say when a clause fails, and
  `declared_fails`, `chain_fails` and `generated_fails` are counterexamples. `noRise_charged`: whatever
  the names are, a clause raises the payment by at most three, which `generated_fails` attains.
* `stays`, `middle`: the results for `LoopPayment.middle_stays`, behind any component that does not
  rise either.

A call without a result is not charged for its name, since `RawStmt.exprs` lists the callee as a name.
That a scope declares no function `#sliceCopy` is a premise here, not proved of elaborated contracts.
The sites of a declared `#callValue` are not treated, no final potential is defined, and
`Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.OutsidePayment
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.CallDispatchConditional CallArm
open LoopCodings LoopPayment ElabLoopMeasure
open CallLexLift (CallClauses NoRise)
open StatementLexLift (Stays stays_nat_iff)

variable {n : Nat} {args as : List RawExpr}

/-! ## Charges of what a dispatch writes -/

/-- The weights that occur here. -/
private theorem weights : hoistWeights.atom = 0 ∧ hoistWeights.unary = 0 ∧
    hoistWeights.binary .eqB = 0 ∧
    ∀ g, hoistWeights.call g = if g = "#sliceCopy" then 3 else 0 := ⟨rfl, rfl, rfl, fun _ => rfl⟩

private theorem most_charge : most hoistLoops as = exprPotentials hoistWeights as := by
  induction as <;> simp_all [most, exprPotentials]

private theorem operand_le {e : RawExpr} (h : Operand args e) :
    hoistLoops e ≤ exprPotentials hoistWeights args := by
  rcases h with h | ⟨z, rfl⟩
  · exact argument_le hoistWeights h
  · exact Nat.zero_le _

private theorem names_zero (h : DispatchNames as) : exprPotentials hoistWeights as = 0 :=
  Nat.le_zero.mp <| potentials_le _ _ _ fun a ha => by
    obtain ⟨x, rfl⟩ := h a ha
    exact Nat.le_refl _

/-- Both failure forms of a memory dispatch are free: a plain `revert` and the data of a `Panic`. -/
private theorem memoryFail_payment (sc : ElabScope) : stmtPayment (memoryFail sc) = 0 := by
  unfold memoryFail
  split
  · exact Nat.le_zero.mp (Nat.max_le.mpr
      ⟨bytesLit_potential_le hoistWeights ((encodePanic 0x51).map UInt8.toNat), Nat.zero_le _⟩)
  · rfl

/-- **The exact charge of the call that a dispatch writes**, in both result shapes: its name is
charged only where the result is assigned. -/
theorem candidateCall_payment (res : Option (Var × PrimTy)) (as : List RawExpr) (g : String)
    [FreshNames] : stmtPayment (candidateCall res as g) =
      (if res.isSome ∧ g = "#sliceCopy" then 3 else 0) + exprPotentials hoistWeights as := by
  rcases res with _ | ⟨x, q⟩ <;>
    simp [candidateCall, stmtPayment, peak, RawStmt.exprs, most_charge, stmtCount, exprPotentials,
      exprPotential, weights]

/-- **The exact charge of the test chain of a memory dispatch**: the larger of the charge of its
operand, if there is a test, and of three, if a candidate is named `#sliceCopy`. -/
theorem memoryChain_payment (sc : ElabScope) (tag : RawExpr) (dst : String) (hn : DispatchNames as)
    (cands : List (String × Nat)) :
    stmtPayment (CallArm.memoryChain tag dst as (memoryFail sc) cands) =
      max (if cands = [] then 0 else hoistLoops tag)
        (if cands.any (·.1 == "#sliceCopy") then 3 else 0) := by
  induction cands with
  | nil => exact memoryFail_payment sc
  | cons c cands ih =>
    have step : stmtPayment (CallArm.memoryChain tag dst as (memoryFail sc) (c :: cands)) =
        max (hoistLoops tag) (max (if c.1 = "#sliceCopy" then 3 else 0)
          (stmtPayment (CallArm.memoryChain tag dst as (memoryFail sc) cands))) := by
      have free : stmtCount (CallArm.memoryChain tag dst as (memoryFail sc) cands) = 0 := by
        clear ih
        induction cands with
        | nil => unfold CallArm.memoryChain memoryFail; dsimp only [List.foldr]; split <;> rfl
        | cons d ds ih =>
          show 0 + (0 + 0) + (stmtCount (CallArm.memoryChain tag dst as (memoryFail sc) ds) + 0) = 0
          rw [ih]
      show max (exprPotential hoistWeights _) (max (max (max _ (max (exprPotential hoistWeights
        (.call c.1 as)) 0)) 0) (max (peak hoistLoops (CallArm.memoryChain tag dst as _ cands)) 0)) +
          (0 + (stmtCount (CallArm.memoryChain tag dst as (memoryFail sc) cands) + 0)) = _
      unfold stmtPayment
      rw [free]
      simp [exprPotential, names_zero hn, weights]
    rw [step, ih, if_neg (List.cons_ne_nil _ _), List.any_cons]
    generalize cands.any _ = b
    cases b <;> by_cases h : c.1 = "#sliceCopy" <;> simp [h] <;> split <;> omega

private theorem extCall_le {r : RawExpr} {g : String} {s : RawStmt} (h : GeneratedExtCall r g as s)
    (hr : hoistLoops r ≤ n) (ha : exprPotentials hoistWeights as ≤ n) : stmtPayment s ≤ n := by
  cases h <;> simp only [stmtPayment, peak, peaks, RawStmt.exprs, most, most_charge, stmtCount,
    listCount, exprPotentials, exprPotential, weights] <;> omega

/-! ## What the names need -/

/-- **What the clauses need of the names at `sc`**: no call that a dispatch writes itself is one of
`#sliceCopy`. -/
structure Uncharged [FreshNames] (sc : ElabScope) : Prop where
  /-- The functions in scope: the candidates of the memory and internal dispatches. -/
  declared : sc.funs.any (·.1 == "#sliceCopy") = false
  /-- The generated names: the call through a captured function value. -/
  generated : ∀ k, seName k ≠ "#sliceCopy"

/-- Names made of a prefix and an index never spell `#sliceCopy`, which has no digit. -/
private theorem spelled {se sp ie mv : String} (valid : FreshNames.prefixesValid se sp ie mv = true)
    {b : String} (hb : b ∈ ["se", "sp", "ie", "mv", "cnt", "brk", "first", "ret"]) (k : Nat) :
    @FreshNames.name (.ofPrefixes se sp ie mv valid) b k ≠ "#sliceCopy" := fun h => by
  have := @FreshNames.roundTrip (.ofPrefixes se sp ie mv valid) b hb k
  rw [h] at this
  cases this

/-- **`generated` holds for all names from `FreshNames.ofPrefixes`**; what is left is that the scope
declares no function `#sliceCopy`. -/
theorem uncharged_iff {se sp ie mv : String} (valid : FreshNames.prefixesValid se sp ie mv = true)
    {sc : ElabScope} : @Uncharged (.ofPrefixes se sp ie mv valid) sc ↔
      sc.funs.any (·.1 == "#sliceCopy") = false :=
  ⟨@Uncharged.declared (_) _, fun h => @Uncharged.mk (_) _ h (spelled valid (.head _))⟩

/-- The default names. -/
theorem uncharged_default {sc : ElabScope} (h : sc.funs.any (·.1 == "#sliceCopy") = false) :
    @Uncharged (.ofPrefixes "se" "sp" "ie" "mv") sc := (uncharged_iff _).mpr h

/-- The laws of `FreshNames` do not give `generated`: spell `se0` as `#sliceCopy`. -/
theorem fresh_sliceCopy : ∃ F : FreshNames, @seName F 0 = "#sliceCopy" := by
  let D : FreshNames := .ofPrefixes "se" "sp" "ie" "mv"
  refine ⟨{
    name := fun b k => if b = "se" ∧ k = 0 then "#sliceCopy" else @FreshNames.name D b k
    parse := fun s => if s = "#sliceCopy" then some ("se", 0) else @FreshNames.parse D s
    roundTrip := fun b hb k => ?_ }, if_pos ⟨rfl, rfl⟩⟩
  by_cases h : b = "se" ∧ k = 0
  · simp [h]
  · have other : @FreshNames.name D b k ≠ "#sliceCopy" := spelled (by decide) hb k
    rw [if_neg h, if_neg other]
    exact @FreshNames.roundTrip D b hb k

/-! ## The clauses -/

variable {C : Contract} {sc : ElabScope} {f : String} {res : Option (Var × PrimTy)} {w : Nat}
  {t c rn sf : Bool}

/-- A captured operand, in each of its three forms. -/
theorem capture {s : RawStmt} (h : Capture (Operand args) s) :
    payment (.stmt s) sc ≤ payment (.callRet f args res w t c rn sf) sc := by
  obtain ⟨e, T, y, he, rfl | rfl | rfl⟩ := h
  all_goals exact Nat.max_le.mpr ⟨operand_le he, Nat.zero_le _⟩

/-- The destination of a memory dispatch. -/
theorem destination (T : RawTy) (y : String) : payment (.stmt (.declMemory T y none)) sc ≤
    payment (.callRet f args res w t c rn sf) sc := Nat.zero_le _

private theorem not_listed {cands : List (String × Nat)}
    (declared : sc.funs.any (·.1 == "#sliceCopy") = false)
    (hc : ∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true) :
    cands.any (·.1 == "#sliceCopy") = false :=
  List.any_eq_false.mpr fun d hd eq => by
    have := hc d hd
    rw [beq_iff_eq.mp eq, declared] at this
    cases this

/-- The test chain of a memory dispatch. -/
theorem memoryChain (declared : sc.funs.any (·.1 == "#sliceCopy") = false) {tag : RawExpr}
    (dst : String) {cands : List (String × Nat)} (ht : Operand args tag) (hn : DispatchNames as)
    (hc : ∀ c ∈ cands, sc.funs.any (·.1 == c.1) = true) :
    payment (.stmt (CallArm.memoryChain tag dst as (memoryFail sc) cands)) sc ≤
      payment (.callRet f args res w t c rn sf) sc := by
  have := operand_le ht
  simp only [payment, memoryChain_payment sc tag dst hn, not_listed declared hc]
  split <;> simp [this]

/-- A parenthesised function name. -/
theorem named (g : String) (as : List RawExpr) :
    payment (.callRet g as res w false false rn false) sc ≤
      payment (.callRet f (.name g :: as) res w t c rn sf) sc := Nat.le_max_right _ _

/-- The call through a captured function value. -/
theorem captured [FreshNames] {k : Nat} (generated : seName k ≠ "#sliceCopy") (h : RawExpr)
    (as : List RawExpr) : payment (.stmt (candidateCall res as (seName k))) sc ≤
      payment (.callRet f (h :: as) res w t c rn sf) sc := by
  simp only [payment, candidateCall_payment, generated, and_false, if_false, Nat.zero_add]
  exact Nat.le_max_right _ _

/-- The external call `r.g(…)`, whatever `g` is. -/
theorem member {r r' : RawExpr} {g : String} {s : RawStmt} (hr : r' = r ∨ r' = .env .selfAddress)
    (h : GeneratedExtCall r' g as s) : payment (.stmt s) sc ≤
      payment (.callRet f (.field r g :: as) res w t c rn sf) sc := by
  refine extCall_le h ?_ (Nat.le_max_right _ _)
  rcases hr with rfl | rfl
  · exact Nat.le_trans (Nat.le_add_left _ _) (Nat.le_max_left _ _)
  · exact Nat.zero_le _

/-- An internal candidate, called on generated names. -/
theorem candidate [FreshNames] (declared : sc.funs.any (·.1 == "#sliceCopy") = false) {g : String}
    (hg : sc.funs.any (·.1 == g) = true) (hn : DispatchNames as) :
    payment (.stmt (candidateCall res as g)) sc ≤ payment (.callRet f args res w t c rn sf) sc := by
  have other : g ≠ "#sliceCopy" := by rintro rfl; rw [declared] at hg; cases hg
  simp [payment, candidateCall_payment, other, names_zero hn]

/-- The address part of an external function value. -/
theorem address (T : RawTy) (y : String) :
    payment (.stmt (.decl T y (some (.binop .div (.name f) (.num selShift))))) sc ≤
      payment (.callRet f args res w t c rn sf) sc := Nat.zero_le _

/-- The selector part of an external function value. -/
theorem selector (T : RawTy) (y a : String) : payment (.stmt (.decl T y
      (some (.binop .sub (.name f) (.binop .mul (.name a) (.num selShift)))))) sc ≤
    payment (.callRet f args res w t c rn sf) sc := Nat.zero_le _

/-- The cleaned receiver address. -/
theorem receiver (T : RawTy) (y a : String) :
    payment (.stmt (.decl T y (some (.call "address" [.name a])))) sc ≤
      payment (.callRet f args res w t c rn sf) sc := by
  simp [payment, stmtPayment, peak, RawStmt.exprs, most, stmtCount, exprPotentials, exprPotential,
    weights]

/-- The selector chain of an external dispatch, by induction on its tests. -/
theorem selectorChain {r sl : String} {m : Nat} {s : RawStmt} (ha : ∀ a ∈ as, Operand args a)
    (h : SelectorChain r sl as m s) :
    payment (.stmt s) sc ≤ payment (.callRet f args res w t c rn sf) sc := by
  have low : exprPotentials hoistWeights as ≤ exprPotentials hoistWeights args :=
    potentials_le _ _ _ fun a h => operand_le (ha a h)
  have single {s : RawStmt} {r : RawExpr} {g : String} {as : List RawExpr}
      (h : GeneratedExtCall r g as s) : stmtCount s = 0 := by cases h <;> rfl
  suffices stmtCount s = 0 ∧ stmtPayment s ≤ exprPotentials hoistWeights args from this.2
  induction h with
  | other hs =>
    exact ⟨single hs, extCall_le hs (Nat.zero_le _) (Nat.max_le.mpr ⟨Nat.zero_le _, low⟩)⟩
  | test g sel _ hs ih =>
    have := extCall_le hs (Nat.zero_le _) low
    have := single hs
    simp only [stmtPayment, peak, peaks, stmtCount, listCount, exprPotential, weights] at *
    omega

/-! ## All clauses -/

section NoRise
variable [FreshNames]

/-- **Under `Uncharged sc` no dispatch raises the payment**, at any parent. -/
theorem noRise (C : Contract) (u : Uncharged sc) (f : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (w : Nat) (t c rn sf : Bool) :
    NoRise C payment sc f args res w rn (payment (.callRet f args res w t c rn sf) sc) where
  capture e he T y := ⟨capture ⟨e, T, y, he, .inl rfl⟩, capture ⟨e, T, y, he, .inr (.inl rfl)⟩,
    capture ⟨e, T, y, he, .inr (.inr rfl)⟩⟩
  destination := destination
  memoryChain _ dst _ _ ht hn _ _ hc := memoryChain u.declared dst ht hn hc
  named g as h := h ▸ named g as
  captured _ e as k h := h ▸ captured (u.generated k) e as
  member _ _ _ _ _ _ h hr hs := h ▸ member hr hs
  candidate _ _ _ hg hn _ := candidate u.declared hg hn
  address _ := address
  selector _ := selector
  receiver _ := receiver
  selectorChain _ _ _ _ _ _ ha _ _ hs := selectorChain ha hs

/-- **The form for `LoopPayment.middle_stays`**: `payment` drops or is equal at every named call. -/
theorem stays (C : Contract) (u : Uncharged sc) (f : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (w : Nat) (t c rn sf : Bool) :
    CallClauses C sc f args res w rn fun i =>
      Stays payment i sc (payment (.callRet f args res w t c rn sf) sc) :=
  (noRise C u f args res w t c rn sf).mono fun _ => stays_nat_iff.mpr

/-- **Behind a component `d` that does not rise at the named calls, neither does the pair** of `d` and
`payment`. -/
theorem middle {α : Type} [WellFoundedRelation α] {d : Call → ElabScope → α} {m : α}
    (u : Uncharged sc) (t c sf : Bool)
    (first : CallClauses C sc f args res w rn fun i => Stays d i sc m) :
    CallClauses C sc f args res w rn fun i => Stays (StatementLexLift.pair d payment) i sc
      (m, payment (.callRet f args res w t c rn sf) sc) :=
  first.map₂ (fun _ => middle_stays) (stays C u f args res w t c rn sf)

/-! ## Where a name is charged -/

omit [FreshNames] in
/-- **When `memoryChain` fails**: a candidate is named `#sliceCopy` and the parent pays less than
three. -/
theorem memoryChain_rises_iff {tag : RawExpr} (dst : String) {cands : List (String × Nat)}
    (ht : Operand args tag) (hn : DispatchNames as) :
    payment (.callRet f args res w t c rn sf) sc <
        payment (.stmt (CallArm.memoryChain tag dst as (memoryFail sc) cands)) sc ↔
      cands.any (·.1 == "#sliceCopy") = true ∧ exprPotentials hoistWeights args < 3 := by
  have := operand_le ht
  simp only [payment, memoryChain_payment sc tag dst hn]
  split <;> split <;> simp_all <;> omega

/-- **When `candidate` fails**: the result is assigned, the candidate is named `#sliceCopy` and the
parent pays less than three. -/
theorem candidate_rises_iff {g : String} (hn : DispatchNames as) :
    payment (.callRet f args res w t c rn sf) sc < payment (.stmt (candidateCall res as g)) sc ↔
      (res.isSome ∧ g = "#sliceCopy") ∧ exprPotentials hoistWeights args < 3 := by
  simp only [payment, candidateCall_payment, names_zero hn]
  split <;> simp_all

/-- **When `captured` fails**: the result is assigned, the generated name is `#sliceCopy` and the
function value is charged less than the generated call. -/
theorem captured_rises_iff {k : Nat} {h : RawExpr} :
    payment (.callRet f (h :: as) res w t c rn sf) sc <
        payment (.stmt (candidateCall res as (seName k))) sc ↔
      (res.isSome ∧ seName k = "#sliceCopy") ∧
        hoistLoops h < 3 + exprPotentials hoistWeights as := by
  simp only [payment, candidateCall_payment, exprPotentials, hoistLoops]
  by_cases charged : res.isSome ∧ seName k = "#sliceCopy" <;>
    simp only [charged, if_true, if_false, true_and, false_and, iff_false] <;> omega

/-- **The bound without a condition on names**: no clause raises the payment by more than three. -/
theorem noRise_charged (C : Contract) (sc : ElabScope) (f : String) (args : List RawExpr)
    (res : Option (Var × PrimTy)) (w : Nat) (t c rn sf : Bool) :
    NoRise C payment sc f args res w rn (payment (.callRet f args res w t c rn sf) sc + 3) where
  capture e he T y := ⟨Nat.le_add_right_of_le (capture ⟨e, T, y, he, .inl rfl⟩),
    Nat.le_add_right_of_le (capture ⟨e, T, y, he, .inr (.inl rfl)⟩),
    Nat.le_add_right_of_le (capture ⟨e, T, y, he, .inr (.inr rfl)⟩)⟩
  destination T y := Nat.le_add_right_of_le (destination T y)
  memoryChain tag dst as cands ht hn _ _ _ := by
    have := operand_le ht
    simp only [payment, memoryChain_payment sc tag dst hn]
    split <;> split <;> omega
  named g as h := Nat.le_add_right_of_le (h ▸ named g as)
  captured _ e as k h := by
    subst h
    simp only [payment, candidateCall_payment, exprPotentials]
    split <;> omega
  member _ _ _ _ _ _ h hr hs := Nat.le_add_right_of_le (h ▸ member hr hs)
  candidate _ g as _ hn _ := by
    simp only [payment, candidateCall_payment, names_zero hn]
    split <;> omega
  address _ T y := Nat.le_add_right_of_le (address T y)
  selector _ T y a := Nat.le_add_right_of_le (selector T y a)
  receiver _ T y a := Nat.le_add_right_of_le (receiver T y a)
  selectorChain _ _ _ _ _ _ ha _ _ hs := Nat.le_add_right_of_le (selectorChain ha hs)

/-- **The counterexample to `candidate`**: a function `#sliceCopy` in scope, called without arguments
for a result, is charged three and its parent nothing. -/
theorem declared_fails (C : Contract) (top : sc.top = false)
    (clash : sc.funs.any (·.1 == "#sliceCopy") = true) (r : Var × PrimTy) :
    payment (.callRet f [] (some r) w t c rn sf) sc = 0 ∧
      payment (.stmt (candidateCall (some r) [] "#sliceCopy")) sc = 3 ∧
      ¬ NoRise C payment sc f [] (some r) w rn (payment (.callRet f [] (some r) w t c rn sf) sc) :=
  have none : DispatchNames [] := nofun
  ⟨rfl, by simp [payment, candidateCall_payment, exprPotentials], fun h => Nat.not_lt.mpr
    (h.candidate top _ [] clash none rfl) ((candidate_rises_iff none).mpr ⟨⟨rfl, rfl⟩, by decide⟩)⟩

/-- **The counterexample to `memoryChain`**, at any scope, with or without a result: a chain of one
test, whose candidate is `#sliceCopy`. The contract needs one function, which bounds the chain. -/
theorem chain_fails (some : C.funs ≠ []) (clash : sc.funs.any (·.1 == "#sliceCopy") = true) :
    payment (.callRet f [] res w t c rn sf) sc = 0 ∧
      payment (.stmt (CallArm.memoryChain (.name "t") "d" [] (memoryFail sc) [("#sliceCopy", 0)])) sc
        = 3 ∧
      ¬ NoRise C payment sc f [] res w rn (payment (.callRet f [] res w t c rn sf) sc) :=
  have none : DispatchNames [] := nofun
  ⟨rfl, by simp only [payment, memoryChain_payment sc _ _ none]; decide, fun h => Nat.not_lt.mpr
    (h.memoryChain (.name "t") "d" [] [("#sliceCopy", 0)] (.inr ⟨_, rfl⟩) none (Nat.le_refl _)
      (List.length_pos_iff.mpr some) (by simpa using clash))
    ((memoryChain_rises_iff "d" (.inr ⟨_, rfl⟩) none).mpr ⟨rfl, by decide⟩)⟩

/-- **The counterexample to `captured`**, at any arguments behind a function value that is a name: the
payment rises by exactly three, the most that `noRise_charged` allows. -/
theorem generated_fails (C : Contract) (top : sc.top = false) {k : Nat}
    (clash : seName k = "#sliceCopy") (r : Var × PrimTy) (h : String) (as : List RawExpr) :
    payment (.stmt (candidateCall (some r) as (seName k))) sc =
        payment (.callRet f (.name h :: as) (some r) w t c rn sf) sc + 3 ∧
      ¬ NoRise C payment sc f (.name h :: as) (some r) w rn
        (payment (.callRet f (.name h :: as) (some r) w t c rn sf) sc) := by
  have eq : payment (.stmt (candidateCall (some r) as (seName k))) sc =
      payment (.callRet f (.name h :: as) (some r) w t c rn sf) sc + 3 := by
    simp [payment, candidateCall_payment, clash, exprPotentials, exprPotential, weights,
      Nat.add_comm]
  exact ⟨eq, fun low => by have := low.captured top _ as k rfl; omega⟩

/-- **Below the top `Uncharged` is the weakest condition** under which no clause raises the payment at
any parent. -/
theorem noRise_iff (C : Contract) (top : sc.top = false) : Uncharged sc ↔
    ∀ f args res w t c rn sf, NoRise C payment sc f args res w rn
      (payment (.callRet f args res w t c rn sf) sc) := by
  refine ⟨fun u => noRise C u, fun h => ⟨Bool.eq_false_iff.mpr fun clash => ?_, fun k clash => ?_⟩⟩
  · exact (declared_fails C top clash (.fresh "x" 0, .uint)).2.2 (h "f" _ _ 256 false false false false)
  · exact (generated_fails C top clash (.fresh "x" 0, .uint) "h" []).2
      (h "f" _ _ 256 false false false false)

/-- **At the top only `memoryChain` still calls a charged name**: the weakest condition is on the
declared names alone, and is void for a contract without functions, whose chains have no test. -/
theorem noRise_top_iff (top : sc.top = true) :
    (C.funs = [] ∨ sc.funs.any (·.1 == "#sliceCopy") = false) ↔
      ∀ f args res w t c rn sf, NoRise C payment sc f args res w rn
        (payment (.callRet f args res w t c rn sf) sc) := by
  have off {p : Prop} (h : sc.top = false) : p := by rw [top] at h; cases h
  refine ⟨fun u f args res w t c rn sf => ?_, fun h => ?_⟩
  · exact {
      capture := fun e he T y => ⟨capture ⟨e, T, y, he, .inl rfl⟩,
        capture ⟨e, T, y, he, .inr (.inl rfl)⟩, capture ⟨e, T, y, he, .inr (.inr rfl)⟩⟩
      destination := destination
      memoryChain := fun tag dst as cands ht hn _ hl hc => u.elim (fun none => by
          rw [none] at hl
          rw [List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hl)]
          exact Nat.le_trans (Nat.le_of_eq (memoryFail_payment sc)) (Nat.zero_le _))
        fun declared => memoryChain declared dst ht hn hc
      named := fun g as h => h ▸ named g as
      captured := fun h => off h
      member := fun h => off h
      candidate := fun h => off h
      address := fun h => off h
      selector := fun h => off h
      receiver := fun h => off h
      selectorChain := fun h => off h }
  · refine Classical.or_iff_not_imp_left.mpr fun some => Bool.eq_false_iff.mpr fun clash => ?_
    exact (chain_fails some clash).2.2 (h "f" [] none 256 false false false false)

end NoRise

/-- info: 'Solidity.ElabKnotLaws.RankClosed.OutsidePayment.middle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms middle
/-- info: 'Solidity.ElabKnotLaws.RankClosed.OutsidePayment.noRise_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms noRise_iff

end Solidity.ElabKnotLaws.RankClosed.OutsidePayment
