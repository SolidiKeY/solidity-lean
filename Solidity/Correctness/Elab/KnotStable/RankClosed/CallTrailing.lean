import Solidity.Correctness.Elab.KnotStable.RankClosed.ReasonTrailing
import Solidity.Correctness.Elab.KnotStable.RankClosed.PassCostTrailing
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedStatementCalls
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementNamedCallGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementComputedCallGeneralOrder

/-!
# A last component that drops at call statements

`last C t` adds a charge to a base `t` that follows `refined C` (`Follows`), at every contract and `FreshNames`:
a sum over the levels below a request, of what `t` gives above the bound `grown` on `refined C`. A call
statement is one level above the hoist of its call, and so pays for unpaid names and for heavier arguments.

* `transfer_iff` gives the exact charge condition at a strict base drop. `transfer` applies
  when the refined cost and level stay within the parent's. `nested_transfer`, `last_reason`
  and `last_pays` cover literal block children, the reason-to-revert edge, and the undeclared
  function-value capture.
* `rewriting_charge` bounds the refined cost of the rewritten statement.
  `named_comparisons` and `computed_comparisons` cover the production comparisons.
  `named_last_premise` gives the guarded raised-rank premise and `computed_dispatch`
  works at the full measured rank. `calm_outputs` and `calm_runs` supply weight and tally
  bounds for measured hoist outputs, including when preprocessing changes the arguments.
  A reader declaration of `erc7201` is compatible with the early discard comparison
  (`NamedLast.discard`) and selects ordinary preparation when the early pass kept the call
  (`Comparisons.ordinary`).
* `trailing_meets` and `trailing_read` instantiate the base at `ReasonTrailing.trailing C`.
* `byte_conditional_rises` and `narrowed_holders_rise` identify statement requests that
  need a comparison before this component. `not_keeps` refutes the unrestricted syntactic
  preservation premise below a call result.

`Solidity.Goals.elabKernelTotal` remains open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.CallTrailing
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.StmtDecreases RankPotential FreshCallValue
open HoistCallTailDecreases (Requests Output powerBlock Prepared operands)
open LoopPreparationPeak (Keeps ArgsLE Constructors ByteCasts ByteTerms FunctionTerms fnPure_keep bytesPure_keep)
open ElabNarrowBounds (obs_pure obs_any)
open ElabCallHeight (height heights cost)
open StatementNamedCallGeneralOrder (NamedPrepared DiscardPrepared fnArgs)
open StatementComputedCallGeneralOrder (PreparedCall)

variable {C : Contract} {M : Nat} {sc sc' : ElabScope} {i j : Call} {e x : RawExpr} {f : String}
  {as bs : List RawExpr} {s : RawStmt} {t : Call → ElabScope → Nat} {R : RawExpr → RawExpr → Prop}

/-! ## The tally -/
open Classical in
/-- A call counts one more than its arguments, unless the passes may write its name. -/
noncomputable def count (f : String) (n : Nat) : Nat := if TryPushCodings.Written f then 0 else n + 1
mutual
/-- **The tally**: the counts along the costliest path. A call with named members is counted at `M`
arguments or at one for each member, since the passes may put its arguments in order. -/
noncomputable def tally (C : Contract) (M : Nat) : RawExpr → Nat
  | .num _ | .name _ | .bool _ | .env _ => 0
  | .field a _ | .unop _ a | .incDec _ a | .newArr _ a => tally C M a
  | .index a b | .binop _ a b | .assign a b | .opAssign _ a b => max (tally C M a) (tally C M b)
  | .ternary a b c | .modular _ a b c => max (tally C M a) (max (tally C M b) (tally C M c))
  | .call f as => count f as.length + tallies C M as
  | .named f _ as => count f (max M (C.structFields f).length) + tallies C M as
  | .tuple as => tallies C M as
noncomputable def tallies (C : Contract) (M : Nat) : List RawExpr → Nat
  | [] => 0
  | a :: as => max (tally C M a) (tallies C M as)
end
private theorem tallies_le {n : Nat} : tallies C M as ≤ n ↔ ∀ a ∈ as, tally C M a ≤ n := by
  induction as <;> simp_all [tallies, Nat.max_le]
private theorem tally_mem (h : x ∈ as) : tally C M x ≤ tallies C M as := tallies_le.1 (Nat.le_refl _) x h
private theorem written (h : TryPushCodings.Written f) (n : Nat) : count f n = 0 := if_pos h
theorem count_mono {m n : Nat} (h : m ≤ n) : count f m ≤ count f n := by unfold count; split <;> omega
theorem count_self (n : Nat) : count callValueName n = n + 1 :=
  if_neg fun h => DispatchReserve.callable_written _ h (.inl rfl)
theorem count_le (f : String) (n : Nat) : count f n ≤ n + 1 := by unfold count; split <;> omega
private theorem fold_le {l : List Nat} {n : Nat} : l.foldr max 0 ≤ n ↔ ∀ x ∈ l, x ≤ n := by
  induction l <;> simp_all [Nat.max_le]
/-- Named arguments put in order. -/
private theorem selected (ps ns : List String) : tallies C M (ps.map fun p =>
    (lookupBy p (ns.zip as)).getD (.num 0)) ≤ tallies C M as := tallies_le.2 fun a ha => by
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp ha
  cases hl : lookupBy p (ns.zip as)
  · exact Nat.zero_le _
  · exact tally_mem (List.of_mem_zip (lookupBy_eq_some_mem hl)).2
local macro "free" : tactic => `(tactic|
  first | exact .type _ _ | exact .mark _ | exact .bytePrefix _ | exact .primitive ‹_› | (refine .fixed ?_; decide))
/-- Reduce tallies to those of the variables, the written calls being free. -/
local macro "tallied" : tactic => `(tactic| (simp (disch := free) only [tally, tallies, written]; try omega))
private theorem args_le (h : ArgsLE (tally C M) bs as) : tallies C M bs ≤ tallies C M as ∧ bs.length = as.length := by
  induction h <;> simp only [tallies, List.length_cons] <;> first | omega | simp
private theorem constructors : Constructors (tally C M) := by
  constructor
  case call | named | tuple => intros; rename_i h; have := args_le h; simp only [tally, this.2] at *; omega
  all_goals intros; simp only [tally] at *; omega
private theorem casts : ByteCasts (tally C M) := by constructor <;> intros <;> (try unfold widenBytes) <;> tallied
/-- A pass at each argument keeps the tally of the list, and its length. -/
private theorem maps {F : RawExpr → Except String RawExpr} (run : as.mapM F = .ok bs)
    (keep : ∀ a ∈ as, ∀ b, F a = .ok b → tally C M b ≤ tally C M a) :
    tallies C M bs ≤ tallies C M as ∧ bs.length = as.length := by
  induction as generalizing bs with
  | nil => cases run; exact ⟨Nat.le_refl _, rfl⟩
  | cons a as ih =>
    rw [List.mapM_cons] at run; obtain ⟨b, hb, run⟩ := RankPotential.bind_ok run
    obtain ⟨cs, hs, run⟩ := RankPotential.bind_ok run
    cases run; have := keep a (.head _) b hb; have := ih hs fun x hx => keep x (.tail _ hx)
    simp only [tallies, List.length_cons]; omega
private theorem fuel_keep {F : RawExpr → Except String RawExpr} (keep : Keeps (tally C M) F)
    (fuel : Nat) (e out : RawExpr) (run : e.mapMFuel F fuel = .ok out) : tally C M out ≤ tally C M e := by
  induction fuel generalizing e out with
  | zero => cases run
  | succ fuel ih =>
    rw [RawExpr.mapMFuel_succ] at run; obtain ⟨mid, hm, run⟩ := RankPotential.bind_ok run
    apply Nat.le_trans ?_ (keep _ _ hm)
    cases mid <;> simp only [] at run
    all_goals
      repeat' first
        | (obtain ⟨b, hb, run⟩ := RankPotential.bind_ok run; have := ih _ _ hb)
        | (obtain ⟨bs, hs, run⟩ := RankPotential.bind_ok run; obtain ⟨_, len⟩ := maps hs fun a _ b => ih a b)
      cases run; simp only [tally] at *; (try rw [len]); omega
/-- The largest number of parameters of a function in scope. -/
def params (sc : ElabScope) : Nat := (sc.funs.map (·.2.params.length)).foldr max 0
private theorem order_keep : Keeps (tally C (params sc)) (RawExpr.orderNamed sc.funs) := by
  intro e out run; unfold RawExpr.orderNamed at run; refine fuel_keep (fun a b hb => ?_) _ e out run
  cases a <;> simp only [] at hb
  case named f ns as =>
    split at hb
    · rename_i d hd
      have few : d.params.length ≤ params sc := fold_le.1 (Nat.le_refl _) _
        (List.mem_map_of_mem (List.mem_of_find?_eq_some hd))
      (repeat' first | simp only [pure_bind] at hb | split at hb) <;> cases hb
      have := selected (C := C) (M := params sc) (as := as) (d.params.map (·.1)) ns
      have := count_mono (f := f) (Nat.le_trans few (Nat.le_max_left _ (C.structFields f).length))
      simp only [tally, List.length_map] at *; omega
    · cases hb; exact Nat.le_refl _
  all_goals (repeat' first | simp only [pure_bind] at hb | split at hb) <;> cases hb <;>
    first | exact Nat.le_refl _ | (simp only [tally, tallies]; omega)
private theorem reserve (f : String) (n : Nat) {g : Nat} (h : 3 * unit C + 28 + count f n ≤ g) :
    callReserve C f n ≤ g * cost f ∧ cost f ≤ callReserve C f n ∧ cost f ≤ 9 := by
  have pos : 0 < cost f ∧ cost f ≤ 9 := by unfold cost; split <;> first | decide | (split <;> decide)
  have := Nat.mul_le_mul_right (cost f) (show unit C + (if f = callValueName then n else 0) ≤ g by
    split <;> rename_i hf <;> first | omega | (subst hf; rw [count_self] at h; omega))
  have := Nat.le_mul_of_pos_right (if f = callValueName then n else 0) pos.1
  have := Nat.le_mul_of_pos_left (cost f) (show 0 < unit C by unfold unit; omega)
  rw [Nat.add_mul] at *; unfold callReserve; omega
private theorem cost_le (f : String) : cost f ≤ 9 := (reserve (C := { vars := [] }) f 0 (Nat.le_refl _)).2.2
private theorem weighs (C : Contract) (M g : Nat) :
    (∀ e, 3 * unit C + 28 + tally C M e ≤ g → weight C e ≤ g * height e ∧ height e ≤ weight C e) ∧
    ∀ as, 3 * unit C + 28 + tallies C M as ≤ g → weights C as ≤ g * heights as ∧ heights as ≤ weights C as := by
  apply tally.mutual_induct <;> intros
  case case15 f as ih h =>
    simp only [tally] at h; have := ih (by omega); have := reserve f as.length (g := g) (C := C) (by omega)
    simp only [weight, height, Nat.mul_add]; omega
  case case16 f _ as ih h =>
    simp only [tally] at h; have := count_mono (f := f) (Nat.le_max_right M (C.structFields f).length)
    have := ih (by omega); have := reserve f (C.structFields f).length (g := g) (C := C) (by omega)
    simp only [weight, height, Nat.mul_add]; omega
  all_goals
    have (op : BinOp) : 4 ≤ binary C op ∧ binary C op ≤ 2 * unit C + 24 :=
      ⟨four_le_binary op, by unfold binary; split <;> (try split) <;> omega⟩
    simp only [tally, tallies, weight, weights, height, heights, Nat.mul_add, ← Nat.mul_max_mul_left] at *
    first | omega | (rename_i op _ _ _ _ _; have := this op; omega)

/-! ## The component -/
/-- The call that a call statement makes: `e(as);` calls `e` as `#callValue(e, as)` unless it is a name. -/
def called : RawExpr → List RawExpr → RawExpr
  | .name f, as => .call f as
  | e, as => .call callValueName (e :: as)
private theorem called_eq (name : ∀ x, e ≠ .name x) :
    called e as = .call callValueName (e :: as) := by
  cases e <;> first | rfl | exact absurd rfl (name _)

/-- Twice the tally, and one more at a call statement, which has to drop to the hoist of its call. -/
noncomputable def top (C : Contract) (M : Nat) : RawStmt → Nat
  | .call e as => 2 * tally C M (called e as) + 1
  | s => 2 * tallies C M s.exprs
/-- **The level**: for a statement, the largest of its own and of those nested in it. -/
noncomputable def level (C : Contract) (M : Nat) : Call → Nat
  | .hoist e => 2 * tally C M e
  | .callRet f as .. => 2 * tally C M (.call f as)
  | .stmt s => (s.flatMapDeep fun u => [top C M u]).foldr max 0
/-- `n` negations of a literal, whose hoist costs more than `n` at `refined C`. -/
def tower (n : Nat) : RawExpr := n.repeat (.unop .neg) (.num 0)
/-- A bound on `refined C` below a call statement that costs `n`, where the tally is at most `j` (`falls`). -/
def grown (C : Contract) (j n : Nat) : Nat := 4 * ((3 * unit C + 28 + j) * (2112 * (n + 18)))
/-- **The charge** at a level: for each level below, the base above the bound `grown` there. -/
def charge (C : Contract) (t : Call → ElabScope → Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | j + 1, n => t (.hoist (tower (grown C j n))) { funs := [] } + charge C t j (grown C j n)
/-- **The last component** on top of the base `t`. -/
noncomputable def last (C : Contract) (t : Call → ElabScope → Nat) (i : Call) (sc : ElabScope) : Nat :=
  t i sc + charge C t (level C (params sc) i) (refined C i sc)
/-- **What is asked of the base**: every strict drop of `refined C` is one of `t`. -/
def Follows (C : Contract) (t : Call → ElabScope → Nat) : Prop :=
  ∀ i j sc sc', refined C i sc < refined C j sc' → t i sc < t j sc'
private theorem tower_high (n : Nat) (sc : ElabScope) : refined C (.hoist (tower n)) sc = 4 * (n + 1) := by
  have w : ∀ n, weight C (tower n) = n + 1 := fun n => by induction n <;> simp only [tower, Nat.repeat, weight] at * <;> omega
  have := w n; cases n <;> simp only [refined, tower, Nat.repeat, hoistCost] at this ⊢ <;> omega
theorem charge_mono (base : Follows C t) {j k m n : Nat} (hj : j ≤ k) (hn : m ≤ n) :
    charge C t j m ≤ charge C t k n := by
  induction j generalizing k m n with
  | zero => exact Nat.zero_le _
  | succ j ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have g : grown C j m ≤ grown C k n := Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
    refine Nat.add_le_add ((Nat.lt_or_eq_of_le g).elim (fun g => Nat.le_of_lt (base _ _ _ _ ?_))
      fun g => Nat.le_of_eq (by rw [g])) (ih (by omega) g)
    simp only [tower_high]; omega
/-- **The transfer.** A drop of the base is kept wherever neither `refined C` nor the level rises. -/
theorem transfer (base : Follows C t) (low : t i sc < t j sc') (cost : refined C i sc ≤ refined C j sc')
    (lev : level C (params sc) i ≤ level C (params sc') j) : last C t i sc < last C t j sc' :=
  Nat.add_lt_add_of_lt_of_le low (charge_mono base lev cost)

/-- At a strict base drop the additional charge may rise by less than the base drop. -/
theorem transfer_iff (low : t i sc < t j sc') :
    last C t i sc < last C t j sc' ↔
      charge C t (level C (params sc) i) (refined C i sc) <
        (t j sc' - t i sc) + charge C t (level C (params sc') j) (refined C j sc') := by
  unfold last
  omega

/-! ## Below a call statement -/
/-- The request `i` drops strictly from the call statement `e(as);`. -/
abbrev Below (C : Contract) (t : Call → ElabScope → Nat) (e : RawExpr) (as : List RawExpr) (sc : ElabScope)
    (i : Call) : Prop := last C t i sc < last C t (.stmt (.call e as)) sc
/-- `b` is at most `k` times as high as `a`, and its tally is no larger. -/
def Image (C : Contract) (M k : Nat) (a b : RawExpr) : Prop := height b ≤ k * height a ∧ tally C M b ≤ tally C M a
private theorem high (e : RawExpr) (as : List RawExpr) :
    height (called e as) ≤ refined C (.stmt (.call e as)) sc + 18 := by
  have own (x) (hx : x ∈ e :: as) : height x ≤ refined C (.stmt (.call e as)) sc + 9 := by
    have low := charge_lt_stmtCost (C := C) (sc := sc) (s := .call e as) (e := x)
      (by cases e <;> simp_all [statementCallExprs, RawStmt.exprs])
    have : height x ≤ RankPotential.charge C sc true x + 9 := by
      have := ((weighs C 0 _).1 x (Nat.le_refl _)).2
      cases x <;> simp only [RankPotential.charge, hoistCost, root, height, if_true] at *
      case call f xs =>
        have := cost_le f; have := ((weighs C 0 _).2 xs (Nat.le_refl _)).2; (repeat' split) <;> omega
      all_goals omega
    have := RefinedPotential.refined_eq (C := C) (.stmt (.call e as)) sc
    simp only [potential, direct] at *; omega
  have all : heights (e :: as) ≤ refined C (.stmt (.call e as)) sc + 9 := by
    generalize e :: as = l at own ⊢; induction l <;> simp_all [heights, Nat.max_le]
  have := cost_le callValueName
  cases e; case name f => have := cost_le f; simp only [called, height, heights] at *; omega
  all_goals simp only [called, height]; omega
theorem level_call (e : RawExpr) (as : List RawExpr) : level C M (.stmt (.call e as)) = 2 * tally C M (called e as) + 1 := by
  simp [level, RawStmt.flatMapDeep_eq, RawStmt.blocks, top]
/-- **Below a call statement** drops whatever has at most the cost and the level of an image of its call that
is at most 2112 times as high. -/
theorem falls (base : Follows C t) (img : Image C (params sc) 2112 (called e as) x)
    (lev : level C (params sc) i ≤ 2 * tally C (params sc) x) (cheap : potential C i sc ≤ weight C x) :
    Below C t e as sc i := by
  have := refined_le (C := C) i sc
  have big := ((weighs C (params sc) _).1 x
    (Nat.add_le_add_left (Nat.le_trans img.2 (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))) _)).1
  have small : refined C i sc ≤ grown C (2 * tally C (params sc) (called e as)) (refined C (.stmt (.call e as)) sc) :=
    Nat.le_trans (by omega) (Nat.mul_le_mul_left 4 (Nat.le_trans big (Nat.mul_le_mul_left _
      (Nat.le_trans img.1 (Nat.mul_le_mul_left _ (high (C := C) (sc := sc) e as))))))
  have : t i sc < _ := base i (.hoist (tower _)) sc { funs := [] } (Nat.lt_of_le_of_lt small (by
    rw [tower_high]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_left _ (by decide))))
  have := charge_mono base (Nat.le_trans lev (Nat.mul_le_mul_left 2 img.2)) small
  unfold Below last; rw [level_call]; show _ < _ + (_ + _); omega
private theorem tower_base (base : Follows C t) (sc : ElabScope) (n : Nat) :
    n ≤ t (.hoist (tower n)) sc := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have step := base (.hoist (tower n)) (.hoist (tower (n + 1))) sc sc (by simp only [tower_high]; omega)
    omega

/-- The additive charge covers the refined cost of the rewritten statement,
whether or not the reader declares the reserved name. -/
theorem rewriting_charge (base : Follows C t) (name : ∀ x, e ≠ .name x) :
    refined C (.stmt (.call (.name callValueName) (e :: as))) sc ≤ last C t (.stmt (.call e as)) sc := by
  let x := RawExpr.call callValueName (e :: as)
  have shape : called e as = x := called_eq name
  have cost : stmtCost C sc (.call (.name callValueName) (e :: as)) ≤ 1 + weight C x := by
    have own_le : own C sc (.call (.name callValueName) (e :: as)) ≤ weight C x := by
      apply charges_le.mpr
      intro a ha
      apply Nat.le_trans (RankPotential.charge_le a)
      simp only [ElabV3.statementCallExprs, RawStmt.exprs, List.mem_cons] at ha
      rcases ha with rfl | rfl | rfl | ha
      · exact Nat.le_refl _
      · have := weight_pos (C := C) x
        simpa [weight] using (show 1 ≤ weight C x by omega)
      · change weight C a ≤ weight C (.call callValueName (a :: as))
        rw [call_weight]
        exact Nat.le_trans (weight_le_weights (List.mem_cons_self ..)) (Nat.le_add_left _ _)
      · change weight C a ≤ weight C (.call callValueName (e :: as))
        rw [call_weight]
        exact Nat.le_trans (weight_le_weights (List.mem_cons_of_mem _ ha)) (Nat.le_add_left _ _)
    simpa only [stmtCost, nested, Nat.max_zero] using Nat.add_le_add_left own_le 1
  let j := 2 * tally C (params sc) x
  let n := refined C (.stmt (.call e as)) sc
  let g := 3 * unit C + 28 + j
  have large : 1 + weight C x ≤ g * (2112 * (n + 18)) := by
    have hh : height x ≤ n + 18 := by
      rw [← shape]
      exact high (C := C) (sc := sc) e as
    have w := ((weighs C (params sc) g).1 x (by dsimp [g, j]; omega)).1
    have grow : height x + 1 ≤ 2112 * (n + 18) := by omega
    have one : 1 ≤ g := by dsimp [g]; omega
    calc
      1 + weight C x ≤ g * height x + g := by omega
      _ = g * (height x + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ _ := Nat.mul_le_mul_left _ grow
  have low := refined_le (C := C) (.stmt (.call (.name callValueName) (e :: as))) sc
  have pay := tower_base base { funs := [] } (grown C j n)
  have bound : refined C (.stmt (.call (.name callValueName) (e :: as))) sc ≤ grown C j n :=
    Nat.le_trans low (Nat.mul_le_mul_left 4 (Nat.le_trans cost large))
  unfold last
  rw [level_call, shape]
  change _ ≤ t (.stmt (.call e as)) sc + (t (.hoist (tower (grown C j n))) { funs := [] } + _)
  omega

/-- `last C t` at a computed call statement is above the base at the hoist of `#callValue(e, as)`. -/
theorem charges_rewriting (base : Follows C t) (name : ∀ x, e ≠ .name x) :
    t (.hoist (.call callValueName (e :: as))) sc < last C t (.stmt (.call e as)) sc := by
  have low : Below C t e as sc (.hoist (called e as)) := falls base (x := called e as)
    ⟨by omega, Nat.le_refl _⟩ (Nat.le_refl _) (hoistCost_le _)
  cases e; case name => exact absurd rfl (name _)
  all_goals exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) low
/-- **What is asked of the output relation** at `sc`: an output weighs no more, and its tally is no larger. -/
structure Outputs (C : Contract) (R : RawExpr → RawExpr → Prop) (sc : ElabScope) : Prop where
  within : ∀ a b, R a b → Within C a b
  tally : ∀ a b, R a b → tally C (params sc) b ≤ tally C (params sc) a
private theorem count_zero (f : String) (n : Nat) : count f n = 0 ↔ count f 0 = 0 := by
  classical
  by_cases h : TryPushCodings.Written f <;> simp [count, h]

private theorem tally_zero_iff (C : Contract) (M : Nat) :
    (∀ e, tally C M e = 0 ↔ OutputCodings.count (fun f => count f 0) e = 0) ∧
    ∀ es, tallies C M es = 0 ↔ exprPotentials (OutputCodings.callWeights fun f => count f 0) es = 0 := by
  apply tally.mutual_induct <;> intros <;>
    simp_all only [tally, tallies, exprPotential, exprPotentials, OutputCodings.count, OutputCodings.callWeights,
      Nat.zero_add, Nat.add_eq_zero_iff, Nat.max_eq_zero_iff, count_zero]

/-- Every calm expression has zero tally. -/
theorem tally_calm (calm : e.hasIncDec = false) : tally C M e = 0 :=
  (tally_zero_iff C M).1 e |>.mpr <| OutputCodings.count_silent (fun f silent => by
    refine written (f := f) ?_ 0
    rcases silent with cast | rfl | bytes
    · exact .primitive (.inr (.inl cast))
    · exact .fixed (by decide)
    · exact .primitive (.inl bytes)) e calm

/-- The weight and effect properties supplied by every measured hoist. -/
def CalmWithin (C : Contract) (a b : RawExpr) : Prop :=
  Within C a b ∧ b.hasIncDec = false

theorem calm_outputs : Outputs C (CalmWithin C) sc :=
  ⟨fun _ _ h => h.1, fun _ _ h => by rw [tally_calm h.2]; exact Nat.zero_le _⟩

theorem calm_runs [FreshNames] {α : Type} [WellFoundedRelation α]
    [DecidableRel (WellFoundedRelation.rel (α := α))] (p : Call → ElabScope → α) :
    AnyHoistV2.WithinV2 C (CalmWithin C) p := fun e sc b run =>
  ⟨outputsWithin_knotWith _ C e sc b run, OutputCodings.hoisted_calm _ C e sc b run⟩

/-- The level of a statement that is written out. -/
local macro "written" : tactic => `(tactic| (simp [level, RawStmt.flatMapDeep_eq, top, called, RawStmt.blocks,
  RawStmt.exprs, RawLoopSpec.exprs, tally, tallies, count_self, *] <;> omega))
private theorem literal_tally (bs : List Nat) : tally C M (.bytesLit bs) = 0 := by
  have : tallies C M (bs.map .num) = 0 := Nat.le_zero.mp (tallies_le.2 (by simp [tally]))
  simp only [RawExpr.bytesLit, tally, this, written (.fixed (by decide : bytesLitName ∈ TryPushCodings.fixedNames))]
/-- **No request of an expression is above it**, if outputs do not raise the tally. -/
theorem requests_level (out : ∀ a b, R a b → tally C M b ≤ tally C M a) (h : Requests C R e i) :
    level C M i ≤ 2 * tally C M e := by
  have output {a b} (o : Output R a b) : tally C M b ≤ tally C M a :=
    o.elim (fun ⟨_, h⟩ => h ▸ Nat.zero_le _) (out _ _)
  induction h with
  | call => exact Nat.le_refl _
  | named f ns args =>
    have := selected (C := C) (M := M) (as := args) ((C.structFields f).map (·.1)) ns
    have := count_mono (f := f) (Nat.le_max_right M (C.structFields f).length)
    simp only [level, tally, List.length_map]; omega
  | @operand e a _ ha _ ih =>
    refine Nat.le_trans ih (Nat.mul_le_mul_left 2 ?_)
    cases e <;> simp only [operands, List.mem_cons, List.not_mem_nil, or_false, tally] at ha ⊢ <;> grind
  | generated g =>
    have lit := @literal_tally C M
    cases g <;> simp only [powerBlock, List.mem_cons, List.not_mem_nil, or_false] at *
    case power ha hb hs => have := output ha; have := output hb; rcases hs with rfl | rfl | rfl | rfl <;> written
    case shortCircuit ha hs => have := out _ _ ha; rcases hs with rfl | rfl <;> (try split) <;> written
    case ternary hc hs => have := out _ _ hc; rcases hs with rfl | rfl | rfl <;> written
    case assign o => have := output o; written
    case opAssign => written
theorem requested (base : Follows C t) (out : Outputs C R sc) (img : Image C (params sc) 2112 (called e as) x)
    (h : Requests C R x i) : Below C t e as sc i :=
  falls base img (requests_level out.tally h) (Nat.le_trans
    (ReceiverPush.request_cost (TailLexLift.requests_mono out.within h)).1 (hoistCost_le _))
theorem result (base : Follows C t) (out : Outputs C R sc) {prepared : List RawExpr}
    (img : Image C (params sc) 2112 (called e as) (.call f bs)) (prep : Prepared R bs prepared)
    (few : prepared.length ≤ bs.length) (res : Option (Var × PrimTy)) (w : Nat) (u c rn sf : Bool) :
    Below C t e as sc (.callRet f prepared res w u c rn sf) := by
  have all : tallies C (params sc) prepared ≤ tallies C (params sc) bs ∧ weights C prepared ≤ weights C bs := by
    refine (fun h => ⟨tallies_le.2 fun b hb => (h b hb).1, weights_le.mpr fun b hb => (h b hb).2⟩ :
      (∀ b ∈ prepared, _ ∧ _) → _) fun b hb => ?_
    rcases prep b hb with h | ⟨a, ha, ⟨x, rfl⟩ | h⟩
    · exact ⟨tally_mem h, weight_le_weights h⟩
    · exact ⟨Nat.zero_le _, Nat.le_trans (weight_pos a) (weight_le_weights ha)⟩
    · exact ⟨Nat.le_trans (out.tally _ _ h) (tally_mem ha), Nat.le_trans (out.within _ _ h) (weight_le_weights ha)⟩
  refine falls base img ?_ (Nat.le_trans (Nat.le_of_lt (ReceiverPush.callCost_lt_weight f prepared)) ?_)
  · have := count_mono (f := f) few; simp only [level, tally]; omega
  · simp only [weight, callReserve]; split <;> omega
/-- **A statement is no lower than its own expressions** and than the statements nested in it. -/
theorem statement_level (s : RawStmt) : (∀ x ∈ s.exprs, 2 * tally C M x ≤ level C M (.stmt s)) ∧
    ∀ b ∈ s.blocks, ∀ u ∈ b, level C M (.stmt u) ≤ level C M (.stmt s) := by
  refine ⟨fun x h => Nat.le_trans ?_ (fold_le.1 (Nat.le_refl _) (top C M s)
    (by rw [RawStmt.flatMapDeep_eq]; exact List.mem_append_left _ (.head _))), fun b hb u hu =>
    fold_le.2 fun x hx => fold_le.1 (Nat.le_refl _) x (by
      rw [RawStmt.flatMapDeep_eq _ s]
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨b, hb, List.mem_flatMap.mpr ⟨u, hu, hx⟩⟩))⟩
  have := tally_mem (C := C) (M := M) h
  cases s; case call e as => cases e <;> simp only [RawStmt.exprs, top, called, tally, tallies] at * <;> omega
  all_goals exact Nat.mul_le_mul_left 2 this
/-- A base drop to a literal block child keeps its strictness, including a child call statement. -/
theorem nested_transfer (base : Follows C t) {u : RawStmt} {b : List RawStmt}
    (hb : b ∈ s.blocks) (hu : u ∈ b) (same : sc.funs = sc'.funs)
    (low : t (.stmt u) sc < t (.stmt s) sc')
    (cost : refined C (.stmt u) sc ≤ refined C (.stmt s) sc') :
    last C t (.stmt u) sc < last C t (.stmt s) sc' := by
  refine transfer base low cost ?_
  simp only [params, same]
  exact (statement_level s).2 b hb u hu

/-- **From `requireReason` to its revert**, where the base drops and `refined C` does not rise. -/
theorem last_reason (base : Follows C t) {c m m' : RawExpr} (same : sc'.funs = sc.funs)
    (tal : tally C (params sc) m' ≤ tally C (params sc) m)
    (cost : refined C (.stmt (.revertReason m')) sc' ≤ refined C (.stmt (.requireReason c m)) sc)
    (low : t (.stmt (.revertReason m')) sc' < t (.stmt (.requireReason c m)) sc) :
    last C t (.stmt (.revertReason m')) sc' < last C t (.stmt (.requireReason c m)) sc := by
  refine transfer base low cost ?_; simp only [params, same] at *; written
/-- **The instance at `trailing C`**: it follows `refined C`, and the drop holds at a prepared literal reason. -/
theorem trailing_meets [FreshNames] {Γ : ECtx} : Follows C (ReasonTrailing.trailing C) ∧ ∀ {c c' m m' : RawExpr},
    StmtDecreases.Prepared C sc Γ (.requireReason c m) (.requireReason c' m') → m'.bytesLit?.isSome = true →
    last C (ReasonTrailing.trailing C) (.stmt (.revertReason m')) {sc with top := false} <
      last C (ReasonTrailing.trailing C) (.stmt (.requireReason c m)) sc := by
  refine ⟨fun _ _ _ _ => ReasonTrailing.of_refined, fun {c c' m m'} prep lit => last_reason
    (fun _ _ _ _ => ReasonTrailing.of_refined) rfl ?_ ?_ (ReasonTrailing.reason_drops prep lit)⟩
  · obtain ⟨bs, h⟩ := Option.isSome_iff_exists.mp lit
    rw [bytesLit_shape m' bs h, literal_tally]; exact Nat.zero_le _
  · rw [(ReasonTrailing.refined_costs _ c m').1 _ (.inl rfl), (ReasonTrailing.refined_costs sc c m).2.2]
    have := ReasonTrailing.literal_cost (ReasonTrailing.passes_reason prep) lit; omega

/-- At the concrete base, the revert that reads the generated reason holder also drops. -/
theorem trailing_read (c m : RawExpr) (x : String) (sc : ElabScope) :
    last C (ReasonTrailing.trailing C) (.stmt (.revertReason (.name x))) {sc with top := false} <
      last C (ReasonTrailing.trailing C) (.stmt (.requireReason c m)) sc := by
  refine last_reason (fun _ _ _ _ => ReasonTrailing.of_refined) rfl (Nat.zero_le _) ?_
    (ReasonTrailing.read_drops c m x sc)
  rw [(ReasonTrailing.refined_costs _ c _).1 _ (.inl rfl), (ReasonTrailing.refined_costs sc c m).2.2]
  have := hoistCost_pos (C := C) m
  show 4 * (1 + 1) ≤ _
  omega

/-! ## The image of a call under the passes -/
theorem Image.trans {k l : Nat} {a b c : RawExpr} (h : Image C M k a b) (h' : Image C M l b c) : Image C M (l * k) a c :=
  ⟨Nat.le_trans h'.1 (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ h.1), Nat.le_trans h'.2 h.2⟩
private theorem images {k : Nat} {F : RawExpr → Except String RawExpr} (img : ∀ a b, F a = .ok b → Image C M (k + 1) a b)
    (run : as.mapM F = .ok bs) (f : String) : Image C M (k + 1) (.call f as) (.call f bs) := by
  have low := maps run fun a _ b h => (img a b h).2
  have high : heights bs ≤ (k + 1) * heights as := mapM_height_limit F as bs _ (fun a ha b h =>
    Nat.le_trans (img a b h).1 (Nat.mul_le_mul_left _ (ElabCallHeight.mem_height_le ha))) run
  have := Nat.mul_le_mul_right (cost f) (Nat.le_add_left 1 k)
  constructor <;> simp only [height, tally, low.2, Nat.mul_add] <;> omega
private theorem orders (a b : RawExpr) (h : a.orderNamed sc.funs = .ok b) : Image C (params sc) 1 a b :=
  ⟨by simpa using orderNamed_height _ _ _ h, order_keep _ _ h⟩
private theorem eval_one {F : RawExpr → Except String RawExpr} (run : (RawStmt.eval [x]).mapExprsM F = .ok s) :
    ∃ y, s = .eval [y] ∧ F x = .ok y := by
  simp only [RawStmt.mapExprsM, List.mapM_cons, List.mapM_nil, pure_bind, bind_assoc] at run
  obtain ⟨y, h, eq⟩ := RankPotential.bind_ok run; cases eq; exact ⟨y, rfl, h⟩
variable [FreshNames] {Γ : ECtx}
private theorem functions : FunctionTerms C Γ (tally C M) := by
  constructor
  case receiver =>
    intro e r f hm; unfold extMember? extRecv? at hm; repeat' split at hm
    all_goals simp only [Option.map_some, Option.map_none, Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at hm
    all_goals obtain ⟨rfl, rfl⟩ := hm; tallied
  case project => intro m e _; dsimp only; split <;> tallied
  case cast =>
    intro T a b run
    rcases FreshBounds.encodeCallArg_primitive run with rfl | ⟨rfl, _⟩ <;> first | exact Nat.le_refl _ | tallied
  all_goals intros; tallied
private theorem bytesTerms : ByteTerms C Γ (tally C M) := by
  constructor
  case fixed =>
    intro f n o a out _ run; cases lit : o.bytesLit? <;> simp only [lit, pure_bind] at run
    case some => obtain ⟨_, _, run⟩ := RankPotential.bind_ok run; cases run; exact Nat.zero_le _
    split at run <;> cases run <;> (repeat' split) <;> first | (unfold widenBytes; tallied; done) | tallied
  case byteIndex => intro n b i y run; unfold bytesAt at run; (repeat' split at run) <;> cases run <;> tallied
  all_goals intros; tallied
private theorem node_keep (unc : Bool) (e : RawExpr) : ElabNarrowBounds.Obs (narrowWrapNode C unc Γ e) (tally C M · ≤ tally C M e) := by
  unfold narrowWrapNode; dsimp only
  repeat' first
    | cases ‹RawExpr.binop _ _ _ = .binop .shl _ _› | with_reducible exact obs_pure (Nat.le_refl _)
    | (with_reducible refine obs_pure ?_; (repeat' split) <;> tallied; done) | (intro _ run; cases run; done)
    | rw [pure_bind] | with_reducible refine iteInduction (motive := (ElabNarrowBounds.Obs · _)) (fun _ => ?_) fun _ => ?_
    | with_reducible refine obs_any fun _ => ?_ | split
private theorem narrow_keep (unc : Bool) (e out : RawExpr) (run : narrowPure C unc Γ e = .ok out) :
    tally C M out ≤ tally C M e := by
  have ih (a : RawExpr) (_ : a.nodes < e.nodes) (b : RawExpr) (hb : narrowPure C unc Γ a = .ok b) := narrow_keep unc a b hb
  obtain ⟨num, name, bool, env, tuple, assign, opAssign⟩ := narrowPure_other C unc Γ
  cases e <;> simp only [RawExpr.nodes] at ih
  all_goals simp only [num, name, bool, env, tuple, assign, opAssign, narrowPure_binop, narrowPure_unop, narrowPure_field,
    narrowPure_index, narrowPure_ternary, narrowPure_incDec, narrowPure_newArr, narrowPure_call, narrowPure_modular,
    narrowPure_named] at run
  case' index a k =>
    replace run : (do pure (RawExpr.index (← narrowPure C unc Γ a) (← narrowPure C unc Γ k))) = Except.ok out := by
      repeat' split at run
      · exact (RankPotential.bind_ok run).choose_spec.2
      all_goals simpa only [pure_bind] using run
  all_goals
    repeat' first
      | (obtain ⟨b, hb, run⟩ := RankPotential.bind_ok run; have := ih _ (by omega) b hb)
      | (obtain ⟨bs, hs, run⟩ := RankPotential.bind_ok run
         obtain ⟨_, len⟩ := maps hs fun a ha b hb => ih a (by have := RawExpr.nodes_lt_of_mem ha; omega) b hb)
    first
      | (refine Nat.le_trans (node_keep unc _ _ run) ?_; simp only [tally] at *; omega)
      | (cases run; simp only [tally] at *; (try rw [len]); omega)
termination_by e.nodes
private theorem fns (a b : RawExpr) (h : fnPure C Γ a = .ok b) : Image C M 12 a b :=
  ⟨ElabV3.fnPure_weighted_height_fresh C Γ a b h, fnPure_keep constructors casts functions a b h⟩
private theorem bytes (a b : RawExpr) (h : bytesPure C Γ a = .ok b) : Image C M 16 a b :=
  ⟨ElabV3.bytesPure_weighted_height_fresh C Γ a b h, bytesPure_keep constructors casts bytesTerms a b h⟩
private theorem narrows (unc : Bool) (a b : RawExpr) (h : narrowPure C unc Γ a = .ok b) : Image C M 11 a b :=
  ⟨ElabNarrowBounds.narrowPure_height_le_fresh C unc Γ a b h, narrow_keep unc a b h⟩
/-- The function-value pass keeps the head `#callValue`. -/
private theorem fn_head (run : fnPure C Γ (.call callValueName as) = .ok x) : ∃ xs, x = .call callValueName xs := by
  cases as with
  | nil => rw [fnPure_call_nil] at run; cases run; exact ⟨_, rfl⟩
  | cons h as =>
    rw [fnPure_callValue C Γ _ h as (by decide) (by simp [show encodeBuiltin callValueName = false by decide])
      (by decide)] at run; dsimp only at run
    repeat' first | (cases run; exact ⟨_, rfl⟩) | split at run | obtain ⟨_, _, run⟩ := RankPotential.bind_ok run
/-- The arguments of a named call after its passes. -/
theorem named_image (prep : NamedPrepared C sc Γ f as bs) : Image C (params sc) 2112 (.call f as) (.call f bs) := by
  obtain ⟨o, y, w, _, h₁, h₂, h₃, h₄⟩ := prep
  have fn : Image C (params sc) 12 (.call f o) (.call f y) := by
    unfold fnArgs at h₂; split at h₂
    · rename_i self; cases beq_iff_eq.mp self; obtain ⟨v, hv, h₂⟩ := RankPotential.bind_ok h₂
      obtain ⟨xs, rfl⟩ := fn_head hv; cases h₂; exact fns _ _ hv
    · exact images fns h₂ f
  exact (((images orders h₁ f).trans fn).trans (images bytes h₃ f)).trans (images (narrows _) h₄ f)
/-- The operand of a discarded built-in. -/
theorem discard_image : DiscardPrepared C sc Γ f as e → Image C (params sc) 2112 (.call f as) e :=
  fun ⟨_, _, _, _, h₁, h₂, h₃, h₄⟩ => (((images orders h₁ f).trans (fns _ _ h₂)).trans (bytes _ _ h₃)).trans (narrows _ _ _ h₄)
private theorem computed_image {routed ready : RawStmt} (name : ∀ x, e ≠ .name x)
    (prep : PreparedCall C sc Γ (.call e as) routed ready) :
    (∀ es es', routed = .eval es → ready = .eval es' → ∀ x ∈ es', Image C (params sc) 2112 (called e as) x) ∧
    ∀ xs ys, routed = .call (.name callValueName) xs → ready = .call (.name callValueName) ys →
      Image C (params sc) 2112 (called e as) (.call callValueName ys) := by
  obtain ⟨_, m, w, _, _, _, h₁, path, h₂, h₃, h₄⟩ := prep
  obtain ⟨e', he, h₁⟩ := RankPotential.bind_ok h₁; obtain ⟨as', ha, h₁⟩ := RankPotential.bind_ok h₁; cases h₁
  have first : Image C (params sc) 1 (called e as) (.call callValueName (e' :: as')) := by
    rw [called_eq name]
    exact images orders (by rw [List.mapM_cons, he, ha]; rfl) _
  have drop (g : String) : Image C (params sc) 1 (called e as) (.call g as') := by
    have := cost_le g; have := count_le g as'.length
    refine first.trans (l := 1) ⟨?_, ?_⟩
    all_goals simp only [height, heights, tally, tallies, count_self, List.length_cons,
      show cost callValueName = 9 from rfl]; omega
  have shape : (∃ g, routed = .eval [.call g as']) ∨ routed = .call (.name callValueName) (e' :: as') ∨
      routed = .call e' as' := by
    rw [← path]; unfold entryBuiltin; (repeat' split) <;> first
      | exact .inl ⟨_, rfl⟩
      | (unfold entryValue; (repeat' split) <;> first | (cases ‹RawStmt.call _ _ = _›; simp; done) | simp_all)
  constructor
  · rintro es es' rfl rfl x hx
    obtain ⟨g, eq⟩ | eq | eq := shape <;> cases eq
    obtain ⟨x₁, rfl, k₁⟩ := eval_one (StmtDecreases.lift_ok (sc := sc) h₂).1
    obtain ⟨v, run, h₃⟩ := RankPotential.bind_ok h₃; obtain ⟨x₂, rfl, k₂⟩ := eval_one run
    cases h₃; obtain ⟨x₃, eq, k₃⟩ := eval_one h₄; cases eq; cases List.mem_singleton.mp hx
    exact (((drop g).trans (fns _ _ k₁)).trans (bytes _ _ k₂)).trans (narrows _ _ _ k₃)
  · rintro xs ys rfl rfl
    have start : Image C (params sc) 1 (called e as) (.call callValueName xs) := by
      obtain ⟨g, eq⟩ | eq | eq := shape <;> cases eq <;> first | exact first | exact drop _
    unfold entryFn at h₂; simp only [beq_self_eq_true, if_true] at h₂
    change ((ElabM.lift (fnPure C Γ (.call callValueName xs)) >>= fun v => match v with
      | .call _ zs => pure (.call (.name callValueName) zs)
      | _ => pure (.call (.name callValueName) xs)) : ElabM RawStmt) sc _ _ = _ at h₂
    cases hv : fnPure C Γ (.call callValueName xs) <;> rw [hv] at h₂ <;> try cases h₂
    obtain ⟨zs, rfl⟩ := fn_head hv; cases h₂; obtain ⟨_, run, eq⟩ := RankPotential.bind_ok h₃
    simp only [RawStmt.mapExprsM, (bytesPure_other C Γ).2.1, pure_bind] at run
    obtain ⟨us, hu, same⟩ := RankPotential.bind_ok run; cases same; cases eq
    simp only [RawStmt.mapExprsM, (narrowPure_other C _ Γ).2.1, pure_bind] at h₄
    obtain ⟨vs, hw, same⟩ := RankPotential.bind_ok h₄; cases same
    exact ((start.trans (fns _ _ hv)).trans (images bytes hu _)).trans (images (narrows _) hw _)
/-- **The fields `discard`, `builtin`, `ordinary` and `constructor`**: below a named call statement drop the
requests of a discarded built-in and of one hoisted whole, and every `.callRet` on the prepared arguments. -/
theorem named_last (base : Follows C t) (out : Outputs C R sc) :
    (∀ e, DiscardPrepared C sc Γ f as e → ∀ i, Requests C R e i → Below C t (.name f) as sc i) ∧
    ∀ actuals, NamedPrepared C sc Γ f as actuals →
      (∀ i, Requests C R (.call f actuals) i → Below C t (.name f) as sc i) ∧
      ∀ prepared, Prepared R actuals prepared → prepared.length ≤ actuals.length →
        ∀ res w u c rn sf, Below C t (.name f) as sc (.callRet f prepared res w u c rn sf) :=
  ⟨fun _ prep _ h => requested base out (discard_image prep) h, fun _ prep =>
    ⟨fun _ h => requested base out (named_image prep) h, fun _ => result base out (named_image prep)⟩⟩
/-- The guarded last-component premise used by the raised named-call route. -/
theorem named_last_premise (base : Follows C t) (out : Outputs C R sc)
    (V W : Call → ElabScope → Nat) :
    RaisedStatementCalls.NamedLast C R V W (last C t) f as sc Γ := by
  have drops := named_last (C := C) (t := t) (f := f) (as := as) (Γ := Γ) base out
  exact ⟨fun x prep i req _ => drops.1 x prep i req,
    fun xs prep _ _ i req _ => (drops.2 xs prep).1 i req,
    fun xs prep _ _ ys hp len _ => (drops.2 xs prep).2 ys hp len _ _ _ _ _ _,
    fun xs prep _ eq _ ys hp len _ => by
      subst f
      exact (drops.2 xs prep).2 ys hp len _ _ _ _ _ _⟩

/-- **The fields `builtin` and `dispatch`**: below the call statement of a computed callee drop the requests
of the built-in that it is routed to, and every `.callRet` of `#callValue` on the prepared arguments. -/
theorem computed_last (base : Follows C t) (out : Outputs C R sc) (name : ∀ x, e ≠ .name x) :
    (∀ es es', PreparedCall C sc Γ (.call e as) (.eval es) (.eval es') → ∀ x ∈ es', ∀ i,
      Requests C R x i → Below C t e as sc i) ∧
    ∀ xs ys, PreparedCall C sc Γ (.call e as) (.call (.name callValueName) xs) (.call (.name callValueName) ys) →
      ∀ prepared, Prepared R ys prepared → prepared.length ≤ ys.length →
        ∀ res w u c rn sf, Below C t e as sc (.callRet callValueName prepared res w u c rn sf) :=
  ⟨fun _ _ prep x hx _ h => requested base out ((computed_image name prep).1 _ _ rfl rfl x hx) h,
    fun _ _ prep _ => result base out ((computed_image name prep).2 _ _ rfl rfl)⟩
omit [FreshNames] in
private theorem argument_image (ha : x ∈ bs) :
    Image C M 1 (.call f bs) x := by
  have hh := ElabCallHeight.mem_height_le ha
  have ht := tally_mem (C := C) (M := M) ha
  simp only [Image, height, tally, Nat.one_mul]
  exact ⟨Nat.le_trans hh (Nat.le_add_left _ _), Nat.le_trans ht (Nat.le_add_left _ _)⟩

omit [FreshNames] in
private theorem modular_image (op : ModOp) (a b k : RawExpr) :
    Image C M 1 (.call f [a, b, k]) (.modular op a b k) := by
  have pos : 1 ≤ cost f := by
    simpa only [height, heights, Nat.add_zero] using ElabCallHeight.height_pos (.call f [])
  simp only [Image, height, heights, tally, tallies, Nat.max_zero, Nat.one_mul]
  omega

omit [FreshNames] in
private theorem copy_below (base : Follows C t)
    (img : Image C (params sc) 2112 (called e as) (.call f bs)) (T : RawTy) (y x : String) :
    Below C t e as sc (.stmt (.declMemory T y (some (.name x)))) := by
  refine falls base img (by written) ?_
  have h := unit_le_reserve (C := C) f bs.length
  have u := sixteen_le_unit (C := C)
  rw [call_weight]
  simp [potential, stmtCost, own, ElabV3.statementCallExprs, RawStmt.exprs, charges, direct,
    RankPotential.charge, hoistCost, weight, nested] <;> omega

/-- All named-call production comparisons at the last component, at the original reader.
The argument, modular and late-copy comparisons also drop when the leading components tie. -/
theorem named_comparisons (base : Follows C t) (out : Outputs C R sc) :
    StatementNamedCallGeneralOrder.Comparisons C R (last C t) f as sc Γ := by
  have h := named_last (C := C) (t := t) (f := f) (as := as) (Γ := Γ) base out
  refine ⟨h.1, fun _ prep _ _ => (h.2 _ prep).1, ?_, ?_, ?_,
    fun _ prep _ _ bs hp len => (h.2 _ prep).2 bs hp len _ _ _ _ _ _,
    fun _ prep _ eq _ bs hp len => ?_⟩
  · intro op a b k prep _ _ _ i req
    exact requested base out ((named_image prep).trans (modular_image op a b k)) req
  · intro xs prep _ a ha i req
    exact requested base out ((named_image prep).trans (argument_image ha)) req
  · intro xs prep _ _ _ T y x
    exact copy_below base (named_image prep) T y x
  · subst f
    exact (h.2 _ prep).2 bs hp len _ _ _ _ _ _

/-- The computed dispatch drops on a successful run of the production preparer.
The measured rank may include earlier components before `last C t`. -/
theorem computed_dispatch {α : Type} [WellFoundedRelation α]
    {p : Call → ElabScope → α} [DecidableRel (WellFoundedRelation.rel (α := α))]
    (base : Follows C t) (out : Outputs C R sc) (name : ∀ x, e ≠ .name x)
    (runs : AnyHoistV2.WithinV2 C R p)
    {xs ys actual : List RawExpr} {st next : ECtx × Nat} {memo nextMemo : CallMemo} {P : SProg C}
    (prep : PreparedCall C sc Γ (.call e as) (.call (.name callValueName) xs)
      (.call (.name callValueName) ys))
    (run : (callBodyRec C (knotWith (weightedRank C p) C)).hoistCallArgs callValueName ys sc st memo =
      .ok (((P, actual), next), nextMemo)) :
    Below C t e as sc (.callRet callValueName actual none 256 false false false false) := by
  have prepared := HoistCallTailDecreases.prepared_of_outputs
    (fun e sc st memo o st' memo' run => runs e sc o ⟨st, memo, st', memo', run⟩)
    _ _ ys sc st memo (P, actual) next nextMemo run
  have few := HoistCallTailDecreases.prepared_length _ _ _ ys _ _ _ _ _ _ run
  exact (computed_last base out name).2 xs ys prep actual prepared few _ _ _ _ _ _

/-- The measured computed-call comparisons, including a late copy reached by the real
argument preparer and the dispatch on the arguments it returns. -/
theorem computed_comparisons (base : Follows C t) (out : Outputs C R sc) (name : ∀ x, e ≠ .name x)
    (runs : AnyHoistV2.WithinV2 C R (last C t)) :
    StatementComputedCallGeneralOrder.Comparisons C R (last C t) (.call e as) sc Γ := by
  have h := computed_last (C := C) (t := t) (e := e) (as := as) (Γ := Γ) base out name
  refine ⟨fun _ _ prep x hx i req _ _ _ _ _ => h.1 _ _ prep x hx i req, ?_, ?_, ?_⟩
  · intro xs ys prep x hx i req _ _ _ _ _
    exact requested base out (((computed_image name prep).2 _ _ rfl rfl).trans (argument_image hx)) req
  · intro xs ys prep T y x _ _ _ _ _
    exact copy_below base ((computed_image name prep).2 _ _ rfl rfl) T y x
  · intro xs ys prep st memo P actual next nextMemo run
    exact computed_dispatch base out name runs prep run

/-- A candidate or captured call of `#callValue(h, …)`, on no more arguments of no larger tally, is at no
higher level than the `.callRet`. -/
theorem candidate_level (g : String) (h : RawExpr) (rest args : List RawExpr) (few : args.length ≤ rest.length)
    (low : tallies C M args ≤ tallies C M rest) (res res' : Option (Var × PrimTy)) (w : Nat) (u c rn sf : Bool) :
    level C M (.stmt (CallDispatchConditional.candidateCall res args g)) ≤
      level C M (.callRet callValueName (h :: rest) res' w u c rn sf) := by
  have := count_le g args.length
  rcases res with _ | ⟨x, q⟩ <;> simp only [CallDispatchConditional.candidateCall] <;> written
/-- **`CapturePays` at the new component.** -/
theorem last_pays (base : Follows C t) : CapturePays C (last C t) := fun sc e as res w rn sf h top sel =>
  have low := refined_pays C sc e as res w rn sf h top sel
  transfer base (base _ _ _ _ low) (Nat.le_of_lt low)
    (candidate_level _ e as as (Nat.le_refl _) (Nat.le_refl _) _ _ _ _ _ _ _)

omit [FreshNames] in
/-- The synthetic all-requests condition `Keeps` cannot hold at the repaired component.
For an undeclared `#callValue` it asks for the reverse of the dispatch comparison of
a computed call statement. -/
theorem not_keeps (base : Follows C t) (free : Undeclared sc) (e : RawExpr) (as : List RawExpr)
    (name : ∀ x, e ≠ .name x) :
    ¬ Keeps C (last C t) := by
  intro keep
  have shape : called e as = .call callValueName (e :: as) := called_eq name
  have drops : Below C t e as sc (.callRet callValueName (e :: as) none 256 false false false false) := by
    refine falls base (x := called e as) ⟨by omega, Nat.le_refl _⟩ ?_ ?_
    · rw [shape]; exact Nat.le_refl _
    · rw [shape]; exact Nat.le_of_lt (ReceiverPush.callCost_lt_weight _ _)
  have roots : ElabV3.statementCallExprs (.call e as) = e :: as := by
    cases e <;> first | rfl | exact absurd rfl (name _)
  have h := unit_le_reserve (C := C) callValueName (e :: as).length
  have u := sixteen_le_unit (C := C)
  have c : callCost C sc callValueName (e :: as) =
      callReserve C callValueName (e :: as).length + weights C (e :: as) - 1 := by
    simp [callCost, call_weight]
  have low : potential C (.stmt (.call e as)) sc < callCost C sc callValueName (e :: as) := by
    refine stmtCost_lt (by rw [c]; omega) ?_ ?_
    · rw [roots, c]
      intro a ha
      have := weight_le_weights (C := C) ha
      omega
    · simp [RawStmt.blocks]
  exact Nat.lt_asymm drops (keep callValueName (e :: as) none 256 false false false sc free
    (.stmt (.call e as)) sc rfl low)

omit [FreshNames] in
/-- The byte-prepared conditional still needs an earlier component. Its request and
source statement both have level zero, and the base comparison runs in reverse. -/
theorem byte_conditional_rises (base : Follows C t) :
    last C t (.stmt PassCostTrailing.test) sc <
      last C t (.hoist (byteAt (.name "y"))) sc := by
  have parent : level C (params sc) (.stmt PassCostTrailing.test) = 0 := by
    have bytes (n) : count bytesIndexName n = 0 := written (.fixed (by decide)) _
    have cast (n) : count "uint8" n = 0 := written (.fixed (by decide)) _
    unfold PassCostTrailing.test byteTest
    written
  have child : level C (params sc) (.hoist (byteAt (.name "y"))) = 0 := by
    simp only [level, byteAt]
    tallied
  simpa only [last, parent, child, charge, Nat.add_zero] using
    base _ _ _ _ (PassCostTrailing.refined_rises (C := C) (sc := sc) "x").1

omit [FreshNames] in
/-- In an unchecked block the narrowed index raises the cost of the generated
holder in each of the two revert arms and in the computed-reason require arm. -/
theorem narrowed_holders_rise (base : Follows C t) (x : String) :
    (∀ w, w = RawStmt.revertReason ∨ w = RawStmt.revertRaw →
      last C t (.stmt (w PassCostTrailing.element)) sc <
        last C t (.stmt (holder "bytes" x PassCostTrailing.wrapped)) sc) ∧
    last C t (.stmt (.requireReason PassCostTrailing.zero PassCostTrailing.element)) sc <
      last C t (.stmt (holder "string" x PassCostTrailing.wrapped)) sc := by
  have cmp := PassCostTrailing.refined_rises (C := C) (sc := sc) x
  have holds {a b : RawStmt} (h : refined C (.stmt a) sc < refined C (.stmt b) sc)
      (ha : level C (params sc) (.stmt a) = 0) (hb : level C (params sc) (.stmt b) = 0) :
      last C t (.stmt a) sc < last C t (.stmt b) sc := by
    simpa only [last, ha, hb, charge, Nat.add_zero] using base _ _ _ _ h
  refine ⟨?_, holds cmp.2.2 ?_ ?_⟩
  · intro w arm
    have low := cmp.2.1 w arm
    rcases arm with rfl | rfl <;> refine holds low ?_ ?_
    all_goals
      simp only [PassCostTrailing.element, PassCostTrailing.wrapped]
      written
  · unfold PassCostTrailing.zero PassCostTrailing.element
    written
  · unfold PassCostTrailing.wrapped
    written

/-- info: 'Solidity.ElabKnotLaws.RankClosed.CallTrailing.charges_rewriting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms charges_rewriting
/-- info: 'Solidity.ElabKnotLaws.RankClosed.CallTrailing.statement_level' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms statement_level
/-- info: 'Solidity.ElabKnotLaws.RankClosed.CallTrailing.trailing_meets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms trailing_meets
/-- info: 'Solidity.ElabKnotLaws.RankClosed.CallTrailing.named_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms named_last
/-- info: 'Solidity.ElabKnotLaws.RankClosed.CallTrailing.computed_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms computed_last
/-- info: 'Solidity.ElabKnotLaws.RankClosed.CallTrailing.last_pays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms last_pays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.CallTrailing.rewriting_charge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms rewriting_charge
/-- info: 'Solidity.ElabKnotLaws.RankClosed.CallTrailing.named_comparisons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms named_comparisons
/-- info: 'Solidity.ElabKnotLaws.RankClosed.CallTrailing.computed_dispatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms computed_dispatch
/-- info: 'Solidity.ElabKnotLaws.RankClosed.CallTrailing.computed_comparisons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms computed_comparisons
/-- info: 'Solidity.ElabKnotLaws.RankClosed.CallTrailing.not_keeps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms not_keeps
/-- info: 'Solidity.ElabKnotLaws.RankClosed.CallTrailing.byte_conditional_rises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms byte_conditional_rises
/-- info: 'Solidity.ElabKnotLaws.RankClosed.CallTrailing.narrowed_holders_rise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms narrowed_holders_rise
end Solidity.ElabKnotLaws.RankClosed.CallTrailing
