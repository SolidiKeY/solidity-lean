import Solidity.Correctness.Elab.KnotStable.RankClosed.EncoderCosts
import Solidity.Correctness.Elab.KnotStable.RankClosed.PassCostTrailing
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedDeclaredCallValue
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedStatementCore
import Solidity.Correctness.Elab.KnotStable.RankClosed.ReasonTrailing
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementNamedCallGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementComputedCallGeneralOrder

/-!
# A last component that drops at call statements

`last C t` adds a charge to a base `t` that follows `refined C` (`Follows`), at every contract and `FreshNames`:
a sum over the levels below a request, of what `t` gives above the bound `grown` on `refined C`. A call
statement is one level above the hoist of its call, and so pays for unpaid names and for heavier arguments.

* `charges_rewritten`: `last C t` at `e(as);`, for `e` no name, is at least `refined C` at `#callValue(e, as);`.
* `transfer`: a drop of `t` is one of `last C t` where neither `refined C` nor the level rises.
* `named_comparisons` and `computed_comparisons` are the two `Comparisons` in full, the second at a callee that
  is no name. They assume `Outputs`, and the second that the outputs of the knot at `last C t` are in `R`.
* `trailing_meets`: `ReasonTrailing.trailing C` qualifies as `t`, with the drop at a prepared literal reason.
* The landed bounds of `refined C` hold at `last C t` for: the call tail (`last_tail`) and the built-ins with
  `ecrecover` and `erc7201`, declared or not (`last_builtins`), both for `Outputs`, the first under a condition on
  the name of a called value; every statement in a block, those of loops and `try` included (`last_nested`);
  `unchecked` and `requireMsg` (`last_scopeBounds`); own expressions under the condition of `refined_descent`
  (`last_descent`); the dispatches of a declared `#callValue` (`last_callValueBounds`), and of an undeclared one
  through a captured callee (`last_pays`).

**Where it rises, at every base**: at `if (x[y] == b)`, `revert(arr[u + v])` and `require(y == 0, arr[u + v])`,
whose requests after the passes cost more at `refined C` (`others_rise`), and at some chain of tests below a call
without arguments through a name of `TryPushCodings.Written`, such as `bool8` (`dispatch_rises`).

That the outputs of the knot meet `Outputs` is not proved here. Not treated, among others: the other requests below
the `.callRet` of an undeclared function, own expressions that the passes changed, the operands of `try`, the step
of a loop to its lowering, pushes, sends and tuples. `Solidity.Goals.elabKernelTotal` stays open.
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
/-- `last C t` at a computed call statement is above the base at the hoist of `#callValue(e, as)`. -/
theorem charges_rewriting (base : Follows C t) (name : ∀ x, e ≠ .name x) :
    t (.hoist (.call callValueName (e :: as))) sc < last C t (.stmt (.call e as)) sc := by
  have low : Below C t e as sc (.hoist (called e as)) := falls base (x := called e as)
    ⟨by omega, Nat.le_refl _⟩ (Nat.le_refl _) (hoistCost_le _)
  cases e; case name => exact absurd rfl (name _)
  all_goals exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) low
/-- **At the rewritten statement `#callValue(e, as);`**: `last C t` at a computed call statement is at least what
`refined C` charges it, and above the base there, whether `#callValue` is declared or not. -/
theorem charges_rewritten (base : Follows C t) (name : ∀ x, e ≠ .name x) :
    refined C (.stmt (.call (.name callValueName) (e :: as))) sc ≤ last C t (.stmt (.call e as)) sc ∧
      t (.stmt (.call (.name callValueName) (e :: as))) sc < last C t (.stmt (.call e as)) sc := by
  have eq : called e as = .call callValueName (e :: as) := by cases e <;> first | rfl | exact absurd rfl (name _)
  have climb (n : Nat) : n ≤ t (.hoist (tower n)) { funs := [] } := n.rec (Nat.zero_le _) fun n ih =>
    Nat.lt_of_le_of_lt ih (base _ _ _ _ (by rw [tower_high, tower_high]; omega))
  have cheap : stmtCost C sc (.call (.name callValueName) (e :: as)) < weight C (called e as) + 2 := by
    rw [eq, call_weight]; have := unit_le_reserve (C := C) callValueName (e :: as).length; have := sixteen_le_unit (C := C)
    refine stmtCost_lt (by omega) (fun x hx => ?_) nofun
    simp only [ElabV3.statementCallExprs, RawStmt.exprs, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · rw [call_weight]; simp only [List.length_cons] at *; omega
    · simp only [weight]; omega
    · have := weights_le.1 (Nat.le_refl (weights C (e :: as))) x (List.mem_cons.2 hx); omega
  have big := ((weighs C (params sc) _).1 (called e as) (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)) _)).1
  have big := Nat.le_trans big (Nat.mul_le_mul_left _ (high (C := C) (sc := sc) e as))
  have small : refined C (.stmt (.call (.name callValueName) (e :: as))) sc ≤
      grown C (2 * tally C (params sc) (called e as)) (refined C (.stmt (.call e as)) sc) := by
    have := refined_le (C := C) (.stmt (.call (.name callValueName) (e :: as))) sc
    have := weight_pos (C := C) (called e as)
    simp only [potential, grown, Nat.mul_left_comm _ 2112] at *; omega
  have := climb (grown C (2 * tally C (params sc) (called e as)) (refined C (.stmt (.call e as)) sc))
  have := base _ (.hoist (tower _)) sc { funs := [] } (Nat.lt_of_le_of_lt small (by rw [tower_high]; exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_mul_of_pos_left _ (by decide))))
  unfold last; rw [level_call]; show _ ≤ _ + (_ + _) ∧ _ < _ + (_ + _); omega
/-- **What is asked of the output relation** at `sc`: an output weighs no more, and its tally is no larger. -/
structure Outputs (C : Contract) (R : RawExpr → RawExpr → Prop) (sc : ElabScope) : Prop where
  within : ∀ a b, R a b → Within C a b
  tally : ∀ a b, R a b → tally C (params sc) b ≤ tally C (params sc) a
/-- The level of a statement that is written out. -/
local macro "written" : tactic => `(tactic| (simp [level, RawStmt.flatMapDeep_eq, top, called, RawStmt.blocks,
  RawStmt.exprs, RawLoopSpec.exprs, tally, tallies, count_self, *] <;> omega))
private theorem literal_tally (bs : List Nat) : tally C M (.bytesLit bs) = 0 := by
  have : tallies C M (bs.map .num) = 0 := Nat.le_zero.mp (tallies_le.2 (by simp [tally]))
  simp only [RawExpr.bytesLit, tally, this, written (.fixed (by decide : bytesLitName ∈ TryPushCodings.fixedNames))]
/-- A named construction, and the call that it becomes. -/
private theorem named_tally (f : String) (ns : List String) (args : List RawExpr) :
    tally C M (HoistBuiltinDecreases.namedCall C f ns args) ≤ tally C M (.named f ns args) := by
  have := selected (C := C) (M := M) (as := args) ((C.structFields f).map (·.1)) ns
  have := count_mono (f := f) (Nat.le_max_right M (C.structFields f).length)
  simp only [HoistBuiltinDecreases.namedCall, tally, List.length_map]; omega
/-- **No request of an expression is above it**, if outputs do not raise the tally. -/
theorem requests_level (out : ∀ a b, R a b → tally C M b ≤ tally C M a) (h : Requests C R e i) :
    level C M i ≤ 2 * tally C M e := by
  have output {a b} (o : Output R a b) : tally C M b ≤ tally C M a :=
    o.elim (fun ⟨_, h⟩ => h ▸ Nat.zero_le _) (out _ _)
  induction h with
  | call => exact Nat.le_refl _
  | named f ns args => exact Nat.mul_le_mul_left 2 (named_tally f ns args)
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
    rw [show called e as = .call callValueName (e :: as) by cases e <;> first | rfl | exact absurd rfl (name _)]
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

/-! ## The call tail -/
omit [FreshNames] in
private theorem level_leaf (h : s.blocks = []) : level C M (.stmt s) = top C M s := by
  simp [level, RawStmt.flatMapDeep_eq _ s, h]
/-- The level of a statement without blocks. -/
local macro "leaf" : tactic => `(tactic|
  (rw [level_leaf rfl]; simp only [top, RawStmt.exprs, Option.toList, tallies, tally] at *; (try omega)))
section Tail
omit [FreshNames]
open HoistCallTailDecreases (Callee) open StructLiterals (writes capture) open TailLexLift (TailRequest)
/-- The level of a statement, by its own expressions and its blocks. -/
theorem level_le {m : Nat} : level C M (.stmt s) ≤ m ↔
    top C M s ≤ m ∧ ∀ b ∈ s.blocks, ∀ u ∈ b, level C M (.stmt u) ≤ m := by
  simp only [level, fold_le]; rw [RawStmt.flatMapDeep_eq]
  simp only [List.mem_append, List.mem_singleton, List.mem_flatMap]
  exact ⟨fun h => ⟨h _ (.inl rfl), fun b hb u hu x hx => h x (.inr ⟨b, hb, u, hu, hx⟩)⟩,
    fun ⟨h, g⟩ x hx => hx.elim (· ▸ h) fun ⟨b, hb, u, hu, hx⟩ => g b hb u hu x hx⟩
/-- The test chain of a memory dispatch is no higher than its tag, its fallback and the calls that it makes, on names. -/
theorem chain_level {tag : RawExpr} {fail : RawStmt} {m : Nat} (dst : String) (none : tallies C M as = 0)
    (ht : 2 * tally C M tag ≤ m) (hn : 2 * (as.length + 1) ≤ m) (hf : level C M (.stmt fail) ≤ m) :
    ∀ cands, level C M (.stmt (CallArm.memoryChain tag dst as fail cands)) ≤ m
  | [] => hf
  | (g, k) :: cands => by
    have ih := chain_level dst none ht hn hf cands
    have := count_le g as.length
    refine level_le.2 ⟨?_, fun b hb u hu => ?_⟩
    · show 2 * max (max (tally C M tag) 0) 0 ≤ m; omega
    simp only [CallArm.memoryChain, List.foldr_cons, RawStmt.blocks, List.mem_cons, List.not_mem_nil, or_false] at hb
    obtain rfl | rfl := hb <;> cases List.mem_singleton.mp hu
    · leaf
    · exact ih
private theorem fail_level {fail : RawStmt} (h : fail = .revert ∨ fail = CallArm.panicRevert) : level C M (.stmt fail) = 0 := by
  have none : tally C M (.bytesLit ((encodePanic 0x51).map UInt8.toNat)) = 0 := literal_tally _
  rcases h with rfl | rfl
  · simp [level_leaf (s := .revert) rfl, top, RawStmt.exprs, tallies]
  · simp only [CallArm.panicRevert, level_leaf (s := .revertRaw _) rfl, top, RawStmt.exprs, tallies, none]; omega
/-- **No request of the call tail is above the call**, if outputs do not raise the tally and no value is
called through a name of `Written`. -/
theorem tail_level (out : ∀ a b, R a b → tally C M b ≤ tally C M a) (r : TailRequest C R sc f as i)
    (paid : ∀ h rest, HoistCallTailDecreases.ValueCall C sc f as h rest → ¬ TryPushCodings.Written f) :
    level C M i ≤ level C M (.hoist (.call f as)) := by
  have below {a} (h : a ∈ as) : 2 * tally C M a ≤ level C M (.hoist (.call f as)) := by
    have := tally_mem (C := C) (M := M) h; simp only [level, tally]; omega
  have value {h rest} (v : Callee sc f as h rest) : 2 * tally C M h ≤ level C M (.hoist (.call f as)) ∧ (∀ a ∈ rest, 2 * tally C M a ≤ level C M (.hoist (.call f as))) := by
    rcases v with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩
    · exact ⟨below List.mem_cons_self, fun a ha => below (List.mem_cons_of_mem _ ha)⟩
    · exact ⟨Nat.zero_le _, fun a ha => below ha⟩
  cases r with
  | conversion _ _ r => exact Nat.le_trans (requests_level out r) (below List.mem_cons_self)
  | argument _ _ h r => exact Nat.le_trans (requests_level out r) (below h)
  | lateCopy => leaf
  | declaredResult _ _ _ p few _ =>
    have := count_mono (f := f) few
    have : tallies C M _ ≤ tallies C M as := tallies_le.2 fun b hb => by
      rcases p b hb with h | ⟨a, ha, ⟨x, rfl⟩ | h⟩
      · exact tally_mem h
      · exact Nat.zero_le _
      · exact Nat.le_trans (out _ _ h) (tally_mem ha)
    simp only [level, tally]; omega
  | valueResult => exact Nat.le_refl _
  | @structCapture _ _ m n y _ _ _ h =>
    have := below (List.of_mem_zip (l₂ := as) h).2
    unfold StructLiterals.capture; split <;> leaf
  | structWrite _ hv hs =>
    simp only [writes, List.mem_cons, List.mem_map] at hs
    obtain rfl | ⟨m, hm, rfl⟩ := hs
    · leaf
    have : 2 * tally C M m.2 ≤ level C M (.hoist (.call f as)) := by
      have := (List.of_mem_zip hm).2
      rcases hv with ⟨_, rfl⟩ | ⟨_, ys, rfl⟩
      · exact below this
      · obtain ⟨y, _, h⟩ := List.mem_map.mp this; rw [← h]; exact Nat.zero_le _
    leaf
  | @base b _ _ r =>
    have := requests_level out r; have := below (a := .field b "push") List.mem_cons_self
    simp only [tally] at this; omega
  | push T x _ h =>
    have := out _ _ h; have := below (a := .field _ "push") List.mem_cons_self
    leaf
  | redirect =>
    rename_i g rest _ _
    have := count_le g rest.length; simp only [level, tally, tallies, count_self, List.length_cons]; omega
  | @dispatchCapture _ _ _ _ _ _ e _ v he hs =>
    have := value v.callee
    have : 2 * tally C M e ≤ level C M (.hoist (.call f as)) := by
      exact he.elim (fun h => h ▸ this.1) (·.elim (this.2 _) fun ⟨_, h⟩ => h ▸ Nat.zero_le _)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> leaf
  | dispatchTree dst v ht len =>
    have val := value v.callee
    have : count f as.length = as.length + 1 := if_neg (paid _ _ v)
    refine chain_level dst (Nat.le_zero.mp (tallies_le.2 (by simp [tally]))) ?_ ?_ ?_ _
    · exact ht.elim (fun h => h ▸ val.1) (·.elim (val.2 _) fun ⟨_, h⟩ => h ▸ Nat.zero_le _)
    · have : _ ≤ as.length := v.callee.elim (fun h => by rw [h.2]; exact Nat.le_succ _) fun h => Nat.le_of_eq (congrArg _ h.2.2)
      rw [List.length_map, len]; simp only [level, tally]; omega
    · rw [fail_level (by split <;> simp)]; exact Nat.zero_le _
private theorem tallies_append : tallies C M (as ++ bs) = max (tallies C M as) (tallies C M bs) := by
  induction as <;> simp_all [tallies, Nat.max_assoc]
private theorem uncheck_tally (a b : RawExpr) (run : a.uncheck = .ok b) : tally C M b ≤ tally C M a := by
  refine fuel_keep (fun a b run => ?_) _ a b run
  obtain ⟨mid, fold, run⟩ := RankPotential.bind_ok run
  have : tally C M mid ≤ tally C M a := by
    rcases ElabHoist.foldConst_same_or_lit a mid fold with rfl | lit
    · exact Nat.le_refl _
    · have : tally C M mid = 0 := by
        unfold RawExpr.isLit at lit; split at lit <;> first | rfl | (simp only [tally]; done) | cases lit
      omega
  cases mid <;> simp only [] at run <;> cases run <;> simpa only [tally] using this
/-- `top` as the charge of one expression, for `RaisedStatementCore.uncheck_deep`. -/
private def packed : RawStmt → List RawExpr
  | .call e as => [called e as]
  | s => [.tuple s.exprs]
private noncomputable def packedTop (C : Contract) (M : Nat) : RawExpr → Nat
  | .tuple es => 2 * tallies C M es
  | e => 2 * tally C M e + 1
private theorem packed_level (s : RawStmt) (n : Nat) :
    LoopCodings.most (packedTop C M) (s.flatMapDeep packed) ≤ n ↔ level C M (.stmt s) ≤ n := by
  generalize size : CalleeKernel.stmtWeight s = k
  induction k using Nat.strongRecOn generalizing s with
  | ind k ih =>
    have own : (∀ e ∈ packed s, packedTop C M e ≤ n) ↔ top C M s ≤ n := by
      cases s <;> try exact List.forall_mem_singleton
      rename_i e as; cases e <;> exact List.forall_mem_singleton
    have inner := fun b hb u hu => ih _ (size ▸ Nat.lt_of_le_of_lt (mem_le hu).2.2 (block_le (s := s) (b := b) hb).2.2) u rfl
    rw [level_le, RawStmt.flatMapDeep_eq, ← own]
    simp only [LoopCodings.most_le, List.forall_mem_append, List.mem_flatMap] at inner ⊢
    grind
/-- What the wrapping rewrite makes of a statement's own expressions is no higher, alone and as a call. -/
private theorem uncheck_own {out : RawStmt} (run : s.mapExprsM RawExpr.uncheck = .ok out) : tallies C M out.exprs ≤ tallies C M s.exprs :=
  tallies_le.2 fun e he => by
    obtain ⟨x, hx, rfl | h⟩ := RawStmt.mapExprsM_origin _ _ out run e he
    · exact tally_mem hx
    · exact Nat.le_trans (uncheck_tally _ _ h) (tally_mem hx)
private theorem uncheck_called {e' : RawExpr} {as' : List RawExpr} (he : e.uncheck = .ok e') (ha : as.mapM RawExpr.uncheck = .ok as') :
    tally C M (called e' as') ≤ tally C M (called e as) := by
  have ⟨low, len⟩ := maps (C := C) (M := M) ha fun a _ b h => uncheck_tally a b h
  have own := uncheck_tally (C := C) (M := M) e e' he
  cases e with
  | name f =>
    have : e' = .name f := by
      unfold RawExpr.uncheck RawExpr.mapM at he; generalize RawExpr.mapMSlack + _ = fuel at he
      cases fuel <;> first | (cases he; done) | (rw [RawExpr.mapMFuel_succ] at he; cases he; rfl)
    subst this
    simp only [called, tally, len]; omega
  | _ => cases e' <;> simp only [called, tally, tallies, count_self, List.length_cons, len] at * <;>
      (try have := count_le ‹String› as.length) <;> omega
attribute [local irreducible] RawExpr.uncheck in
private theorem packed_keeps : RaisedStatementCore.Keeps (packedTop C M) packed := fun s s' run => by
  have one {a b} := uncheck_tally (C := C) (M := M) a b
  have many {as bs : List RawExpr} (h : as.mapM RawExpr.uncheck = .ok bs) := maps (C := C) (M := M) h fun a _ b h => uncheck_tally a b h
  have option {a b : Option RawExpr} (h : a.mapM RawExpr.uncheck = .ok b) : tallies C M b.toList ≤ tallies C M a.toList :=
    uncheck_own (s := .ret a) (out := .ret b) (by simp only [RawStmt.mapExprsM, h]; rfl)
  rw [uncheckStmts.eq_def] at run
  cases s <;> try cases ‹OFMode›
  case call e as =>
    obtain ⟨_, head, run⟩ := RankPotential.bind_ok run; obtain ⟨_, _, run⟩ := RankPotential.bind_ok run; cases run
    obtain ⟨e', he, head⟩ := RankPotential.bind_ok head; obtain ⟨as', ha, head⟩ := RankPotential.bind_ok head; cases head
    have := uncheck_called (C := C) (M := M) he ha
    have pack (e as) : packedTop C M (called e as) = 2 * tally C M (called e as) + 1 := by cases e <;> rfl
    simp only [packed, LoopCodings.most, pack]; omega
  all_goals first
    | (cases run; done)
    | (obtain ⟨_, head, run⟩ := RankPotential.bind_ok run; have := uncheck_own (C := C) (M := M) head; obtain ⟨_, _, run⟩ := RankPotential.bind_ok run
       cases run; simp only [RawStmt.mapExprsM] at head
       repeat' (obtain ⟨_, _, next⟩ := RankPotential.bind_ok head; clear head; have head := next; clear next)
       cases head; exact Nat.max_le.2 ⟨Nat.le_trans (Nat.mul_le_mul_left 2 this) (Nat.le_max_left ..), Nat.zero_le _⟩)
    | (simp only [pure_bind] at run
       repeat' (obtain ⟨_, _, next⟩ := RankPotential.bind_ok run; clear run; have run := next; clear next)
       cases run; refine Nat.max_le.2 ⟨Nat.le_trans ?_ (Nat.le_max_left ..), Nat.zero_le _⟩
       simp only [packedTop, RawStmt.exprs, tallies_append, tallies, tally] at *; grind)
/-- **The wrapping rewrite of statements does not raise the level.** -/
theorem uncheck_level {n : Nat} (ss out : List RawStmt) (run : uncheckStmts ss = .ok out)
    (low : ∀ s ∈ ss, level C M (.stmt s) ≤ n) : ∀ u ∈ out, level C M (.stmt u) ≤ n := by
  simp only [← packed_level] at low ⊢; exact RaisedStatementCore.uncheck_deep packed_keeps ss out run low
open HoistCallTailDecreases (Lowers ValueCall) open TailLexLift (TailRequest boundsV2_iff_requests boundsV2_mono)
/-- **Every request of the call tail drops from the call**, for outputs that meet `Outputs`, if no value is called
through a name of `TryPushCodings.Written`. -/
theorem last_tail (base : Follows C t) (out : Outputs C R sc) (r : TailRequest C R sc f as i)
    (paid : ∀ h rest, ValueCall C sc f as h rest → ¬ TryPushCodings.Written f) :
    last C t i sc < last C t (.hoist (.call f as)) sc := by
  have low : refined C i sc < refined C (.hoist (.call f as)) sc :=
    boundsV2_iff_requests.mp (boundsV2_mono out.within (RefinedPotential.refined_tailBoundsV2 C)) _ _ _ _ r
  exact transfer base (base _ _ _ _ low) (Nat.le_of_lt low) (tail_level out.tally r paid)
end Tail
/-! ## All fields -/
section Fields
omit [FreshNames] in
/-- The requests of a call's arguments, and a late copy, below the statement. -/
private theorem prepares (base : Follows C t) (out : Outputs C R sc)
    (img : Image C (params sc) 2112 (called e as) (.call f bs)) :
    (∀ a ∈ bs, ∀ i, Requests C R a i → Below C t e as sc i) ∧
      ∀ T y x, Below C t e as sc (.stmt (.declMemory T y (some (.name x)))) := by
  refine ⟨fun a ha i r => ?_, fun T y x => ?_⟩
  · refine requested base out ⟨Nat.le_trans ?_ img.1, Nat.le_trans ?_ img.2⟩ r
    · have := ElabCallHeight.mem_height_le ha; simp only [ElabCallHeight.height]; omega
    · exact Nat.le_trans (tally_mem ha) (by simp only [tally]; omega)
  · refine falls base img (by rw [level_leaf rfl]; exact Nat.zero_le _) ?_
    have := unit_le_reserve (C := C) f bs.length; have := sixteen_le_unit (C := C)
    simp [potential, stmtCost, own, nested, charges, direct, ElabV3.statementCallExprs, RawStmt.exprs, weight, RankPotential.charge, hoistCost]
    omega
/-- **All comparisons of `StatementNamedCallGeneralOrder`** at the new component. -/
theorem named_comparisons (base : Follows C t) (out : Outputs C R sc) :
    StatementNamedCallGeneralOrder.Comparisons C R (last C t) f as sc Γ := by
  have ⟨discard, rest⟩ := named_last (Γ := Γ) (f := f) (as := as) base out
  refine ⟨discard, fun _ p _ _ i r => (rest _ p).1 i r, fun op a b k p _ _ mod i r => ?_,
    fun _ p _ => (prepares (e := .name f) base out (named_image p)).1,
    fun _ p _ _ _ => (prepares (e := .name f) base out (named_image p)).2, fun _ p _ _ q hq n => (rest _ p).2 q hq n _ _ _ _ _ _, fun _ p _ h _ q hq n => ?_⟩
  · cases r with
    | operand ha r => exact (prepares (e := .name f) base out (named_image p)).1 _ ha i r
    | generated g => cases g
  · subst h; exact (rest _ p).2 q hq n _ _ _ _ _ _
/-- **All comparisons of `StatementComputedCallGeneralOrder`** at a call of anything but a name, for
outputs of the knot at `last C t` that are in `R`, which is to meet `Outputs`. -/
theorem computed_comparisons (base : Follows C t) (out : Outputs C R sc)
    (keep : AnyHoistV2.WithinV2 C R (last C t)) (name : ∀ x, e ≠ .name x) :
    StatementComputedCallGeneralOrder.Comparisons C R (last C t) (.call e as) sc Γ := by
  have ⟨discard, rest⟩ := computed_last (Γ := Γ) (as := as) base out name
  have image {xs ys} (p : PreparedCall C sc Γ (.call e as) (.call (.name callValueName) xs)
      (.call (.name callValueName) ys)) := prepares base out ((computed_image name p).2 _ _ rfl rfl)
  refine ⟨fun _ _ p x hx i r _ _ _ _ _ => discard _ _ p x hx i r, fun _ _ p x hx i r _ _ _ _ _ => (image p).1 x hx i r,
    fun _ _ p T y x _ _ _ _ _ => (image p).2 T y x, fun _ _ p st memo P actual next nextMemo run => ?_⟩
  have outputs e sc st m o st' m' run := keep e sc o ⟨st, m, st', m', run⟩
  exact rest _ _ p _ (HoistCallTailDecreases.prepared_of_outputs outputs _ callValueName _ _ _ _ _ _ _ run)
    (HoistCallTailDecreases.prepared_length _ _ callValueName _ _ _ _ _ _ _ run) _ _ _ _ _ _
end Fields

/-! ## The other landed comparisons -/
section Builtins
omit [FreshNames]
open HoistBuiltinDecreases
private theorem count_built (h : f = "ecrecover" ∨ f = "erc7201") (n : Nat) : count f n = n + 1 := if_neg fun w =>
  PassCodings.coding_unwritten w (by rcases h with rfl | rfl <;> simp [CallCodings.coders])
private theorem atom_tally {x : RawExpr} (h : ElabCaptureProof.CaptureAtom x) : tally C M x = 0 := by
  rcases ElabCaptureProof.captureAtom_cases x h with ⟨n, rfl⟩ | ⟨n, rfl⟩ | ⟨b, rfl⟩ | ⟨x, rfl⟩ | ⟨bs, rfl⟩
  all_goals first | exact literal_tally _ | rfl | simp only [tally]
/-- **Neither a requested member nor a generated statement of a built-in is above its expression.** -/
private theorem member_level {a : RawExpr} (h : MemberRequest C e a) :
    tally C M a ≤ tally C M e := by
  cases h with
  | operand h => cases e <;> simp only [HoistBuiltinDecreases.operands, List.mem_cons, List.not_mem_nil, or_false, tally] at h ⊢ <;>
    first | grind | (have := tally_mem (C := C) (M := M) h; omega)
  | named f ns args => exact named_tally f ns args
  | ecrecover args =>
    have := count_le "abi.encode" args.length
    simp only [tally, count_built (.inl rfl)]; omega
private theorem generated_level (out : ∀ a b, R a b → tally C M b ≤ tally C M a) (g : Generated R e s) :
    level C M (.stmt s) ≤ 2 * tally C M e := by
  cases g with
  | power hx hy body hs =>
    have := atom_tally (C := C) (M := M) hx; have := atom_tally (C := C) (M := M) hy
    have lit := @literal_tally C M
    cases body; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> written
  | shortLeft _ _ _ h => have := out _ _ h; leaf
  | shortRight a b x _ => split <;> written
  | conditional h body hs =>
    have := out _ _ h
    cases body <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hs <;> (try rcases hs with rfl | rfl) <;> (try subst hs) <;> written
  | assign l h held =>
    have := out _ _ h;
    obtain rfl | h := held
    · leaf
    · have := atom_tally (C := C) (M := M) h; leaf
  | opAssign => leaf
  | array hs =>
    simp only [inlineArrayBody, List.mem_cons, List.mem_map] at hs
    obtain rfl | ⟨⟨a, i⟩, ha, rfl⟩ := hs
    · leaf
    · have := tally_mem (C := C) (M := M) (List.mem_zipIdx' ha |>.2 ▸ List.getElem_mem _); leaf
  | bytes _ hs =>
    simp only [bytesLiteralBody, List.mem_cons, List.mem_map] at hs
    obtain rfl | ⟨_, _, rfl⟩ := hs <;> leaf
  | hashBytes _ _ h => have := out _ _ h; leaf
  | recoverBytes _ h =>
    have := out _ _ h; have := count_le "abi.encode" (List.length ‹_›)
    rw [level_leaf rfl]; simp only [top, RawStmt.exprs, Option.toList, tallies, tally, count_built (.inl rfl)] at *; omega
  | hashWord => leaf
/-- `erc7201` pays for its slot expression, and `#bytesPrefix<n>` for its block. -/
private theorem early_level {a : RawExpr} (h : EarlyRequest e a) : tally C M a ≤ tally C M e := by
  cases h with
  | erc7201 a =>
    have : count "abi.encode" 1 ≤ 2 := count_le _ _
    have hash := written (.fixed (by decide : "keccak256" ∈ TryPushCodings.fixedNames)) 1
    have word := written (.primitive (.inr (.inl (by unfold castTy?; cases narrowTy? "uint256" <;> rfl))) :
      TryPushCodings.Written "uint256") 1
    simp only [erc7201Synth, tally, tallies, List.length_cons, List.length_nil, Nat.zero_add, count_built (.inr rfl), hash, word]; omega
  | prefixWord a w => simp only [tally, tallies, written (.type _ _)]; omega
private theorem early_generated_level (out : ∀ a b, R a b → tally C M b ≤ tally C M a) (g : EarlyGenerated R e s) :
    level C M (.stmt s) ≤ 2 * tally C M e := by
  cases g with
  | @prefixBytes _ a _ x _ h =>
    have := out _ _ h
    have : tally C M (HoistBytesPrefix.operand a) ≤ tally C M a := by
      unfold HoistBytesPrefix.operand; split
      · simp only [tally, tallies]; omega
      · exact Nat.le_refl _
    leaf
  | prefixStep _ _ _ hs =>
    have : count "uint8" 1 = 0 := written (.fixed (by decide)) 1
    simp only [HoistBytesPrefix.stmts, List.mem_cons, List.mem_map] at hs
    obtain rfl | ⟨_, _, rfl⟩ := hs
    · leaf
    · unfold HoistBytesPrefix.step; written
/-- **The bounds of the built-ins**, declared or not, for outputs that meet `Outputs` in every scope. -/
theorem last_builtins (base : Follows C t) (out : ∀ sc, Outputs C R sc) :
    BuiltinBoundsV2 (MemberRequest C) (Generated R) (last C t) ∧
      BuiltinBoundsV2 EarlyRequest (EarlyGenerated R) (last C t) := by
  have go {i sc e} (low : refined C i sc < refined C (.hoist e) sc) := fun lev =>
    transfer base (base _ _ _ _ low) (Nat.le_of_lt low) lev
  have b := RefinedPotential.refined_bounds C; have b' := RefinedPotential.refined_early C
  exact ⟨⟨fun sc _ _ h => go (b.request sc _ _ h) (Nat.mul_le_mul_left 2 (member_level h)),
      fun sc _ _ h => go (b.statement sc _ _ (RankClosed.generated_mono (out sc).within h)) (generated_level (out sc).tally h)⟩,
    ⟨fun sc _ _ h => go (b'.request sc _ _ h) (Nat.mul_le_mul_left 2 (early_level h)),
      fun sc _ _ h => go (b'.statement sc _ _ (by cases h <;> first | exact .prefixBytes _ ‹_› ((out sc).within _ _ ‹_›) | exact .prefixStep _ ‹_› (by assumption) ‹_›))
        (early_generated_level (out sc).tally h)⟩⟩
end Builtins

/-! ## Statements and dispatches -/
section Statements
omit [FreshNames]
open RefinedPotential
/-- **Every statement in a block drops from the statement around it**, the blocks of loops and of `try`
included, at any scope with the same functions. -/
theorem last_nested (base : Follows C t) (same : sc'.funs = sc.funs) {b : List RawStmt} {u : RawStmt}
    (hb : b ∈ s.blocks) (hu : u ∈ b) : last C t (.stmt u) sc' < last C t (.stmt s) sc := by
  have low : refined C (.stmt u) sc' < refined C (.stmt s) sc :=
    transfer_stmt (by cases s <;> first | rfl | cases hb)
      (by show stmtCost C sc' u < _; rw [stmtCost_scope sc sc' same]; exact stmtCost_child hb hu)
  refine transfer base (base _ _ _ _ low) (Nat.le_of_lt low) ?_
  rw [show params sc' = params sc by simp only [params, same]]
  exact (statement_level s).2 b hb u hu
/-- **`block`, `branch`, `unchecked`, `checked` and `message` of `StmtBounds`.** -/
theorem last_scopeBounds (base : Follows C t) : ScopeBounds (last C t) ∧ ∀ c m sc,
    last C t (.stmt (.revertMsg m)) {sc with top := false} < last C t (.stmt (.requireMsg c m)) sc :=
  have go {s u b} {sc sc' : ElabScope} (hb : b ∈ RawStmt.blocks s) (hu : u ∈ b) (same : sc'.funs = sc.funs) := last_nested base same hb hu
  ⟨⟨fun ss _ _ h => go (s := .block ss) (.head _) h rfl, fun c a b _ _ h =>
        h.elim (go (s := .ite c a b) (.head _) · rfl) (go (s := .ite c a b) (.tail _ (.head _)) · rfl),
      fun ss body sc run u hu => have low := (refined_scopeBounds C).1.unchecked ss body sc run u hu
        transfer base (base _ _ _ _ low) (Nat.le_of_lt low)
          (uncheck_level ss body run (fun s hs => (statement_level (.unchecked ss)).2 ss (.head _) s hs) u hu), fun o ss _ _ _ h => go (s := .checked o ss) (.head _) h rfl⟩,
    fun c m sc => have low := (refined_scopeBounds C).2.2 c m sc
      transfer base (base _ _ _ _ low) (Nat.le_of_lt low) (by rw [level_leaf rfl]; exact Nat.zero_le _)⟩
private theorem own_level (m : e ∈ ElabV3.statementCallExprs s) : 2 * tally C M e ≤ level C M (.stmt s) := by
  unfold ElabV3.statementCallExprs at m; split at m
  · rcases List.mem_cons.1 m with rfl | m
    · leaf; exact Nat.le_succ _
    · exact (statement_level _).1 _ m
  · exact (statement_level _).1 _ m
/-- **The own expressions of a statement**, where a direct one is charged its whole hoist, **and the `.callRet` of a
declared function** other than `#callValue` that the statement calls directly. -/
theorem last_descent (base : Follows C t) (m : e ∈ ElabV3.statementCallExprs s) :
    ((direct s = true → RankPotential.charge C sc true e = hoistCost C e) → last C t (.hoist e) sc < last C t (.stmt s) sc) ∧
    ∀ f as res w u c rn sf, e = .call f as → f ≠ callValueName → sc.funs.any (·.1 == f) = true → direct s = true →
      last C t (.callRet f as res w u c rn sf) sc < last C t (.stmt s) sc := by
  have go {i} (low : refined C i sc < refined C (.stmt s) sc) := transfer base (base _ _ _ _ low) (Nat.le_of_lt low)
  exact ⟨fun whole => go (refined_descent m whole) (own_level m), fun f as res w u c rn sf eq other known dir => by
    subst eq; exact go (refined_callStatement f as res w u c rn sf other known dir m) (own_level m)⟩
end Statements
/-- **The dispatches of a declared `#callValue`**, whatever its callee. -/
theorem last_callValueBounds (base : Follows C t) (h : RawExpr) (rest : List RawExpr)
    (res : Option (Var × PrimTy)) (w : Nat) (rn sf : Bool) (declared : sc.funs.all (·.1 != callValueName) = false) :
    CallArm.CallValueBounds C (last C t) sc h rest res w rn
      (last C t (.callRet callValueName (h :: rest) res w false false rn sf) sc) := by
  have B := RaisedDeclaredCallValue.refined_bounds (C := C) declared h rest res w rn sf
  have go {i} (low : refined C i sc < refined C (.callRet callValueName (h :: rest) res w false false rn sf) sc) :=
    transfer base (base _ _ _ _ low) (Nat.le_of_lt low)
  have own {a} (ha : a ∈ h :: rest) := tally_mem (C := C) (M := params sc) ha
  have operand {a} (o : CallArm.Operand (h :: rest) a) : tally C (params sc) a ≤ tallies C (params sc) (h :: rest) :=
    o.elim own fun ⟨_, e⟩ => e ▸ Nat.zero_le _
  have most : 2 * (rest.length + 2 + tallies C (params sc) (h :: rest)) =
      level C (params sc) (.callRet callValueName (h :: rest) res w false false rn sf) := by
    simp only [level, tally, count_self, List.length_cons]
  have head := own (.head _)
  refine ⟨fun g eq => go (B.named g eq) ?_, fun ty y => go (B.callee ty y) ?_, fun k => go (B.captured k)
    (candidate_level _ h rest rest (Nat.le_refl _) (Nat.le_refl _) _ _ _ _ _ _ _), fun r r' g s eq o x =>
    go (B.member r r' g s eq o x) ?_, fun e s c => go (B.capture e s c) ?_, fun e T y => go (B.destination e T y) ?_,
    fun e tag dst as cands fail o ns l len fs hf => go (B.memoryChain e tag dst as cands fail o ns l len fs hf) ?_⟩ <;>
    rw [← most]
  · have := count_le g rest.length; simp only [level, tally, tallies]; omega
  · leaf
  · subst eq
    have : tally C (params sc) r' ≤ tally C (params sc) r := o.elim (· ▸ Nat.le_refl _) (· ▸ Nat.zero_le _)
    simp only [tally, tallies] at *
    cases x <;> simp [level, RawStmt.flatMapDeep_eq, top, RawStmt.blocks, RawStmt.exprs, tally, tallies] <;> omega
  · obtain ⟨a, T, y, ho, rfl | rfl | rfl⟩ := c <;> (have := operand ho; leaf)
  · leaf
  · have := operand o
    refine chain_level dst (Nat.le_zero.mp (tallies_le.2 fun a ha => ?_)) (by omega) (by omega) ?_ cands
    · obtain ⟨_, rfl⟩ := ns a ha; exact Nat.zero_le _
    · rw [fail_level hf]; exact Nat.zero_le _

/-! ## What the component does not reach -/
section Residual
omit [FreshNames]
open TailLexLift (TailRequest) open PassCostTrailing (test element wrapped zero)
/-- **Three other statements rise, at every base** (`PassCostTrailing` has how production reaches them):
`if (x[y] == b)` to the hoist of `uint8(#bytesIndex(x, y, 32))`, and `revert(arr[u + v])` and `require(y == 0, arr[u + v])` in `unchecked` to the holder of the wrapped reason. -/
theorem others_rise (base : Follows C t) (x : String) :
    last C t (.stmt test) sc < last C t (.hoist (byteAt (.name "y"))) sc ∧
    (∀ w, w = RawStmt.revertReason ∨ w = RawStmt.revertRaw →
      last C t (.stmt (w element)) sc < last C t (.stmt (holder "bytes" x wrapped)) sc) ∧
    last C t (.stmt (.requireReason zero element)) sc < last C t (.stmt (holder "string" x wrapped)) sc := by
  have ⟨a, b, c⟩ := PassCostTrailing.refined_rises (C := C) (sc := sc) x
  have go {i j} (low : refined C i sc < refined C j sc) (free : level C (params sc) i = 0) := transfer base
    (base _ _ _ _ low) (Nat.le_of_lt low) (free ▸ Nat.zero_le _)
  have none {s} (h : s = test ∨ s = .revertReason element ∨ s = .revertRaw element ∨ s = .requireReason zero element) :
      level C (params sc) (.stmt s) = 0 := by
    rcases h with rfl | rfl | rfl | rfl <;> simp [level, RawStmt.flatMapDeep_eq, top, RawStmt.blocks, RawStmt.exprs, tally,
      tallies, test, element, zero, byteTest]
  exact ⟨go a (none (by simp)), fun w h => go (b w h) (none (by rcases h with rfl | rfl <;> simp)), go c (none (by simp))⟩
/-- **So does a chain of tests below a call without arguments** through a name of `Written`, at every base, where a
function with another name is in scope. That production asks for such a chain is evaluated in `EntryTailDispatch`, at
`bool8()` with a function that returns memory; it is not proved. -/
theorem dispatch_rises {g : String} (v : HoistCallTailDecreases.ValueCall C sc f [] (.name f) [])
    (w : TryPushCodings.Written f) (hg : ¬ TryPushCodings.Written g) (known : sc.funs.any (·.1 == g) = true)
    (room : 0 < C.funs.length) (dst : String) (k : Nat) : ∃ i, TailRequest C R sc f [] i ∧
      ∀ t, Follows C t → last C t (.hoist (.call f [])) sc < last C t i sc := by
  refine ⟨_, .dispatchTree dst (ys := []) (cands := [(g, k)]) v (.inl rfl) rfl room (by simpa using known), fun t base => ?_⟩
  generalize hi : Call.stmt _ = i
  have high : 1 ≤ level C (params sc) i := by
    subst hi; simp only [CallArm.memoryChain, List.foldr_cons, List.map_nil]
    refine Nat.le_trans ?_ ((statement_level (C := C) (M := params sc) (.ite _ _ _)).2 _ (.head _) _ (.head _))
    rw [level_leaf rfl]
    simp only [top, RawStmt.exprs, tallies, tally, show count g ([] : List RawExpr).length = 1 from if_neg hg]; omega
  have low : t (.hoist (.call f [])) sc < charge C t 1 (refined C i sc) := base _ (.hoist (tower _)) sc { funs := [] } (by
    have := refined_le (C := C) (.hoist (.call f [])) sc
    have := hoistCost_le (C := C) (.call f [])
    have fit := reserve (C := C) (g := 3 * unit C + 28) f 0 (by rw [written w]; exact Nat.le_refl _)
    have := Nat.mul_le_mul_left (3 * unit C + 28) (show cost f ≤ 2112 * (refined C i sc + 18) by omega)
    rw [tower_high]; simp only [grown, potential, call_weight, weights, List.length_nil, Nat.add_zero] at *; omega)
  have := charge_mono base high (Nat.le_refl (refined C i sc))
  simp only [last, show level C (params sc) (.hoist (.call f [])) = 0 by simp [level, tally, tallies, written w], charge] at *
  omega
end Residual

/-- info: 'Solidity.ElabKnotLaws.RankClosed.CallTrailing.charges_rewriting' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms charges_rewriting
/-- info: 'Solidity.ElabKnotLaws.RankClosed.CallTrailing.charges_rewritten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms charges_rewritten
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
/-- info: 'Solidity.ElabKnotLaws.RankClosed.CallTrailing.last_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms last_tail
/-- info: 'Solidity.ElabKnotLaws.RankClosed.CallTrailing.named_comparisons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms named_comparisons
/-- info: 'Solidity.ElabKnotLaws.RankClosed.CallTrailing.computed_comparisons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms computed_comparisons
/-- info: 'Solidity.ElabKnotLaws.RankClosed.CallTrailing.last_builtins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms last_builtins
/-- info: 'Solidity.ElabKnotLaws.RankClosed.CallTrailing.last_scopeBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms last_scopeBounds
/-- info: 'Solidity.ElabKnotLaws.RankClosed.CallTrailing.last_descent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms last_descent
/-- info: 'Solidity.ElabKnotLaws.RankClosed.CallTrailing.last_callValueBounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms last_callValueBounds
/-- info: 'Solidity.ElabKnotLaws.RankClosed.CallTrailing.others_rise' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms others_rise
/-- info: 'Solidity.ElabKnotLaws.RankClosed.CallTrailing.dispatch_rises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms dispatch_rises
end Solidity.ElabKnotLaws.RankClosed.CallTrailing
