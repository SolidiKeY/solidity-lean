import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementAssignGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementOpAssignGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementUncheckedPushGeneralOrder

/-!
# Assignment, update and initialization comparisons at the raised rank

`declInit`, `assign`, `opAssignOther` and, in an unchecked scope, `pushOpAssign` and `pushIncDec` give
fields of `StatementCasesV2.StatementFamilies` where every `Site` of the statement falls (`Falling`):
the requests that the general-order theorems compare.

* `site_le`: at a scheme that `Meets` the premises, no site costs more than its statement. The call
  that the statement holds pays for the head of a `.callRet` left on the right.
* `raised_meets`, `raised_falling`: `raised K r u` meets them for `Charged` `u`, and `charged_callable`
  has the charges at `Callable`. The rank is `pair (pair leading payment) q`.
* `site_transfer`: no site has a root, so the bounds hold at all components that `Agrees` allows.

Open hypotheses: `WithinV2`; that the output relation `Keeps` both charges; the entry inequality for
names outside `K` (`Entry`); and `last`: `q` drops where both components tie, which `Falling` needs by
`rel_nested`. **The entry inequality for both components holds at no name** (`entry_none`), so at the
charges of `charged` that input says that no result of a name outside `K` is requested. `Left` allows
such requests, also at the names that the passes write, which are never in `K`: `cast_rises` is
`uint8 x = uint8(y);`, a call that the hoister hoists whole. So the input needs at least a general-order theorem
that keeps the hoister's test. `push_power_rises`: `b.push() **= r;`, excluded in `raised_falling`, rises
as in `LoopPayment.push_power_raises`. Nothing here proves `Solidity.Goals.elabKernelTotal`.
-/
namespace Solidity.ElabKnotLaws.RankClosed.RaisedStatementWrites
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.CallDispatchConditional CallArm DispatchReserve
open ElabAgree.StmtDecreases (Prepared Passed Pushes Left Reaches Rewrites isCall stepOp CallBelow)
open HoistCallTailDecreases (Requests Output)
open LoopCodings (most peak peak_le)
open ElabLoopMeasure (stmtCount)
open TryPushCodings (Written)
open OutputCodings (count callWeights)
open LoopPayment (hoistWeights)
open SlicePayment (withCalls sliced)
open StatementLexLift (pair rel_iff stays_nat_iff)
open AnyHoistV2 (WithinV2)
open StmtArmConditional (StmtSelectedDecreasesAt)
/-! ## The use of `roots` -/
/-- The statements for which `roots`, or a version of it that also charges self calls, may list a
call: `try`, a value send, and a call statement other than `b.push(…)`. -/
def loud : RawStmt → List Unit
  | .call (.field _ "push") _ => []
  | .call .. | .tryCall .. | .send .. => [()]
  | _ => []
/-- No statement in `s`, at any depth, is one of those. -/
def Quiet (s : RawStmt) : Prop := s.flatMapDeep loud = []
/-- A `.hoist`, a `.callRet` or a quiet statement. -/
def Plain : Call → Prop
  | .stmt s => Quiet s
  | _ => True
theorem quiet_iff {s : RawStmt} : Quiet s ↔ loud s = [] ∧ ∀ b ∈ s.blocks, ∀ t ∈ b, Quiet t := by
  rw [Quiet, RawStmt.flatMapDeep_eq]
  simp only [List.append_eq_nil_iff, List.flatMap_eq_nil_iff, Quiet]
/-- **A quiet statement has no root.** -/
theorem quiet_roots {s : RawStmt} (h : Quiet s) : s.flatMapDeep roots = [] := by
  generalize hn : CalleeKernel.stmtWeight s = k
  induction k using Nat.strongRecOn generalizing s with
  | ind k ih =>
    obtain ⟨own, blocks⟩ := quiet_iff.mp h
    rw [RawStmt.flatMapDeep_eq]
    simp only [List.append_eq_nil_iff, List.flatMap_eq_nil_iff]
    refine ⟨?_, fun b hb t ht => ih _ ?_ (blocks b hb t ht) rfl⟩
    · unfold loud at own
      split at own <;> try cases own
      · rename_i e as; cases e <;> simp [roots, builtinMember]
      · unfold roots; split <;> simp_all
    · have := (mem_le ht).2.2; have := (block_le hb).2.2; omega
/-- **The value of a quiet statement**: its expressions and its source loops. -/
theorem value_quiet {S : ElabScope → Scheme} {s : RawStmt} (h : Quiet s) (sc : ElabScope) :
    value S (.stmt s) sc = peak (exprPotential (S sc).w) s + (S sc).unit * stmtCount s := by
  rw [value, Scheme.weight, quiet_roots h, most, Nat.max_zero]
/-- `V` is `value S` at every `Plain` call, so at each `.hoist` and `.callRet`. -/
def Agrees (S : ElabScope → Scheme) (V : Call → ElabScope → Nat) := ∀ i sc, Plain i → V i sc = value S i sc
variable {C : Contract} {Rel : RawExpr → RawExpr → Prop} {K : String → Prop}
  {S : ElabScope → Scheme} {sc : ElabScope} {s : RawStmt} {i : Call}
local macro "still" : tactic => `(tactic| repeat' first
  | exact rfl | exact trivial | apply And.intro
  | (refine quiet_iff.mpr ⟨rfl, ?_⟩
     simp only [RawStmt.blocks, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]))
/-- What hoisting an expression requests is a hoist or a quiet statement. -/
theorem requests_quiet {e : RawExpr} (h : Requests C Rel e i) :
    (∃ a, i = .hoist a) ∨ ∃ t, i = .stmt t ∧ Quiet t := by
  induction h with
  | call | named => exact .inl ⟨_, rfl⟩
  | operand _ _ ih => exact ih
  | generated g =>
    refine .inr ⟨_, rfl, ?_⟩
    cases g <;> try still
    all_goals
      rename_i hs
      simp only [HoistCallTailDecreases.powerBlock, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> still
private theorem chain_quiet (tag : RawExpr) (dst : String) (as : List RawExpr) {fail : RawStmt}
    (h : Quiet fail) (cands : List (String × Nat)) : Quiet (CallArm.memoryChain tag dst as fail cands) := by
  induction cands with
  | nil => exact h
  | cons c cs ih =>
    refine quiet_iff.mpr ⟨rfl, List.forall_mem_cons.mpr ⟨List.forall_mem_cons.mpr ⟨by still, nofun⟩, ?_⟩⟩
    exact List.forall_mem_cons.mpr ⟨List.forall_mem_cons.mpr ⟨ih, nofun⟩, nofun⟩
private theorem requests_plain {e : RawExpr} (h : Requests C Rel e i) : Plain i := by
  rcases requests_quiet h with ⟨_, rfl⟩ | ⟨_, rfl, quiet⟩ <;> first | trivial | exact quiet
private theorem reaches_plain {r : RawExpr} (h : Reaches C Rel r i) : Plain i := by
  rcases h with h | ⟨_, _, _, ⟨_, _, h⟩ | ⟨_, _, _, rfl⟩⟩ <;> try exact requests_plain h
  change Quiet _; still
private theorem pushes_quiet {op b r t} (h : Pushes op b r t) : Quiet t := by cases h <;> still
/-! ## The charges -/
/-- `K` holds no name that the passes write, `u` is zero at those and `r` bounds it. -/
structure Charged (K : String → Prop) (r : Nat) (u : ElabScope → String → Nat) : Prop where
  outside : ∀ f, Written f → ¬ K f
  written : ∀ sc f, Written f → u sc f = 0
  low : ∀ sc f, u sc f ≤ r
/-- **The charges of the raised rank**: the reserves are 1 and 3. `Callable` is such a `K`. -/
theorem charged (out : ∀ f, Written f → ¬ K f) :
    Charged K 1 LeadingCount.lead ∧ Charged K 3 fun _ => sliced hoistWeights.call :=
  ⟨⟨out, fun _ _ h => LeadingCount.lead_other (PassCodings.coding_unwritten h),
    fun _ f => (charges_low f).1⟩, ⟨out, fun _ f h => (Classical.em (f = bytesLitName)).elim
      (fun eq => eq ▸ LoopPaymentCharges.charges_sliced.literal) (PassPaymentCharges.sliced_free.free f h),
    fun sc f => (charges_low (sc := sc) f).2⟩⟩
theorem charged_callable : Charged Callable 1 LeadingCount.lead ∧
    Charged Callable 3 fun _ => sliced hoistWeights.call := charged callable_written
/-- **At these charges no name meets the entry inequality at both components.** -/
theorem entry_none (f : String) : ¬ (1 ≤ LeadingCount.lead sc f ∧ 3 ≤ sliced hoistWeights.call f) := by
  intro ⟨one, three⟩
  have : f = "#slice" ∨ f = "#sliceCopy" := Decidable.byContradiction fun _ => by simp_all [sliced, hoistWeights]
  rcases this with rfl | rfl <;> rw [LeadingCount.lead_other (by decide)] at one <;> omega
variable {r : Nat} {u v : ElabScope → String → Nat}
theorem Charged.free (h : Charged K r u) (sc : ElabScope) (f : String) (w : Written f) :
    charge K r (u sc) f = 0 := (if_neg (h.outside f w)).trans (h.written sc f w)
/-- **The order of the rank**: no component rises where those before it tie, and `q` drops at last. -/
theorem rel_nested {A B q : Call → ElabScope → Nat} {j : Call} :
    WellFoundedRelation.rel (pair (pair A B) q i sc) (pair (pair A B) q j sc) ↔
      A i sc ≤ A j sc ∧ (A i sc = A j sc → B i sc ≤ B j sc ∧ (B i sc = B j sc → q i sc < q j sc)) := by
  rw [rel_iff, StatementLexLift.Falls, rel_iff]
  simp only [StatementLexLift.Falls, pair, Prod.mk.injEq]
  change (A i sc < A j sc ∨ A i sc = A j sc ∧ B i sc < B j sc) ∨
    (A i sc = A j sc ∧ B i sc = B j sc) ∧ q i sc < q j sc ↔ _
  omega
variable [FreshNames]
/-! ## The sites -/
/-- **The requests that the five statement forms are compared at**, under the premises of the
general-order theorems. In `assignCalled`, `i` is any request of `CallBelow`. -/
inductive Site (C : Contract) (Rel : RawExpr → RawExpr → Prop) (sc : ElabScope) : RawStmt → Call → Prop
  | declLow {Γ T x r r' i} : Prepared C sc Γ (.decl T x (some r)) (.decl T x (some r')) →
      Reaches C Rel r' i → Site C Rel sc (.decl T x (some r)) i
  | declCalled {Γ T x r r' f as} (res w) :
      Prepared C sc Γ (.decl T x (some r)) (.decl T x (some r')) → Left Rel r' (.call f as) →
      Site C Rel sc (.decl T x (some r)) (.callRet f as res w false false true false)
  | assignLow {Γ l r l' r' i} : Prepared C sc Γ (.assign l r) (.assign l' r') →
      Requests C Rel l' i ∨ Reaches C Rel r' i → Site C Rel sc (.assign l r) i
  | assignCalled {Γ l r l' r' f as i} : Prepared C sc Γ (.assign l r) (.assign l' r') →
      Left Rel r' (.call f as) → (∀ P, CallBelow C sc f as P → P i) → Site C Rel sc (.assign l r) i
  | operand {Γ op l r l' r' i} : op.hasCompoundAssign = false →
      Prepared C sc Γ (.opAssign op l r) (.opAssign op l' r') →
      Requests C Rel l' i ∨ Requests C Rel r' i → Site C Rel sc (.opAssign op l r) i
  | rewritten {Γ Γ' op l r l' r' l₂ r₂ e} : op.hasCompoundAssign = false → Rewrites op = true →
      Prepared C sc Γ (.opAssign op l r) (.opAssign op l' r') → Rel l' l₂ → Output Rel r' r₂ →
      narrowWrapNode C sc.unchecked Γ' (.binop op l₂ r₂) = .ok e → isCall e = true →
      Site C Rel sc (.opAssign op l r) (.stmt (.assign l₂ e))
  | push {Γ op b r b' r' t} : sc.unchecked = true →
      Passed C sc Γ (.pushOpAssign op b r) (.pushOpAssign op b' r') → Pushes op b' r' t →
      Site C Rel sc (.pushOpAssign op b r) (.stmt t)
  | step {Γ op b b' t} : sc.unchecked = true →
      Passed C sc Γ (.pushIncDec op b) (.pushIncDec op b') → Pushes (stepOp op) b' (.num 1) t →
      Site C Rel sc (.pushIncDec op b) (.stmt t)
/-- **The entry inequality**, a named input: where the result of a call of `f` outside `K` is requested,
the call costs in an expression at least its head. -/
def Entry (C : Contract) (Rel : RawExpr → RawExpr → Prop) (K : String → Prop)
    (S : ElabScope → Scheme) (sc : ElabScope) (s : RawStmt) : Prop :=
  ∀ f as res w t c rn sf, Site C Rel sc s (.callRet f as res w t c rn sf) → ¬ K f →
    (S sc).head f ≤ (S sc).w.call f
/-- **Both ends of every site are `Plain`**, so none has a root. -/
theorem site_plain (h : Site C Rel sc s i) : Plain i ∧ Quiet s := by
  cases h with
  | declLow _ h => exact ⟨reaches_plain h, by still⟩
  | assignLow _ h => exact ⟨h.elim requests_plain reaches_plain, by still⟩
  | operand _ _ h => exact ⟨h.elim requests_plain requests_plain, by still⟩
  | declCalled => exact ⟨trivial, by still⟩
  | rewritten => exact ⟨by change Quiet _; still, by still⟩
  | push _ _ h | step _ _ h => exact ⟨pushes_quiet h, by still⟩
  | assignCalled _ _ h =>
    refine ⟨h Plain ⟨fun _ _ => trivial, fun _ _ _ T y e s _ hs => ?_,
      fun _ _ _ tag dst fail ys cands _ _ _ _ hf => ?_⟩, by still⟩
    all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at *
    · rcases hs with rfl | rfl | rfl | rfl <;> (change Quiet _; still)
    · exact chain_quiet _ _ _ (by rcases hf with rfl | rfl <;> still) _
/-- **Transfer to any `V` that agrees with `value S`**: a comparison at a site is the same for both. -/
theorem site_transfer {V} (a : Agrees S V) (h : Site C Rel sc s i) :
    V i sc = value S i sc ∧ V (.stmt s) sc = value S (.stmt s) sc :=
  ⟨a _ _ (site_plain h).1, a (.stmt s) _ (site_plain h).2⟩
/-! ## The comparisons at any scheme that meets the premises -/
/-- The output relation keeps the charge of expressions: a named input. -/
def Keeps (Rel : RawExpr → RawExpr → Prop) (S : ElabScope → Scheme) : Prop :=
  ∀ sc e a, Rel e a → exprPotential (S sc).w a ≤ exprPotential (S sc).w e
/-- **What the comparisons use of a scheme**, `keep` being the fact about the output relation. -/
structure Meets (C : Contract) (Rel : RawExpr → RawExpr → Prop) (K : String → Prop)
    (S : ElabScope → Scheme) : Prop where
  pays : ∀ sc f, Pays (S sc) sc f
  enter : ∀ sc f, K f → (S sc).head f ≤ (S sc).w.call f
  written : ∀ sc f, Written f → (S sc).w.call f = 0
  free : ∀ sc, (S sc).w.unary = 0 ∧ (S sc).w.ternary = 0
  keep : Keeps Rel S
  passed : ∀ sc Γ s s', Passed C sc Γ s s' →
    peak (exprPotential (S sc).w) s' ≤ peak (exprPotential (S sc).w) s
  prepared : ∀ sc Γ s s', Prepared C sc Γ s s' →
    peak (exprPotential (S sc).w) s' ≤ peak (exprPotential (S sc).w) s
  narrow : ∀ sc Γ op l r e, op ≠ .pow → narrowWrapNode C sc.unchecked Γ (.binop op l r) = .ok e →
    exprPotential (S sc).w e ≤ max (exprPotential (S sc).w l) (exprPotential (S sc).w r)
  request : ∀ sc e i, Requests C Rel e i → value S i sc ≤ exprPotential (S sc).w e

local notation "cost" e:max => exprPotential (Scheme.w (S sc)) e
section Comparisons
variable (M : Meets C Rel K S) {n : Nat}
include M
omit [FreshNames] M in
private theorem own {e : RawExpr} {s' : RawStmt}
    (low : peak (exprPotential (S sc).w) s' ≤ peak (exprPotential (S sc).w) s) (he : e ∈ s'.exprs) :
    cost e ≤ value S (.stmt s) sc :=
  Nat.le_trans ((peak_le.mp low).1 e he) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_right _ _))
omit [FreshNames] M in
private theorem flat {t : RawStmt} (quiet : Quiet t) (count : stmtCount t = 0) (blocks : t.blocks = [])
    (all : ∀ e ∈ t.exprs, cost e ≤ n) : value S (.stmt t) sc ≤ n := by
  rw [value_quiet quiet, count, Nat.mul_zero, Nat.add_zero]
  exact peak_le.mpr ⟨all, by rw [blocks]; exact nofun⟩
private theorem name_le (x : String) : cost (.name x) ≤ n :=
  Nat.le_trans (Nat.le_of_eq (M.pays sc x).light.atom) (Nat.zero_le _)
private theorem output_le {a b : RawExpr} (h : Output Rel a b) : cost b ≤ cost a := by
  rcases h with ⟨x, rfl⟩ | h <;> first | exact name_le M x | exact M.keep sc _ _ h
private theorem reaches_le {r : RawExpr} (h : Reaches C Rel r i) : value S i sc ≤ cost r := by
  rcases h with h | ⟨f, args, rfl, ⟨a, ha, h⟩ | ⟨T, y, x, rfl⟩⟩
  · exact M.request sc _ _ h
  · exact Nat.le_trans (M.request sc _ _ h) (Nat.le_trans (argument_le _ ha) (Nat.le_add_left _ _))
  · exact flat (by still) rfl rfl (List.forall_mem_cons.mpr ⟨name_le M x, nofun⟩)
/-- **What a call left on the right costs**: the statement holds a call of the same name. -/
private theorem left_le {r : RawExpr} {f : String} {as : List RawExpr} (h : Left Rel r (.call f as)) :
    (S sc).w.call f + exprPotentials (S sc).w as ≤ cost r := by
  rcases h with ⟨_, h⟩ | ⟨⟨⟩⟩ | ⟨g, args, _, rfl, ⟨⟩, prep, _⟩
  · exact M.keep sc _ _ h
  · refine Nat.add_le_add_left (potentials_le _ _ _ fun b hb => ?_) _
    rcases prep b hb with hb | ⟨a, ha, h⟩
    · exact argument_le _ hb
    · exact Nat.le_trans (output_le M h) (argument_le _ ha)
/-- **Every request of binding the result of `f(as)`**, if the call costs at least its head. -/
theorem called_le {f : String} {as : List RawExpr} (enter : (S sc).head f ≤ (S sc).w.call f)
    (parent : (S sc).w.call f + exprPotentials (S sc).w as ≤ n) :
    CallBelow C sc f as fun i => value S i sc ≤ n := by
  have L := (M.pays sc f).light
  have operand {h : RawExpr} {rest : List RawExpr} (c : HoistCallTailDecreases.Callee sc f as h rest)
      {e : RawExpr} (he : e = h ∨ e ∈ rest ∨ ∃ z, e = .name z) : cost e ≤ n := by
    have : CallArm.Operand as e := by
      rcases c with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rcases he with rfl | he | he <;> simp_all [CallArm.Operand]
    exact this.elim (fun he => by have := argument_le (S sc).w he; omega) fun ⟨z, eq⟩ => eq ▸ name_le M z
  refine ⟨fun res w => by simp only [value]; omega, fun h rest c T y e s he hs => ?_,
    fun h rest c tag dst fail ys cands ht _ _ known hf => ?_⟩
  · have := operand c he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> exact flat (by still) rfl rfl (by simp [RawStmt.exprs, this])
  · refine memoryChain_le L (operand c ht) (fun a ha => ?_)
      (fun g hg => by have := (M.pays sc f).call g hg; omega) known (by simpa [panicRevert] using hf)
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp ha; exact ⟨y, rfl⟩
/-- **The statements that a wrapped push writes.** `0 ** r` costs what the scheme charges `**`. -/
theorem pushes_le {op : BinOp} {b r : RawExpr} {t : RawStmt} (h : Pushes op b r t)
    (power : op = .pow → (S sc).w.binary .pow = 0) (hb : cost b ≤ n)
    (hr : cost r ≤ n) : value S (.stmt t) sc ≤ n := by
  have L := (M.pays sc "").light
  have binary : (S sc).w.binary op = 0 :=
    (Classical.em (op = .pow)).elim (fun eq => eq ▸ power eq) (L.binary op)
  have arg {v : RawExpr} (h : StmtDecreases.Operand r v) : cost v ≤ n := by
    rcases h with ⟨q, m, rfl⟩ | ⟨y, rfl⟩
    · simp only [exprPotential, exprPotentials, M.written sc _ (.type q m)]; omega
    · exact name_le M y
  cases h with
  | capture => exact flat (by still) rfl rfl (List.forall_mem_cons.mpr ⟨hr, nofun⟩)
  | push v =>
    refine flat (by still) rfl rfl (List.forall_mem_cons.mpr
      ⟨by simpa only [exprPotential, (M.free sc).1, Nat.zero_add] using hb, List.forall_mem_cons.mpr ⟨?_, nofun⟩⟩)
    cases v with
    | same h => exact arg h
    | num | neg => simp only [exprPotential, L.atom, (M.free sc).1]; omega
    | other => simp only [exprPotential, binary, L.atom]; omega
    | zero h | signed _ h | unsigned _ h =>
      have := arg h
      simp only [exprPotential, L.atom, M.free, L.binary .mul nofun, L.binary .eqB nofun,
        L.binary .add nofun, L.binary .sub nofun]; omega
/-- **No site costs more than its statement**, given the entry inequality at the calls left there.
Only `b.push() **= r;` needs `**` to be free. -/
theorem site_le (entry : Entry C Rel K S sc s)
    (power : ∀ b r, s = .pushOpAssign .pow b r → (S sc).w.binary .pow = 0) (h : Site C Rel sc s i) :
    value S i sc ≤ value S (.stmt s) sc := by
  have enter {f as res w t c rn sf} (h : Site C Rel sc s (.callRet f as res w t c rn sf)) :
      (S sc).head f ≤ (S sc).w.call f :=
    (Classical.em (K f)).elim (M.enter sc f) (entry f as res w t c rn sf h)
  cases h with
  | declLow prep h => exact Nat.le_trans (reaches_le M h) (own (M.prepared _ _ _ _ prep) (.head _))
  | declCalled res w prep left =>
    exact (called_le M (enter (.declCalled res w prep left)) (Nat.le_trans (left_le M left)
      (own (M.prepared _ _ _ _ prep) (.head _)))).result res w
  | assignLow prep h =>
    exact h.elim (fun h => Nat.le_trans (M.request _ _ _ h) (own (M.prepared _ _ _ _ prep) (.head _)))
      fun h => Nat.le_trans (reaches_le M h) (own (M.prepared _ _ _ _ prep) (.tail _ (.head _)))
  | assignCalled prep left h =>
    exact h _ (called_le M (enter (.assignCalled prep left fun _ c => c.result none 0)) (Nat.le_trans (left_le M left)
      (own (M.prepared _ _ _ _ prep) (.tail _ (.head _)))))
  | operand _ prep h =>
    exact h.elim (fun h => Nat.le_trans (M.request _ _ _ h) (own (M.prepared _ _ _ _ prep) (.head _)))
      fun h => Nat.le_trans (M.request _ _ _ h) (own (M.prepared _ _ _ _ prep) (.tail _ (.head _)))
  | rewritten _ rewrites prep hl hr run _ =>
    have own {e} := own (e := e) (M.prepared sc _ _ _ prep)
    have left := Nat.le_trans (M.keep sc _ _ hl) (own (.head _))
    have right := Nat.le_trans (output_le M (sc := sc) hr) (own (.tail _ (.head _)))
    have node := M.narrow _ _ _ _ _ _ (fun eq => by subst eq; cases rewrites) run
    exact flat (by still) rfl rfl (List.forall_mem_cons.mpr ⟨left,
      List.forall_mem_cons.mpr ⟨Nat.le_trans node (Nat.max_le.mpr ⟨left, right⟩), nofun⟩⟩)
  | push _ prep h =>
    exact pushes_le M h (fun eq => power _ _ (by rw [eq])) (own (M.passed _ _ _ _ prep) (.head _))
      (own (M.passed _ _ _ _ prep) (.tail _ (.head _)))
  | @step _ op _ _ _ _ prep h =>
    refine pushes_le M h (fun eq => by cases op <;> cases eq) (own (M.passed _ _ _ _ prep) (.head _)) ?_
    rw [exprPotential, (M.pays sc "").light.atom]; exact Nat.zero_le _
end Comparisons
/-! ## The raised scheme meets the premises -/
open ElabNarrowBounds (Obs obs_pure obs_any) in
private theorem narrow_count {c : String → Nat} (free : ∀ f, Written f → c f = 0) (unc : Bool)
    (Γ : ECtx) (e : RawExpr) : Obs (narrowWrapNode C unc Γ e) (count c · ≤ count c e) := by
  have type (p n) : c (tyName p n) = 0 := free _ (.type p n)
  have word : c "uint" = 0 ∧ c "int" = 0 := ⟨free _ (.fixed (by decide)), free _ (.fixed (by decide))⟩
  unfold narrowWrapNode; dsimp only
  repeat' first
    | cases ‹RawExpr.binop _ _ _ = .binop .shl _ _›
    | with_reducible exact obs_pure (Nat.le_refl _)
    | (with_reducible refine obs_pure ?_
       (repeat' split) <;> simp only [count, exprPotential, exprPotentials, callWeights, type, word] <;> omega; done)
    | (intro _ run; cases run; done)
    | rw [pure_bind]
    | with_reducible refine iteInduction (motive := (Obs · _)) (fun _ => ?_) fun _ => ?_
    | with_reducible refine obs_any fun _ => ?_
    | split
/-- **The raised scheme meets every premise**, at both parts, if hoisted values keep its charges. -/
theorem raised_meets (h : Charged K r u) (p : Part) (keep : Keeps Rel (raised K r u p)) :
    Meets C Rel K (raised K r u p) := by
  have counted (sc) := TryPushCodings.count_conditions (h.free sc)
  have paid (sc) : PassPaymentCharges.FreeWrites (charge K r (u sc)) := ⟨fun f w _ => h.free sc f w⟩
  refine {
      pays := fun sc f => raised_pays (h.low sc) f
      enter := fun sc f mem => (raised_enter f).2.mpr (.inl mem)
      written := fun sc f w => (scheme_call f).1.trans (h.free sc f w)
      free := fun _ => by cases p <;> exact ⟨rfl, rfl⟩
      keep, passed := ?_, prepared := ?_, narrow := ?_, request := ?_ }
  · cases p
    · exact fun sc _ s s' run => PassPaymentCharges.passes_keep (paid sc) sc s s' run
    · exact fun sc _ _ _ run => (PassCodings.loopPrepared_kept (counted sc) run).peak
  · cases p
    · exact fun sc _ _ _ run => PassPaymentCharges.prepared_peak (paid sc) run
    · exact fun sc _ _ _ run => PassCodings.prepared_peak (counted sc) run
  · intro sc Γ op a b e other run
    refine Nat.le_trans (m := exprPotential (raised K r u p sc).w (.binop op a b)) ?_ (Nat.le_of_eq ?_)
    · cases p <;> first
        | exact PassPaymentCharges.narrowNode_keep (paid sc) _ _ _ run
        | exact narrow_count (h.free sc) _ _ _ _ run
    · rw [exprPotential, (raised_pays (h.low sc) "").light.binary op other, Nat.zero_add]
  · intro sc e i req
    have pay := LoopPaymentCharges.requests_stays (C := C) (R := Rel) (u := charge K r (u sc))
      (sc := sc) (sc' := sc) (h.free sc _ (.fixed (by decide)))
    rcases requests_quiet req with ⟨_, rfl⟩ | ⟨t, rfl, quiet⟩ <;> try rw [value_quiet quiet]
    all_goals cases p
    · exact stays_nat_iff.mp (pay (keep sc) req)
    · exact TryPushCodings.requests_le (counted sc) (keep sc) req
    · exact Nat.le_trans (Nat.le_of_eq (congrArg _ (Nat.one_mul _))) (stays_nat_iff.mp (pay (keep sc) req))
    · exact Nat.le_trans (Nat.le_of_eq (congrArg (_ + ·) (Nat.zero_mul _)))
        (TryPushCodings.requests_le (counted sc) (keep sc) req)
/-! ## The raised common rank -/
/-- Every site of `s` falls at the rank `p`. -/
def Falling {α : Type} [WellFoundedRelation α] (C : Contract) (Rel : RawExpr → RawExpr → Prop)
    (p : Call → ElabScope → α) (s : RawStmt) (sc : ElabScope) : Prop :=
  ∀ i, Site C Rel sc s i → WellFoundedRelation.rel (p i sc) (p (.stmt s) sc)
/-- The leading component with the reserve; `paymentR` is the payment component with its reserve. -/
noncomputable abbrev leadingR (K : String → Prop) (u : ElabScope → String → Nat) := raised K 1 u .leading
noncomputable abbrev paymentR (K : String → Prop) (v : ElabScope → String → Nat) := raised K 3 v .payment
/-- **The comparisons at the raised rank**, for charges `u` and `v` that the reserves bound and for any
components that agree with it. `last` is what is left to the last component. -/
theorem raised_falling {A B q : Call → ElabScope → Nat} (hu : Charged K 1 u) (hv : Charged K 3 v)
    (a₁ : Agrees (leadingR K u) A) (a₂ : Agrees (paymentR K v) B)
    (k₁ : Keeps Rel (leadingR K u)) (k₂ : Keeps Rel (paymentR K v))
    (entry : ∀ f as res w t c rn sf, Site C Rel sc s (.callRet f as res w t c rn sf) → ¬ K f →
      1 ≤ u sc f ∧ 3 ≤ v sc f)
    (power : ∀ b r, s ≠ .pushOpAssign .pow b r)
    (last : ∀ i, Site C Rel sc s i → A i sc = A (.stmt s) sc → B i sc = B (.stmt s) sc →
      q i sc < q (.stmt s) sc) : Falling C Rel (pair (pair A B) q) s sc := fun i h => by
  have t₁ := site_transfer a₁ h; have t₂ := site_transfer a₂ h
  refine rel_nested.mpr ⟨?_, fun tie => ⟨?_, last i h tie⟩⟩
  · exact t₁.1 ▸ t₁.2 ▸ site_le (raised_meets hu _ k₁) (fun _ _ _ _ _ _ _ _ h out => (raised_enter _).2.mpr
      (.inr (entry _ _ _ _ _ _ _ _ h out).1)) (fun b r eq => absurd eq (power b r)) h
  · exact t₂.1 ▸ t₂.2 ▸ site_le (raised_meets hv _ k₂) (fun _ _ _ _ _ _ _ _ h out => (raised_enter _).2.mpr
      (.inr (entry _ _ _ _ _ _ _ _ h out).2)) (fun b r eq => absurd eq (power b r)) h
/-! ## Where a premise fails -/
private abbrev powPush : RawStmt := .pushOpAssign .pow (.name "a") (.name "r")
private abbrev castCall : RawExpr := .call "uint8" [.name "y"]
private abbrev castDecl : RawStmt := .decl (.named "uint8") "x" (some castCall)
/-- **`b.push() **= r;` in an unchecked scope rises** before any last component: it writes `0 ** r`,
which pays for a loop. Solidity has no `**=`. -/
theorem push_power_rises (wraps : sc.unchecked = true) (q : Call → ElabScope → Nat) :
    ¬ Falling C Rel (pair (pair (value (leadingR K u)) (value (paymentR K v))) q) powPush sc := fun h => by
  have bytes : bytesStmt C [] powPush = .ok powPush := by simp only [bytesStmt, RawStmt.mapExprsM, bytesPure_other]; rfl
  have fn : powPush.mapExprsM (fnPure C []) = .ok powPush := by simp only [RawStmt.mapExprsM, fnPure_other]; rfl
  have low := rel_nested.mp <| h _ (.push (Γ := []) (b' := .name "a") (r' := .name "r") wraps
    ⟨_, _, rfl, fn, bytes⟩ (.push (.other ⟨nofun, nofun, nofun⟩)))
  simp only [value_quiet (s := powPush) (by still), value_quiet (s := .call (.field (.name "a") "push")
    [.binop .pow (.num 0) (.name "r")]) (by still)] at low
  simp [peak, most, RawStmt.exprs, exprPotential, stmtCount, raised, scheme,
    withCalls, callWeights, hoistWeights] at low
/-- **A site rises at a cast**: for `uint8 x = uint8(y);` the premises of the general order leave
`uint8(y)` on the right. The head of its `.callRet` has the reserve, and the statement costs nothing. -/
theorem cast_rises (hu : Charged K 1 u) (B q : Call → ElabScope → Nat)
    (free : lookupBy "uint8" C.funs = none) :
    ¬ Falling C Rel (pair (pair (value (leadingR K u)) B) q) castDecl sc := fun h => by
  have width : bytesTy? "uint8" = none := by
    rw [bytesTy?, Correctness.Lowering.Total.FunctionTypeParserLaws.startsWith_lit "uint8".data "bytes"]; rfl
  have fn : fnPure C [] castCall = .ok castCall := by
    rw [fnPure_call_cons C [] _ _ _ (by decide)
      (by rw [show encodeBuiltin "uint8" = false by decide]; simp) (by decide), (fnPure_other C []).2.1]; rfl
  have byte : bytesPure C [] castCall = .ok castCall := by
    rw [bytesPure_call C [] _ _ (by decide)]
    simp only [show "uint8".startsWith "#bytesPrefix" = false by decide, width, free, List.mapM_cons,
      show dynBytesTy "uint8" = false by decide, show encodeBuiltin "uint8" = false by decide,
      (bytesPure_other C []).2.1]; rfl
  have bytes : bytesStmt C [] castDecl = .ok castDecl := by
    simp [bytesStmt, RawStmt.mapExprsM, Option.mapM, byte, width, toBytesAt?]; rfl
  have narrow : castDecl.mapExprsM (narrowPure C sc.unchecked []) = .ok castDecl := by
    simp only [RawStmt.mapExprsM, Option.mapM, narrowPure_call, List.mapM_cons, narrowPure_other]; rfl
  have order : castCall.orderNamed sc.funs = .ok castCall := by
    obtain ⟨n, fuel⟩ : ∃ n, RawExpr.mapMSlack + castCall.fuel = n + 1 + 1 :=
      ⟨_, (Nat.sub_add_cancel (m := 2) (by unfold RawExpr.mapMSlack; omega)).symm⟩
    rw [RawExpr.orderNamed, RawExpr.mapM, fuel, RawExpr.mapMFuel_succ]
    simp only [show ModOp.ofName? "uint8" = none by decide, ite_self]; rfl
  have low := (rel_nested.mp <| h _ (.declCalled (Γ := []) (f := "uint8") (as := [.name "y"]) none 0
    ⟨castDecl, castDecl, _, by simp only [RawStmt.mapExprsM, Option.mapM, order]; rfl,
      by simp only [RawStmt.mapExprsM, Option.mapM, fn]; rfl, bytes, narrow⟩
    (.inr (.inr ⟨_, _, _, rfl, rfl, fun _ h => .inl h, Nat.le_refl _⟩)))).1
  have zero : charge K 1 (u sc) "uint8" = 0 := hu.free sc "uint8" (.type .uint 8)
  rw [value_quiet (s := castDecl) (by still)] at low
  simp [value, peak, most, RawStmt.exprs, exprPotential, exprPotentials, stmtCount, raised, scheme,
    callWeights, zero] at low
/-! ## The fields, at one statement and reader; the two pushes in an unchecked scope -/
variable {α : Type} [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))]
  {p : Call → ElabScope → α} (out : WithinV2 C Rel p)
include out
theorem declInit {T x r} (h : Falling C Rel p (.decl T x (some r)) sc) (st memo) :
    StmtSelectedDecreasesAt C p (.decl T x (some r)) sc st memo :=
  StatementAssignGeneralOrder.declInit out T x r sc st memo
    (fun _ _ prep _ hi => h _ (.declLow prep hi))
    fun _ _ prep _ _ left res w => h _ (.declCalled res w prep left)
theorem assign {l r} (h : Falling C Rel p (.assign l r) sc) (st memo) :
    StmtSelectedDecreasesAt C p (.assign l r) sc st memo :=
  StatementAssignGeneralOrder.assign out l r sc st memo
    (fun _ _ _ prep _ hi => h _ (.assignLow prep hi))
    fun _ _ _ prep _ _ left =>
      ⟨fun a b => h _ (.assignCalled prep left fun _ o => o.result a b),
        fun a b c d e f g i j => h _ (.assignCalled prep left fun _ o => o.capture a b c d e f g i j),
        fun a b c d e f g i j k l m n =>
          h _ (.assignCalled prep left fun _ o => o.tree a b c d e f g i j k l m n)⟩
theorem opAssignOther (h : ∀ (op : BinOp) l r, op.hasCompoundAssign = false → ∀ sc,
      Falling C Rel p (.opAssign op l r) sc) (op : BinOp) (l r : RawExpr)
    (other : op.hasCompoundAssign = false) (sc st memo) :
    StmtSelectedDecreasesAt C p (.opAssign op l r) sc st memo :=
  StatementOpAssignGeneralOrder.opAssignOther out
    ⟨fun _ _ _ _ _ _ _ other prep _ hi => h _ _ _ other _ _ (.operand other prep (.inl hi)),
      fun _ _ _ _ _ _ _ other prep _ hi => h _ _ _ other _ _ (.operand other prep (.inr hi)),
      fun _ _ _ _ _ _ _ other rw prep _ _ _ _ hl hr run called =>
        h _ _ _ other _ _ (.rewritten other rw prep hl hr run called)⟩ op l r other sc st memo
theorem pushOpAssign {op b r} (wraps : sc.unchecked = true)
    (h : Falling C Rel p (.pushOpAssign op b r) sc) (st memo) :
    StmtSelectedDecreasesAt C p (.pushOpAssign op b r) sc st memo :=
  StatementUncheckedPushGeneralOrder.pushOpAssignUnchecked out op b r sc st memo wraps
    fun _ _ _ prep _ ht => h _ (.push wraps prep ht)
theorem pushIncDec {op b} (wraps : sc.unchecked = true)
    (h : Falling C Rel p (.pushIncDec op b) sc) (st memo) :
    StmtSelectedDecreasesAt C p (.pushIncDec op b) sc st memo :=
  StatementUncheckedPushGeneralOrder.pushIncDecUnchecked out op b sc st memo wraps
    fun _ _ prep _ ht => h _ (.step wraps prep ht)
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementWrites.charged_callable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms charged_callable
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementWrites.entry_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_none
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementWrites.raised_falling' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms raised_falling
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementWrites.declInit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms declInit
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementWrites.assign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms assign
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementWrites.opAssignOther' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms opAssignOther
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementWrites.pushOpAssign' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pushOpAssign
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementWrites.pushIncDec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms pushIncDec
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementWrites.push_power_rises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms push_power_rises
/-- info: 'Solidity.ElabKnotLaws.RankClosed.RaisedStatementWrites.cast_rises' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cast_rises
end Solidity.ElabKnotLaws.RankClosed.RaisedStatementWrites
