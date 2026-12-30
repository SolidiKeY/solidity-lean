import Solidity.Correctness.Elab.KnotStable.RankClosed.DispatchReserve
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementAssignGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementOpAssignGeneralOrder
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementUncheckedPushGeneralOrder

/-!
# Assignment, update and initialization comparisons at the raised rank

`declInit`, `assign`, `opAssignOther` and, in an unchecked scope, `pushOpAssign` and `pushIncDec` give
fields of `StatementCasesV2.StatementFamilies` where every `Site` of the statement falls (`Falling`).
`Site` lists the requests that the general-order theorems of these fields compare.

* `site_le`: at a scheme that meets the premises `Meets`, no site costs more than its statement. The
  statement pays for the head of a `.callRet` left on the right by the call that it holds.
* `raised_meets`: `raised K r u` meets them, at both parts, if `K` holds `#callValue` and no written
  name, `u` is free at the written names and `r` bounds it (`Charged`).
* `raised_falling` and its instance `callable_falling`: the raised rank `pair (pair leading payment) q`.
* `site_plain`, `site_transfer`: no site reads `roots`, so the bounds hold for every component that
  `Agrees` with the scheme on `Plain` calls, such as one that charges more calls in `roots`.

Hypotheses that stay open: `WithinV2`; that the output relation keeps both charges; `Entry`, the entry
inequality at a call left on the right whose name is not in `K`; and `last`, that `q` drops at each site
where both components tie. By `falls_iff` nothing weaker than `last` is enough.

Two cases are false. `push_power_rises`: the raw `b.push() **= r;` in an unchecked scope, so
`raised_falling` excludes it. `cast_rises`: `uint8 x = uint8(y);`, where `Left` also keeps the cast, which
the hoister hoists whole. So `Entry` fails at casts, and a general-order theorem that keeps the
hoister's test is needed first. Nothing here proves `Solidity.Goals.elabKernelTotal`.
-/
namespace Solidity.ElabKnotLaws.RankClosed.RaisedStatementWrites
open Semantics ElabV2 ElabV3 ElabAgree ElabAgree.CallDispatchConditional CallArm
open ElabAgree.StmtDecreases (Prepared LoopPrepared Passed Pushes Appended Left Reaches Rewrites
  isCall stepOp CallBelow)
open HoistCallTailDecreases (Requests Generated Output)
open LoopCodings (most peak peak_le)
open ElabLoopMeasure (stmtCount)
open DispatchReserve
open TryPushCodings (Written asked)
open OutputCodings (count callWeights)
open LoopPayment (hoistWeights)
open SlicePayment (withCalls paymentAt sliced)
open StatementLexLift (pair rel_iff stays_nat_iff)
open AnyHoistV2 (WithinV2)
open StatementCasesV2 (Always)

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
      · rename_i e as
        cases e <;> simp [roots, builtinMember]
      · unfold roots; split <;> simp_all
    · have := (mem_le ht).2.2
      have := (block_le hb).2.2
      omega

/-- **The value of a quiet statement**: its expressions and its source loops. -/
theorem value_quiet {S : ElabScope → Scheme} {s : RawStmt} (h : Quiet s) (sc : ElabScope) :
    value S (.stmt s) sc = peak (exprPotential (S sc).w) s + (S sc).unit * stmtCount s := by
  rw [value, Scheme.weight, quiet_roots h, most, Nat.max_zero]

/-- `V` is `value S` at every `Plain` call. -/
def Agrees (S : ElabScope → Scheme) (V : Call → ElabScope → Nat) : Prop :=
  ∀ i sc, Plain i → V i sc = value S i sc

theorem agrees_value (S : ElabScope → Scheme) : Agrees S (value S) := fun _ _ _ => rfl

variable [FreshNames] {C : Contract} {Rel : RawExpr → RawExpr → Prop} {K : String → Prop}
  {S : ElabScope → Scheme} {sc : ElabScope} {s : RawStmt} {i : Call}

/-- Read off that concrete statements are quiet. -/
local macro "still" : tactic => `(tactic| repeat' first
  | exact rfl
  | exact trivial
  | apply And.intro
  | (refine quiet_iff.mpr ⟨rfl, ?_⟩
     simp only [RawStmt.blocks, List.forall_mem_cons, List.not_mem_nil, false_implies,
       implies_true, and_true]))

omit [FreshNames] in
/-- What hoisting an expression requests is a hoist or a quiet statement. -/
theorem requests_quiet {e : RawExpr} (h : Requests C Rel e i) :
    (∃ a, i = .hoist a) ∨ ∃ t, i = .stmt t ∧ Quiet t := by
  induction h with
  | call | named => exact .inl ⟨_, rfl⟩
  | operand _ _ ih => exact ih
  | generated g =>
    refine .inr ⟨_, rfl, ?_⟩
    cases g with
    | power T r i _ _ hs | shortCircuit _ _ _ hs | ternary _ _ _ hs =>
      simp only [HoistCallTailDecreases.powerBlock, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl <;> still
    | assign | opAssign => still

omit [FreshNames] in
private theorem chain_quiet (tag : RawExpr) (dst : String) (as : List RawExpr) {fail : RawStmt}
    (h : Quiet fail) (cands : List (String × Nat)) : Quiet (CallArm.memoryChain tag dst as fail cands) := by
  induction cands with
  | nil => exact h
  | cons c cs ih =>
    refine quiet_iff.mpr ⟨rfl, ?_⟩
    refine List.forall_mem_cons.mpr ⟨List.forall_mem_cons.mpr ⟨by still, nofun⟩, ?_⟩
    exact List.forall_mem_cons.mpr ⟨List.forall_mem_cons.mpr ⟨ih, nofun⟩, nofun⟩

/-! ## The sites -/

/-- **The requests that the five statement forms are compared at**, under the premises of
`StatementAssignGeneralOrder.declInit` and `assign`, `StatementOpAssignGeneralOrder.SiteComparisons`
and `StatementUncheckedPushGeneralOrder`. In `assignCalled`, `i` is any request of `CallBelow`. -/
inductive Site (C : Contract) (Rel : RawExpr → RawExpr → Prop) (sc : ElabScope) :
    RawStmt → Call → Prop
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

/-- **A call `f(as)` is left on the right** of the prepared declaration or assignment `s`. -/
inductive Remains (C : Contract) (Rel : RawExpr → RawExpr → Prop) (sc : ElabScope) :
    RawStmt → String → List RawExpr → Prop
  | decl {Γ T x r r' f as} : Prepared C sc Γ (.decl T x (some r)) (.decl T x (some r')) →
      Left Rel r' (.call f as) → Remains C Rel sc (.decl T x (some r)) f as
  | assign {Γ l r l' r' f as} : Prepared C sc Γ (.assign l r) (.assign l' r') →
      Left Rel r' (.call f as) → Remains C Rel sc (.assign l r) f as

/-- **The entry inequality**: a call left on the right, of a name outside `K`, costs in the
expression at least its head. A named input. -/
def Entry (C : Contract) (Rel : RawExpr → RawExpr → Prop) (K : String → Prop)
    (S : ElabScope → Scheme) (sc : ElabScope) (s : RawStmt) : Prop :=
  ∀ f as, Remains C Rel sc s f as → ¬ K f → (S sc).head f ≤ (S sc).w.call f

omit [FreshNames] in
private theorem requests_plain {e : RawExpr} (h : Requests C Rel e i) : Plain i := by
  rcases requests_quiet h with ⟨_, rfl⟩ | ⟨_, rfl, quiet⟩
  · trivial
  · exact quiet

omit [FreshNames] in
private theorem reaches_plain {r : RawExpr} (h : Reaches C Rel r i) : Plain i := by
  rcases h with h | ⟨_, _, _, ⟨_, _, h⟩ | ⟨_, _, _, rfl⟩⟩
  · exact requests_plain h
  · exact requests_plain h
  · change Quiet _; still

omit [FreshNames] in
private theorem pushes_quiet {op : BinOp} {b r : RawExpr} {t : RawStmt} (h : Pushes op b r t) :
    Quiet t := by cases h <;> still

/-- **Both ends of every site are `Plain`**, so no site reads `roots`. -/
theorem site_plain (h : Site C Rel sc s i) : Plain i ∧ Quiet s := by
  cases h with
  | declLow _ h => exact ⟨reaches_plain h, by still⟩
  | assignLow _ h => exact ⟨h.elim (fun h => requests_plain h) reaches_plain, by still⟩
  | operand _ _ h => exact ⟨h.elim (fun h => requests_plain h) fun h => requests_plain h,
      by still⟩
  | declCalled => exact ⟨trivial, by still⟩
  | rewritten => exact ⟨by change Quiet _; still, by still⟩
  | push _ _ h | step _ _ h => exact ⟨pushes_quiet h, by still⟩
  | assignCalled _ _ h =>
    refine ⟨h Plain ⟨fun _ _ => trivial, fun _ _ _ T y e s _ hs => ?_,
      fun _ _ _ tag dst fail ys cands _ _ _ _ hf => ?_⟩, by still⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> (change Quiet _; still)
    · refine chain_quiet _ _ _ ?_ _
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
      rcases hf with rfl | rfl <;> still

/-- **Transfer to any `V` that agrees with `value S` on `Plain` calls**: a comparison at a site is
the same for both. -/
theorem site_transfer {V : Call → ElabScope → Nat} (a : Agrees S V) (h : Site C Rel sc s i) :
    V i sc = value S i sc ∧ V (.stmt s) sc = value S (.stmt s) sc :=
  ⟨a _ _ (site_plain h).1, a (.stmt s) _ (site_plain h).2⟩

/-! ## The comparisons at any scheme that meets the premises -/

/-- **What the comparisons use of a scheme**, `keep` being the fact about the output relation. -/
structure Meets (C : Contract) (Rel : RawExpr → RawExpr → Prop) (K : String → Prop)
    (S : ElabScope → Scheme) : Prop where
  pays : ∀ sc f, Pays (S sc) sc f
  enter : ∀ sc f, K f → (S sc).head f ≤ (S sc).w.call f
  written : ∀ sc f, Written f → (S sc).w.call f = 0
  unary : ∀ sc, (S sc).w.unary = 0
  ternary : ∀ sc, (S sc).w.ternary = 0
  keep : ∀ sc e a, Rel e a → exprPotential (S sc).w a ≤ exprPotential (S sc).w e
  passed : ∀ sc Γ s s', Passed C sc Γ s s' →
    peak (exprPotential (S sc).w) s' ≤ peak (exprPotential (S sc).w) s
  prepared : ∀ sc Γ s s', Prepared C sc Γ s s' →
    peak (exprPotential (S sc).w) s' ≤ peak (exprPotential (S sc).w) s
  narrow : ∀ sc Γ op l r e, op ≠ .pow → narrowWrapNode C sc.unchecked Γ (.binop op l r) = .ok e →
    exprPotential (S sc).w e ≤ max (exprPotential (S sc).w l) (exprPotential (S sc).w r)
  request : ∀ sc e i, Requests C Rel e i → value S i sc ≤ exprPotential (S sc).w e

section Comparisons
variable (M : Meets C Rel K S) {n : Nat}
include M

omit [FreshNames] M in
private theorem own {e : RawExpr} {s' : RawStmt}
    (low : peak (exprPotential (S sc).w) s' ≤ peak (exprPotential (S sc).w) s) (he : e ∈ s'.exprs) :
    exprPotential (S sc).w e ≤ value S (.stmt s) sc :=
  Nat.le_trans ((peak_le.mp low).1 e he) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_add_right _ _))

omit [FreshNames] M in
private theorem flat {t : RawStmt} (quiet : Quiet t) (count : stmtCount t = 0) (blocks : t.blocks = [])
    (all : ∀ e ∈ t.exprs, exprPotential (S sc).w e ≤ n) : value S (.stmt t) sc ≤ n := by
  rw [value_quiet quiet, count, Nat.mul_zero, Nat.add_zero]
  exact peak_le.mpr ⟨all, by rw [blocks]; exact nofun⟩

private theorem name_free (x : String) : exprPotential (S sc).w (.name x) = 0 := (M.pays sc x).light.atom

private theorem output_le {a b : RawExpr} (h : Output Rel a b) :
    exprPotential (S sc).w b ≤ exprPotential (S sc).w a := by
  rcases h with ⟨x, rfl⟩ | h
  · rw [name_free M]; exact Nat.zero_le _
  · exact M.keep sc _ _ h

/-- Hoisting the right-hand side, or the arguments of a call that stays there. -/
private theorem reaches_le {r : RawExpr} (h : Reaches C Rel r i) :
    value S i sc ≤ exprPotential (S sc).w r := by
  rcases h with h | ⟨f, args, rfl, ⟨a, ha, h⟩ | ⟨T, y, x, rfl⟩⟩
  · exact M.request sc _ _ h
  · exact Nat.le_trans (M.request sc _ _ h) (Nat.le_trans (argument_le _ ha) (Nat.le_add_left _ _))
  · refine flat (by still) rfl rfl fun e he => ?_
    cases List.mem_singleton.mp he
    rw [name_free M]; exact Nat.zero_le _

/-- **What a call left on the right costs**: the statement holds a call of the same name. -/
private theorem left_le {r : RawExpr} {f : String} {as : List RawExpr} (h : Left Rel r (.call f as)) :
    (S sc).w.call f + exprPotentials (S sc).w as ≤ exprPotential (S sc).w r := by
  rcases h with ⟨_, h⟩ | h | ⟨g, args, _, rfl, same, prep, _⟩
  · exact M.keep sc _ _ h
  · cases h
  · cases same
    refine Nat.add_le_add_left (potentials_le _ _ _ fun b hb => ?_) _
    rcases prep b hb with hb | ⟨a, ha, h⟩
    · exact argument_le _ hb
    · exact Nat.le_trans (output_le M h) (argument_le _ ha)

/-- **Every request of binding the result of `f(as)`**, below an expression that holds the call, if
the call costs at least its head. -/
theorem called_le {f : String} {as : List RawExpr} (enter : (S sc).head f ≤ (S sc).w.call f)
    (parent : (S sc).w.call f + exprPotentials (S sc).w as ≤ n) :
    CallBelow C sc f as fun i => value S i sc ≤ n := by
  have L := (M.pays sc f).light
  have operand {h : RawExpr} {rest : List RawExpr} (c : HoistCallTailDecreases.Callee sc f as h rest)
      {e : RawExpr} (he : e = h ∨ e ∈ rest ∨ ∃ z, e = .name z) :
      exprPotential (S sc).w e ≤ n := by
    have : CallArm.Operand as e := by
      rcases c with ⟨rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;> rcases he with rfl | he | he <;>
        simp_all [CallArm.Operand]
    rcases this with he | ⟨z, rfl⟩
    · have := argument_le (S sc).w he; omega
    · rw [name_free M]; exact Nat.zero_le _
  refine ⟨fun res w => by simp only [value]; omega, fun h rest c T y e s he hs => ?_,
    fun h rest c tag dst fail ys cands ht _ _ known hf => ?_⟩
  · have := operand c he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl <;>
      exact flat (by still) rfl rfl (by simp [RawStmt.exprs, this])
  · refine memoryChain_le L (operand c ht) (fun a ha => ?_)
      (fun g hg => by have := (M.pays sc f).call g hg; omega) known (by simpa [panicRevert] using hf)
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp ha; exact ⟨y, rfl⟩

/-- **The statements that a wrapped push writes.** `0 ** r` costs what the scheme charges `**`. -/
theorem pushes_le {op : BinOp} {b r : RawExpr} {t : RawStmt} (h : Pushes op b r t)
    (power : op = .pow → (S sc).w.binary .pow = 0) (hb : exprPotential (S sc).w b ≤ n)
    (hr : exprPotential (S sc).w r ≤ n) : value S (.stmt t) sc ≤ n := by
  have L := (M.pays sc "").light
  have binary (o : BinOp) (h : o = .pow → (S sc).w.binary .pow = 0) : (S sc).w.binary o = 0 := by
    by_cases eq : o = .pow
    · rw [eq]; exact h eq
    · exact L.binary o eq
  have arg {v : RawExpr} (h : StmtDecreases.Operand r v) : exprPotential (S sc).w v ≤ n := by
    rcases h with ⟨q, m, rfl⟩ | ⟨y, rfl⟩
    · simp only [exprPotential, exprPotentials, M.written sc _ (.type q m)]; omega
    · rw [name_free M]; exact Nat.zero_le _
  cases h with
  | capture => exact flat (by still) rfl rfl (by simpa [RawStmt.exprs] using hr)
  | push v =>
    refine flat (by still) rfl rfl ?_
    simp only [RawStmt.exprs, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    refine ⟨by simpa only [exprPotential, M.unary, Nat.zero_add] using hb, ?_⟩
    cases v with
    | same h => exact arg h
    | num | neg => simp only [exprPotential, L.atom, M.unary]; omega
    | other => simp only [exprPotential, binary op power, L.atom]; omega
    | zero h | signed _ h | unsigned _ h =>
      have := arg h
      simp only [exprPotential, L.atom, M.unary, M.ternary, L.binary .mul nofun, L.binary .eqB nofun,
        L.binary .add nofun, L.binary .sub nofun]
      omega

/-- **No site costs more than its statement**, given the entry inequality at the calls left there.
Only `b.push() **= r;` needs `**` to be free. -/
theorem site_le (entry : Entry C Rel K S sc s)
    (power : ∀ b r, s = .pushOpAssign .pow b r → (S sc).w.binary .pow = 0) (h : Site C Rel sc s i) :
    value S i sc ≤ value S (.stmt s) sc := by
  have enter {f as} (h : Remains C Rel sc s f as) : (S sc).head f ≤ (S sc).w.call f :=
    (Classical.em (K f)).elim (M.enter sc f) (entry f as h)
  cases h with
  | declLow prep h =>
    exact Nat.le_trans (reaches_le M h) (own (M.prepared _ _ _ _ prep) (.head _))
  | declCalled res w prep left =>
    exact (called_le M (enter (.decl prep left)) (Nat.le_trans (left_le M left)
      (own (M.prepared _ _ _ _ prep) (.head _)))).result res w
  | assignLow prep h =>
    have own {e} := own (e := e) (M.prepared sc _ _ _ prep)
    exact h.elim (fun h => Nat.le_trans (M.request _ _ _ h) (own (.head _)))
      fun h => Nat.le_trans (reaches_le M h) (own (.tail _ (.head _)))
  | assignCalled prep left h =>
    exact h _ (called_le M (enter (.assign prep left)) (Nat.le_trans (left_le M left)
      (own (M.prepared _ _ _ _ prep) (.tail _ (.head _)))))
  | operand _ prep h =>
    have own {e} := own (e := e) (M.prepared sc _ _ _ prep)
    exact h.elim (fun h => Nat.le_trans (M.request _ _ _ h) (own (.head _)))
      fun h => Nat.le_trans (M.request _ _ _ h) (own (.tail _ (.head _)))
  | rewritten _ rewrites prep hl hr run _ =>
    have own {e} := own (e := e) (M.prepared sc _ _ _ prep)
    have left := Nat.le_trans (M.keep sc _ _ hl) (own (.head _))
    have right := Nat.le_trans (output_le M (sc := sc) hr) (own (.tail _ (.head _)))
    have node := M.narrow _ _ _ _ _ _ (fun eq => by subst eq; cases rewrites) run
    refine flat (by still) rfl rfl ?_
    simp only [RawStmt.exprs, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    exact ⟨left, Nat.le_trans node (Nat.max_le.mpr ⟨left, right⟩)⟩
  | push _ prep h =>
    have own {e} := own (e := e) (M.passed sc _ _ _ prep)
    exact pushes_le M h (fun eq => power _ _ (by rw [eq])) (own (.head _)) (own (.tail _ (.head _)))
  | @step _ op _ _ _ _ prep h =>
    refine pushes_le M h (fun eq => by cases op <;> cases eq) (own (M.passed _ _ _ _ prep) (.head _)) ?_
    rw [exprPotential, (M.pays sc "").light.atom]; exact Nat.zero_le _

end Comparisons

/-! ## The raised scheme meets the premises -/

/-- **The charges**: `K` holds `#callValue` and no name that the passes write, `u` is zero at those
and `r` bounds it. -/
structure Charged (K : String → Prop) (r : Nat) (u : ElabScope → String → Nat) : Prop where
  callValue : K callValueName
  outside : ∀ f, Written f → ¬ K f
  written : ∀ sc f, Written f → u sc f = 0
  low : ∀ sc f, u sc f ≤ r

omit [FreshNames] in
theorem charged_leading (mem : K callValueName) (out : ∀ f, Written f → ¬ K f) :
    Charged K 1 LeadingCount.lead :=
  ⟨mem, out, fun _ _ h => LeadingCount.lead_other (PassCodings.coding_unwritten h),
    fun _ f => (charges_low f).1⟩

omit [FreshNames] in
theorem charged_payment (mem : K callValueName) (out : ∀ f, Written f → ¬ K f) :
    Charged K 3 fun _ => sliced hoistWeights.call :=
  ⟨mem, out, fun _ f h => (Classical.em (f = bytesLitName)).elim
      (fun eq => eq ▸ LoopPaymentCharges.charges_sliced.literal) (PassPaymentCharges.sliced_free.free f h),
    fun sc f => (charges_low (sc := sc) f).2⟩

variable {r : Nat} {u v : ElabScope → String → Nat}

omit [FreshNames] in
theorem Charged.free (h : Charged K r u) (sc : ElabScope) (f : String) (w : Written f) :
    charge K r (u sc) f = 0 := (if_neg (h.outside f w)).trans (h.written sc f w)

open ElabNarrowBounds (Obs) in
omit [FreshNames] in
private theorem obs_ite {α : Type} {c : Prop} [Decidable c] {x y : Except String α} {Q : α → Prop}
    (yes : Obs x Q) (no : Obs y Q) : Obs (if c then x else y) Q := by split <;> assumption

open ElabNarrowBounds (Obs obs_pure obs_any) in
/-- Narrowing one node does not raise the count. -/
private theorem narrow_count {c : String → Nat} (free : ∀ f, Written f → c f = 0) (unc : Bool)
    (Γ : ECtx) (e : RawExpr) : Obs (narrowWrapNode C unc Γ e) (count c · ≤ count c e) := by
  have type (p n) : c (tyName p n) = 0 := free _ (.type p n)
  have uint : c "uint" = 0 := free _ (.fixed (by decide))
  have int : c "int" = 0 := free _ (.fixed (by decide))
  unfold narrowWrapNode
  dsimp only
  repeat' first
    | cases ‹RawExpr.binop _ _ _ = .binop .shl _ _›
    | with_reducible exact obs_pure (Nat.le_refl _)
    | (with_reducible refine obs_pure ?_
       (repeat' split) <;> simp only [count, exprPotential, exprPotentials, callWeights, type, uint, int] <;>
         omega; done)
    | (intro _ run; cases run; done)
    | rw [pure_bind]
    | with_reducible refine obs_ite ?_ ?_
    | with_reducible refine obs_any fun _ => ?_
    | split

/-- **The raised scheme meets every premise**, at both parts, if hoisted values keep its charges. -/
theorem raised_meets (h : Charged K r u) (p : Part)
    (keep : ∀ sc e a, Rel e a →
      exprPotential (raised K r u p sc).w a ≤ exprPotential (raised K r u p sc).w e) :
    Meets C Rel K (raised K r u p) := by
  have counted (sc) := TryPushCodings.count_conditions (h.free sc)
  have paid (sc) : PassPaymentCharges.FreeWrites (charge K r (u sc)) := ⟨fun f w _ => h.free sc f w⟩
  refine
    { pays := fun sc f => raised_pays (h.low sc) f
      enter := fun sc f mem => (raised_enter f).2.mpr (.inl mem)
      written := fun sc f w => (scheme_call f).1.trans (h.free sc f w)
      unary := fun _ => by cases p <;> rfl
      ternary := fun _ => by cases p <;> rfl
      keep, passed := ?_, prepared := ?_, narrow := ?_, request := ?_ }
  · intro sc Γ s s' run
    cases p
    · exact PassPaymentCharges.passes_keep (paid sc) sc s s' run
    · exact (PassCodings.loopPrepared_kept (counted sc) run).peak
  · intro sc Γ s s' run
    cases p
    · exact PassPaymentCharges.prepared_peak (paid sc) run
    · exact PassCodings.prepared_peak (counted sc) run
  · intro sc Γ op a b e other run
    cases p
    · refine Nat.le_trans (PassPaymentCharges.narrowNode_keep (paid sc) _ _ _ run) (Nat.le_of_eq ?_)
      have zero : (withCalls (charge K r (u sc))).binary op = 0 :=
        (raised_pays (sc := sc) (p := .payment) (h.low sc) "").light.binary op other
      simp only [SlicePayment.cost, exprPotential, zero, Nat.zero_add]
      rfl
    · refine Nat.le_trans (narrow_count (h.free sc) _ _ _ _ run) (Nat.le_of_eq ?_)
      exact Nat.zero_add _
  · intro sc e i req
    have shape := requests_quiet req
    cases p
    · have low := stays_nat_iff.mp (LoopPaymentCharges.requests_stays (sc := sc) (sc' := sc)
        (h.free sc _ (.fixed (by decide))) (keep sc) req)
      rcases shape with ⟨_, rfl⟩ | ⟨t, rfl, quiet⟩
      · exact low
      · rw [value_quiet quiet]
        exact Nat.le_trans (Nat.le_of_eq (congrArg _ (Nat.one_mul _))) low
    · have low := TryPushCodings.requests_le (counted sc) (keep sc) req
      rcases shape with ⟨_, rfl⟩ | ⟨t, rfl, quiet⟩
      · exact low
      · rw [value_quiet quiet]
        exact Nat.le_trans (Nat.le_of_eq (congrArg (_ + ·) (Nat.zero_mul _))) low

/-! ## The raised common rank -/

section Rank
variable {A B q : Call → ElabScope → Nat}

omit [FreshNames] in
/-- **Behind two components that do not rise, the rank falls exactly if the last one does where both
tie.** -/
theorem falls_iff {j : Call} (a : A i sc ≤ A j sc) (b : B i sc ≤ B j sc) :
    WellFoundedRelation.rel (pair (pair A B) q i sc) (pair (pair A B) q j sc) ↔
      (A i sc = A j sc → B i sc = B j sc → q i sc < q j sc) := by
  rw [rel_iff, StatementLexLift.Falls, rel_iff]
  simp only [StatementLexLift.Falls, pair, Prod.mk.injEq]
  change (A i sc < A j sc ∨ A i sc = A j sc ∧ B i sc < B j sc) ∨
    (A i sc = A j sc ∧ B i sc = B j sc) ∧ q i sc < q j sc ↔ _
  omega

omit [FreshNames] in
/-- Where the rank falls, the first component does not rise, nor the second one where it ties. -/
theorem stays_of_rel {j : Call}
    (h : WellFoundedRelation.rel (pair (pair A B) q i sc) (pair (pair A B) q j sc)) :
    A i sc ≤ A j sc ∧ (A i sc = A j sc → B i sc ≤ B j sc) := by
  rw [rel_iff, StatementLexLift.Falls, rel_iff] at h
  simp only [StatementLexLift.Falls, pair, Prod.mk.injEq] at h
  change (A i sc < A j sc ∨ A i sc = A j sc ∧ B i sc < B j sc) ∨
    (A i sc = A j sc ∧ B i sc = B j sc) ∧ q i sc < q j sc at h
  omega

/-- Every site of `s` falls at the rank `p`. -/
def Falling {α : Type} [WellFoundedRelation α] (C : Contract) (Rel : RawExpr → RawExpr → Prop)
    (p : Call → ElabScope → α) (s : RawStmt) (sc : ElabScope) : Prop :=
  ∀ i, Site C Rel sc s i → WellFoundedRelation.rel (p i sc) (p (.stmt s) sc)

/-- **The comparisons at any two components that agree with schemes meeting the premises.** `last`
is what is left to the last component: it drops where the first two tie. -/
theorem falling {S₁ S₂ : ElabScope → Scheme} (a₁ : Agrees S₁ A) (a₂ : Agrees S₂ B)
    (m₁ : Meets C Rel K S₁) (m₂ : Meets C Rel K S₂)
    (e₁ : Entry C Rel K S₁ sc s) (e₂ : Entry C Rel K S₂ sc s)
    (power : ∀ b r, s ≠ .pushOpAssign .pow b r)
    (last : ∀ i, Site C Rel sc s i → A i sc = A (.stmt s) sc → B i sc = B (.stmt s) sc →
      q i sc < q (.stmt s) sc) : Falling C Rel (pair (pair A B) q) s sc := fun i h => by
  have t₁ := site_transfer a₁ h
  have t₂ := site_transfer a₂ h
  refine (falls_iff ?_ ?_).mpr (last i h)
  · rw [t₁.1, t₁.2]; exact site_le m₁ e₁ (fun b r eq => absurd eq (power b r)) h
  · rw [t₂.1, t₂.2]; exact site_le m₂ e₂ (fun b r eq => absurd eq (power b r)) h

/-- The leading component with the reserve. -/
noncomputable abbrev leadingR (K : String → Prop) (u : ElabScope → String → Nat) := raised K 1 u .leading
/-- The payment component with the reserve. -/
noncomputable abbrev paymentR (K : String → Prop) (v : ElabScope → String → Nat) := raised K 3 v .payment

/-- **`falling` at the raised rank**, for charges `u` and `v` that the reserves bound. -/
theorem raised_falling (hu : Charged K 1 u) (hv : Charged K 3 v)
    (a₁ : Agrees (leadingR K u) A) (a₂ : Agrees (paymentR K v) B)
    (k₁ : ∀ sc e a, Rel e a → exprPotential (leadingR K u sc).w a ≤ exprPotential (leadingR K u sc).w e)
    (k₂ : ∀ sc e a, Rel e a → exprPotential (paymentR K v sc).w a ≤ exprPotential (paymentR K v sc).w e)
    (entry : ∀ f as, Remains C Rel sc s f as → ¬ K f → 1 ≤ u sc f ∧ 3 ≤ v sc f)
    (power : ∀ b r, s ≠ .pushOpAssign .pow b r)
    (last : ∀ i, Site C Rel sc s i → A i sc = A (.stmt s) sc → B i sc = B (.stmt s) sc →
      q i sc < q (.stmt s) sc) : Falling C Rel (pair (pair A B) q) s sc :=
  falling a₁ a₂ (raised_meets hu _ k₁) (raised_meets hv _ k₂)
    (fun f as h out => (raised_enter f).2.mpr (.inr (entry f as h out).1))
    (fun f as h out => (raised_enter f).2.mpr (.inr (entry f as h out).2)) power last

/-- **The raised common rank**, before a last component `q`. -/
noncomputable def common (K : String → Prop) (q : Call → ElabScope → Nat) :=
  pair (pair (value (leadingR K LeadingCount.lead))
    (value (paymentR K fun _ => sliced hoistWeights.call))) q

/-- **The working instance**: `K` is `Callable`. -/
theorem callable_falling
    (k₁ : ∀ sc e a, Rel e a → exprPotential (leadingR Callable LeadingCount.lead sc).w a ≤
      exprPotential (leadingR Callable LeadingCount.lead sc).w e)
    (k₂ : ∀ sc e a, Rel e a →
      exprPotential (paymentR Callable (fun _ => sliced hoistWeights.call) sc).w a ≤
        exprPotential (paymentR Callable (fun _ => sliced hoistWeights.call) sc).w e)
    (entry : ∀ f as, Remains C Rel sc s f as → ¬ Callable f →
      1 ≤ LeadingCount.lead sc f ∧ 3 ≤ sliced hoistWeights.call f)
    (power : ∀ b r, s ≠ .pushOpAssign .pow b r)
    (last : ∀ i, Site C Rel sc s i →
      value (leadingR Callable LeadingCount.lead) i sc =
        value (leadingR Callable LeadingCount.lead) (.stmt s) sc →
      value (paymentR Callable fun _ => sliced hoistWeights.call) i sc =
        value (paymentR Callable fun _ => sliced hoistWeights.call) (.stmt s) sc →
      q i sc < q (.stmt s) sc) : Falling C Rel (common Callable q) s sc :=
  raised_falling (charged_leading (.inl rfl) callable_written)
    (charged_payment (.inl rfl) callable_written) (agrees_value _) (agrees_value _) k₁ k₂ entry
    power last

end Rank

/-! ## The fields -/

section Fields
variable {α : Type} [WellFoundedRelation α] [DecidableRel (WellFoundedRelation.rel (α := α))]
  {p : Call → ElabScope → α} (out : WithinV2 C Rel p)
include out

/-- The field `declInit`, at one statement and reader. -/
theorem declInit {T x r} (h : Falling C Rel p (.decl T x (some r)) sc) (st memo) :
    StmtArmConditional.StmtSelectedDecreasesAt C p (.decl T x (some r)) sc st memo :=
  StatementAssignGeneralOrder.declInit out T x r sc st memo
    (fun _ _ prep _ hi => h _ (.declLow prep hi))
    fun _ _ prep _ _ left res w => h _ (.declCalled res w prep left)

/-- The field `assign`, at one statement and reader. -/
theorem assign {l r} (h : Falling C Rel p (.assign l r) sc) (st memo) :
    StmtArmConditional.StmtSelectedDecreasesAt C p (.assign l r) sc st memo :=
  StatementAssignGeneralOrder.assign out l r sc st memo
    (fun _ _ _ prep _ hi => h _ (.assignLow prep hi))
    fun _ _ _ prep _ _ left =>
      { result := fun res w => h _ (.assignCalled prep left fun _ c => c.result res w)
        capture := fun a b c d e f g i j =>
          h _ (.assignCalled prep left fun _ k => k.capture a b c d e f g i j)
        tree := fun a b c d e f g i j k l m n =>
          h _ (.assignCalled prep left fun _ o => o.tree a b c d e f g i j k l m n) }

/-- The field `opAssignOther`. -/
theorem opAssignOther (h : ∀ (op : BinOp) l r, op.hasCompoundAssign = false → ∀ sc,
      Falling C Rel p (.opAssign op l r) sc) (op : BinOp) (l r : RawExpr)
    (other : op.hasCompoundAssign = false) (sc st memo) :
    StmtArmConditional.StmtSelectedDecreasesAt C p (.opAssign op l r) sc st memo :=
  StatementOpAssignGeneralOrder.opAssignOther out
    { left := fun op l r sc _ _ _ other prep _ hi => h op l r other sc _ (.operand other prep (.inl hi))
      right := fun op l r sc _ _ _ other prep _ hi => h op l r other sc _ (.operand other prep (.inr hi))
      rewritten := fun op l r sc _ _ _ other rw prep _ _ _ _ hl hr run called =>
        h op l r other sc _ (.rewritten other rw prep hl hr run called) } op l r other sc st memo

/-- The field `pushOpAssign`, at one statement and reader in an unchecked scope. -/
theorem pushOpAssign {op b r} (wraps : sc.unchecked = true)
    (h : Falling C Rel p (.pushOpAssign op b r) sc) (st memo) :
    StmtArmConditional.StmtSelectedDecreasesAt C p (.pushOpAssign op b r) sc st memo :=
  StatementUncheckedPushGeneralOrder.pushOpAssignUnchecked out op b r sc st memo wraps
    fun _ _ _ prep _ ht => h _ (.push wraps prep ht)

/-- The field `pushIncDec`, at one statement and reader in an unchecked scope. -/
theorem pushIncDec {op b} (wraps : sc.unchecked = true)
    (h : Falling C Rel p (.pushIncDec op b) sc) (st memo) :
    StmtArmConditional.StmtSelectedDecreasesAt C p (.pushIncDec op b) sc st memo :=
  StatementUncheckedPushGeneralOrder.pushIncDecUnchecked out op b sc st memo wraps
    fun _ _ prep _ ht => h _ (.step wraps prep ht)

end Fields

/-! ## Where a premise fails -/

/-- **`b.push() **= r;` in an unchecked scope rises** before any last component: it writes `0 ** r`,
which pays for a loop. Solidity has no `**=`. -/
theorem push_power_rises (wraps : sc.unchecked = true)
    (q : Call → ElabScope → Nat) :
    ¬ Falling C Rel (pair (pair (value (leadingR K u)) (value (paymentR K v))) q)
      (.pushOpAssign .pow (.name "a") (.name "r")) sc := fun h => by
  have bytes : bytesStmt C [] (.pushOpAssign .pow (.name "a") (.name "r")) =
      .ok (.pushOpAssign .pow (.name "a") (.name "r")) := by
    simp [bytesStmt, RawStmt.mapExprsM, bytesPure_other, pure, Except.pure, bind, Except.bind]
  have fn : (RawStmt.pushOpAssign .pow (.name "a") (.name "r")).mapExprsM (fnPure C []) =
      .ok (.pushOpAssign .pow (.name "a") (.name "r")) := by
    simp [RawStmt.mapExprsM, fnPure_other, pure, Except.pure, bind, Except.bind]
  have low := stays_of_rel <| h _ (.push (Γ := []) (b' := .name "a") (r' := .name "r") wraps
    ⟨_, _, rfl, fn, bytes⟩ (.push (.other ⟨nofun, nofun, nofun⟩)))
  have q₁ : Quiet (.pushOpAssign .pow (.name "a") (.name "r")) := by still
  have q₂ : Quiet (.call (.field (.name "a") "push") [.binop .pow (.num 0) (.name "r")]) := by still
  rw [value_quiet q₁, value_quiet q₂, value_quiet q₁, value_quiet q₂] at low
  simp [peak, most, RawStmt.exprs, exprPotential, stmtCount, raised, scheme,
    withCalls, callWeights, hoistWeights] at low

/-- **The entry inequality fails at a cast**: in `uint8 x = uint8(y);` the premises of the general
order leave `uint8(y)` on the right, whose head has the reserve, while the statement costs nothing. -/
theorem cast_rises (hu : Charged K 1 u) (B q : Call → ElabScope → Nat)
    (free : lookupBy "uint8" C.funs = none) :
    ¬ Falling C Rel (pair (pair (value (leadingR K u)) B) q)
      (.decl (.named "uint8") "x" (some (.call "uint8" [.name "y"]))) sc := fun h => by
  have fn : fnPure C [] (.call "uint8" [.name "y"]) = .ok (.call "uint8" [.name "y"]) := by
    rw [fnPure_call_cons C [] _ _ _ (by decide)
      (by rw [show encodeBuiltin "uint8" = false by decide]; simp) (by decide), (fnPure_other C []).2.1]
    rfl
  have width : bytesTy? "uint8" = none := by
    unfold bytesTy?
    rw [show "uint8".startsWith "bytes" = false from
      (Correctness.Lowering.Total.FunctionTypeParserLaws.startsWith_lit "uint8".data "bytes").trans
        (by decide)]; rfl
  have byte : bytesPure C [] (.call "uint8" [.name "y"]) = .ok (.call "uint8" [.name "y"]) := by
    rw [bytesPure_call C [] _ _ (by decide)]
    simp only [show "uint8".startsWith "#bytesPrefix" = false by decide,
      show ("uint8" == "string.concat") = false by decide,
      show ("uint8" == "bytes.concat") = false by decide, show ("uint8" == "erc7201") = false by decide,
      width, show dynBytesTy "uint8" = false by decide, show encodeBuiltin "uint8" = false by decide,
      Bool.false_and, Bool.false_eq_true, if_false, free, List.mapM_cons, (bytesPure_other C []).2.1]
    rfl
  have bytes : bytesStmt C [] (.decl (.named "uint8") "x" (some (.call "uint8" [.name "y"]))) =
      .ok (.decl (.named "uint8") "x" (some (.call "uint8" [.name "y"]))) := by
    simp [bytesStmt, RawStmt.mapExprsM, byte, width, toBytesAt?, pure, Except.pure, bind, Except.bind,
      Functor.map, Except.map, Option.mapM]
  have narrow : narrowPure C sc.unchecked [] (.call "uint8" [.name "y"]) =
      .ok (.call "uint8" [.name "y"]) := by
    rw [narrowPure_call, List.mapM_cons, (narrowPure_other C _ []).2.1]; rfl
  have keep {F : RawExpr → Except String RawExpr} (h : F (.call "uint8" [.name "y"]) =
      .ok (.call "uint8" [.name "y"])) :
      (RawStmt.decl (.named "uint8") "x" (some (.call "uint8" [.name "y"]))).mapExprsM F =
        .ok (.decl (.named "uint8") "x" (some (.call "uint8" [.name "y"]))) := by
    simp [RawStmt.mapExprsM, h, Functor.map, Except.map, Option.mapM, bind, Except.bind, pure, Except.pure]
  have order : (RawExpr.call "uint8" [.name "y"]).orderNamed sc.funs = .ok (.call "uint8" [.name "y"]) := by
    obtain ⟨n, fuel⟩ : ∃ n, RawExpr.mapMSlack + (RawExpr.call "uint8" [.name "y"]).fuel = n + 1 + 1 :=
      ⟨_, (Nat.sub_add_cancel (m := 2) (by unfold RawExpr.mapMSlack; omega)).symm⟩
    unfold RawExpr.orderNamed RawExpr.mapM
    rw [fuel, RawExpr.mapMFuel_succ]
    simp only [show ModOp.ofName? "uint8" = none by decide, ite_self]
    rfl
  have low := stays_of_rel <| h _ (.declCalled (Γ := []) (f := "uint8") (as := [.name "y"]) none 0
    ⟨_, _, _, keep order, keep fn, bytes, keep narrow⟩
    (.inr (.inr ⟨_, _, _, rfl, rfl, fun _ h => .inl h, Nat.le_refl _⟩)))
  have q₁ : Quiet (.decl (.named "uint8") "x" (some (.call "uint8" [.name "y"]))) := by still
  have zero : charge K 1 (u sc) "uint8" = 0 := hu.free sc "uint8" (.type .uint 8)
  rw [value_quiet q₁] at low
  simp [value, peak, most, RawStmt.exprs, exprPotential, exprPotentials, stmtCount, raised, scheme,
    callWeights, zero] at low

end Solidity.ElabKnotLaws.RankClosed.RaisedStatementWrites
