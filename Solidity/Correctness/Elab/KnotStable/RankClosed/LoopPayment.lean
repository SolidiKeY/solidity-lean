import Solidity.Correctness.Elab.UncheckedNegationEntryV2
import Solidity.Correctness.Elab.KnotStable.RankClosed.LoopCodings
import Solidity.Correctness.Elab.KnotStable.RankClosed.StatementLexLift

/-!
# A component that pays for loop lowering and does not rise at the hoister's requests

`payment` is a first component in `Nat` for `StatementLexLift`. An expression is charged for the
source loops that its hoist writes (`hoistLoops`, the landed `ElabV3.exprPotential` at weights that
charge a checked `**` one and `#sliceCopy` three); a statement the largest such charge in it
(`LoopCodings.peak`) plus the number of its source loops (`ElabLoopMeasure.stmtCount`).

* `loop_drops`: it drops strictly from a source loop to every statement the loop is lowered to.
  That the passes before lowering do not raise the maximum is a hypothesis, `PassesKeep`.
* `power_stays`: it does not rise from the hoist of `a ** b` to the statements of `powerBlock`: the
  charge of the power pays for the `while` in the block. That the captured operands cost no more
  than the source operands is a hypothesis, `OutputsKeep`.
* `generated_stays`, `requests_stays`: the same for all of `Generated` (short circuit, conditional,
  assignment, compound assignment) and of `Requests`. `own_stays`: from a statement to the requests
  of an expression that the passes left in it, if they do not raise the maximum.
* `slice_copy_stays`: nor from the hoist of `#sliceCopy`, which `Requests` does not list, to its
  copying loop. A charge for powers alone rises there.
* `nested_stays`: nor from a statement to one of its blocks' statements. `block_stays`,
  `branch_stays`, `body_stays` and `checked_stays` are its cases; `unchecked_stays` is the rewritten one.
* `middle_stays`, `middle_drops`, `loop_field`: `payment` between any component `c` and a potential.

The unchecked fallback for raw `.pushOpAssign .pow b r` pushes `0 ** r`. This raises the charge
when `hoistLoops b ≤ hoistLoops r` (`push_power_raises`). Solidity has no `**=` syntax.
No other charge of expressions in its place avoids that, under the conditions of
`push_power_obstruction`; the correction is to charge that statement for `0 ** r`.

Not treated: the statements that encoders and decoders write, also where `revert E(args)` with
retained failure data calls the encoder; those that open a slice before it is copied; those of a
called function's body; other statements that the Stmt arm writes. `PassesKeep` and `OutputsKeep` are
not discharged. No final potential is defined, and `Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.LoopPayment
open Semantics ElabV2 ElabV3 ElabAgree StmtDecreases HoistCallTailDecreases
open LoopCodings StatementLexLift ElabLoopMeasure

/-! ## The component -/

/-- Weights that charge the expressions whose hoist writes source loops: one for a checked power,
three for a slice copy (two nested loops, and the landed bound on its body is strict). The wrapping
`powW` is free: it generates no statement. -/
def hoistWeights : ExprWeights :=
  { atom := 0, unary := 0, binary := fun | .pow => 1 | _ => 0, ternary := 0, assignment := 0,
    compound := fun _ => 0, call := fun f => if f = "#sliceCopy" then 3 else 0, named := 0,
    tuple := 0 }

private theorem free : hoistWeights.atom = 0 ∧ hoistWeights.unary = 0 ∧ hoistWeights.ternary = 0 ∧
    hoistWeights.assignment = 0 ∧ hoistWeights.named = 0 ∧ hoistWeights.binary .pow = 1 ∧
    hoistWeights.call bytesLitName = 0 ∧ ∀ op, op ≠ .pow → hoistWeights.binary op = 0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, by decide,
    fun op h => by cases op <;> first | rfl | exact absurd rfl h⟩

/-- The charge of an expression, along its costliest path. -/
abbrev hoistLoops : RawExpr → Nat := exprPotential hoistWeights

/-- The charge of a statement: the largest charge of an expression in it, and one for each source loop. -/
def stmtPayment (s : RawStmt) : Nat := peak hoistLoops s + stmtCount s

/-- **The component**, at each kind of call. -/
def payment : Call → ElabScope → Nat
  | .hoist e, _ => hoistLoops e
  | .stmt s, _ => stmtPayment s
  | .callRet _ args .., _ => exprPotentials hoistWeights args

/-- What loop lowering generates is free. -/
theorem powers_terms : LoweringTerms hoistLoops := exprPotential_terms rfl rfl rfl rfl

variable {C : Contract} {sc sc' : ElabScope}

/-- A smaller charge is enough, at any scopes. -/
private theorem stays {i : Call} {n : Nat} (h : payment i sc ≤ n) : Stays payment i sc n :=
  stays_nat_iff.mpr h

/-! ## Nested statements -/

private theorem listed {t : RawStmt} {ss : List RawStmt} (h : t ∈ ss) :
    stmtPayment t ≤ peaks hoistLoops ss + listCount ss :=
  Nat.add_le_add (peaks_le.mp (Nat.le_refl _) t h) (mem_le h).1

/-- A statement costs no less than those in its blocks. -/
private theorem nested {s t : RawStmt} {b : List RawStmt} (hb : b ∈ s.blocks) (ht : t ∈ b) :
    stmtPayment t ≤ stmtPayment s :=
  Nat.le_trans (listed ht)
    (Nat.add_le_add ((peak_le.mp (Nat.le_refl _)).2 b hb) (block_le hb).1)

/-- **From a statement to one in its blocks**, at any scopes; the clauses of a `try` included. -/
theorem nested_stays {s t : RawStmt} {b : List RawStmt} (hb : b ∈ s.blocks) (ht : t ∈ b) :
    Stays payment (.stmt t) sc' (payment (.stmt s) sc) := stays (nested hb ht)

/-- From a block to its statements. -/
theorem block_stays (ss : List RawStmt) (sc : ElabScope) : ∀ t ∈ ss,
    Stays payment (.stmt t) {sc with top := false} (payment (.stmt (.block ss)) sc) :=
  fun _ ht => stays (nested (s := .block ss) (.head _) ht)

/-- From a conditional to the statements of its branches. -/
theorem branch_stays (c : RawExpr) (t e : List RawStmt) (sc : ElabScope) : ∀ s, s ∈ t ∨ s ∈ e →
    Stays payment (.stmt s) {sc with top := false} (payment (.stmt (.ite c t e)) sc) :=
  fun _ hs => stays (hs.elim (nested (s := .ite c t e) (.head _))
    (nested (s := .ite c t e) (.tail _ (.head _))))

/-- From a lowered loop to the statements of its body. -/
theorem body_stays (a : RawLoopSpec) (c : RawExpr) (ss : List RawStmt) (sc : ElabScope) : ∀ t ∈ ss,
    Stays payment (.stmt t) {sc with top := false} (payment (.stmt (.loop a c ss)) sc) :=
  fun _ ht => stays (nested (s := .loop a c ss) (.head _) ht)

/-- From `checked { … }` to its statements. -/
theorem checked_stays (o : OFMode) (ss : List RawStmt) (sc : ElabScope) : ∀ t ∈ ss,
    Stays payment (.stmt t) {sc with overflow := some o, top := false}
      (payment (.stmt (.checked o ss)) sc) :=
  fun _ ht => stays (nested (s := .checked o ss) (.head _) ht)

/-! ## `unchecked` -/

/-- The wrapping rewrite of an expression does not raise its charge. -/
theorem uncheck_powers (e out : RawExpr) (h : e.uncheck = .ok out) :
    hoistLoops out ≤ hoistLoops e := by
  refine mapM_potential hoistWeights _ (fun a b hab => ?_) e out h
  obtain ⟨mid, hm, hab⟩ := RankPotential.bind_ok hab
  refine Nat.le_trans ?_
    (UncheckedNegationEntryV2.foldConst_output_potential hoistWeights rfl rfl a mid hm)
  cases mid <;> simp only [] at hab <;> cases hab <;> try exact Nat.le_refl _
  rename_i op a b
  cases op <;> simp only [exprPotential, hoistWeights] <;> omega

/-- A bound on the statement's own expressions is kept: each comes from the source. -/
private theorem uncheck_exprs {s out : RawStmt} {m : Nat} (h : s.mapExprsM RawExpr.uncheck = .ok out)
    (low : ∀ e ∈ s.exprs, hoistLoops e ≤ m) : ∀ e ∈ out.exprs, hoistLoops e ≤ m := fun e he => by
  obtain ⟨a, ha, same | run⟩ := RawStmt.mapExprsM_origin _ s out h e he
  · exact same ▸ low a ha
  · exact Nat.le_trans (uncheck_powers a e run) (low a ha)

private theorem uncheck_all {es out : List RawExpr} {m : Nat} (h : es.mapM RawExpr.uncheck = .ok out)
    (low : ∀ e ∈ es, hoistLoops e ≤ m) : ∀ e ∈ out, hoistLoops e ≤ m :=
  uncheck_exprs (s := .eval es) (out := .eval out) (by simp only [RawStmt.mapExprsM, h]; rfl) low

private theorem uncheck_option {e out : Option RawExpr} {m : Nat} (h : e.mapM RawExpr.uncheck = .ok out)
    (low : ∀ a ∈ e.toList, hoistLoops a ≤ m) : ∀ b ∈ out.toList, hoistLoops b ≤ m :=
  uncheck_exprs (s := .ret e) (out := .ret out) (by simp only [RawStmt.mapExprsM, h]; rfl) low

attribute [local irreducible] RawExpr.uncheck

private theorem uncheck_peaks (n : Nat) : ∀ ss, CalleeKernel.listWeight ss = n → ∀ out m,
    uncheckStmts ss = .ok out → peaks hoistLoops ss ≤ m → peaks hoistLoops out ≤ m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro (_ | ⟨s, ss⟩) rfl out m h low
    · rw [uncheckStmts.eq_def] at h; cases h; exact low
    obtain ⟨hs, htail⟩ := Nat.max_le.mp low
    have rest {b out : List RawStmt} (h : uncheckStmts b = .ok out)
        (hb : CalleeKernel.listWeight b < CalleeKernel.stmtWeight s + CalleeKernel.listWeight ss)
        (low : peaks hoistLoops b ≤ m) : peaks hoistLoops out ≤ m := ih _ hb b rfl out m h low
    clear ih low
    have pos := CalleeKernel.stmtWeight_pos s
    obtain ⟨own, blocks⟩ := peak_le.mp hs
    rw [uncheckStmts.eq_def] at h
    cases s <;> try cases ‹OFMode›
    all_goals first
      | (cases h; done)
      | (obtain ⟨s', head, h⟩ := RankPotential.bind_ok h
         obtain ⟨ss', run, h⟩ := RankPotential.bind_ok h; cases h
         exact Nat.max_le.mpr ⟨peak_le.mpr ⟨uncheck_exprs head own,
           RawStmt.mapExprsM_blocks _ _ s' head ▸ blocks⟩, rest run (by omega) htail⟩)
      | (simp only [pure_bind] at h
         repeat' (obtain ⟨_, _, next⟩ := RankPotential.bind_ok h; clear h; have h := next; clear next)
         cases h
         refine Nat.max_le.mpr ⟨peak_le.mpr ?_, rest ‹uncheckStmts ss = .ok _› (by omega) htail⟩
         clear hs htail
         simp only [CalleeKernel.stmtWeight, RawStmt.blocks, RawStmt.exprs,
           List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
           implies_true, and_true, true_and] at *
         have num (n : Nat) : exprPotential hoistWeights (.num n) = 0 := rfl
         grind [→ uncheck_powers, uncheck_all, uncheck_option])

/-- From `unchecked { … }` to its rewritten statements. -/
theorem unchecked_stays (ss body : List RawStmt) (sc : ElabScope) (h : uncheckStmts ss = .ok body) :
    ∀ t ∈ body, Stays payment (.stmt t) {sc with unchecked := true, top := false}
      (payment (.stmt (.unchecked ss)) sc) := fun _ ht => stays <|
  Nat.le_trans (listed ht) (Nat.add_le_add (uncheck_peaks _ ss rfl body _ h (Nat.le_refl _))
    (Nat.le_of_eq (uncheckStmts_loopCount ss body h)))

/-! ## Requests of the hoister -/

/-- A hoisted value is charged no more than its source. This is assumed here, not proved. -/
def OutputsKeep (R : RawExpr → RawExpr → Prop) : Prop := ∀ a a', R a a' → hoistLoops a' ≤ hoistLoops a

variable {R : RawExpr → RawExpr → Prop}

theorem output_powers (keep : OutputsKeep R) {a b : RawExpr} (h : Output R a b) :
    hoistLoops b ≤ hoistLoops a := by
  rcases h with ⟨x, rfl⟩ | h
  · exact Nat.zero_le _
  · exact keep a b h

/-- Reduce the charge of a concrete statement to those of its variables. -/
local macro "charge" : tactic => `(tactic| (
  simp only [payment, stmtPayment, peak, peaks, most, RawStmt.exprs, RawLoopSpec.exprs, Option.toList,
    stmtCount, listCount, hoistLoops, exprPotential, exprPotentials, free, ne_eq, reduceCtorEq,
    not_false_eq_true, List.nil_append, List.flatMap_nil] at *
  try omega))

/-- **The hoist of a power**: no statement of its block is charged more than `a ** b`, though the
block holds a source loop, for operands charged no more than `a` and `b`. -/
theorem power_payment {T : RawTy} {r i : String} {a b a' b' : RawExpr} {s : RawStmt}
    (ha : hoistLoops a' ≤ hoistLoops a) (hb : hoistLoops b' ≤ hoistLoops b)
    (hs : s ∈ powerBlock T r i a' b') :
    stmtPayment s ≤ hoistLoops (.binop .pow a b) := by
  have lit := bytesLit_potential_le hoistWeights ((encodePanic 0x11).map UInt8.toNat)
  unfold powerBlock at hs
  generalize RawExpr.bytesLit ((encodePanic 0x11).map UInt8.toNat) = panic at hs lit
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  suffices peak hoistLoops s ≤ max (hoistLoops a) (hoistLoops b) ∧ stmtCount s ≤ 1 by
    unfold stmtPayment; simp only [hoistLoops, exprPotential, free] at *; omega
  rcases hs with rfl | rfl <;> refine ⟨?_, by simp only [stmtCount, listCount]; omega⟩ <;>
    simp only [peak, peaks, most, RawStmt.exprs, RawLoopSpec.exprs, Option.toList, hoistLoops,
      exprPotential, free, ne_eq, reduceCtorEq, not_false_eq_true, List.nil_append,
      List.flatMap_nil, Nat.max_le] at * <;>
    repeat' first | apply And.intro | omega

/-- `power_payment` in the form of `Stays`, at operands that `Requests` admits. -/
theorem power_stays (keep : OutputsKeep R) (T : RawTy) (r i : String) {a b a' b' : RawExpr}
    (ha : Output R a a') (hb : Output R b b') : ∀ s ∈ powerBlock T r i a' b',
    Stays payment (.stmt s) sc' (payment (.hoist (.binop .pow a b)) sc) :=
  fun _ hs => stays (power_payment (output_powers keep ha) (output_powers keep hb) hs)

/-- **Every statement that a structural node writes itself**. -/
theorem generated_stays (keep : OutputsKeep R) {e : RawExpr} {s : RawStmt} (h : Generated R e s) :
    Stays payment (.stmt s) sc' (payment (.hoist e) sc) := by
  cases h with
  | power T r i ha hb hs => exact power_stays (sc := sc) keep T r i ha hb s hs
  | shortCircuit x short h hs =>
    refine stays ?_
    have := keep _ _ h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · charge
    · split <;> charge
  | ternary T x h hs =>
    refine stays ?_
    have := keep _ _ h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> charge
  | assign h => refine stays ?_; have := output_powers keep h; charge
  | opAssign op l r => refine stays ?_; charge

/-- An operand is charged no more than its expression. -/
theorem operand_powers {e a : RawExpr} (h : a ∈ operands e) : hoistLoops a ≤ hoistLoops e := by
  cases e <;> simp only [operands, List.mem_cons, List.not_mem_nil, or_false] at h
  all_goals rcases h with rfl | rfl | rfl <;> simp only [hoistLoops, exprPotential] <;> omega

/-- **Every request in `Requests`**, at any scopes. -/
theorem requests_stays (keep : OutputsKeep R) {e : RawExpr} {i : Call} (h : Requests C R e i) :
    Stays payment i sc' (payment (.hoist e) sc) := by
  induction h with
  | call => exact .inr rfl
  | named f ns args =>
    refine stays ?_
    have := named_selection_potential hoistWeights ((C.structFields f).map (·.1)) ns args
    charge
  | operand ha _ ih => exact stays (Nat.le_trans (stays_nat_iff.mp ih) (operand_powers ha))
  | generated g => exact generated_stays keep g

/-- `peak` bounds no more than the landed list of all nested expressions. -/
private theorem peak_deep (w : ExprWeights) (n : Nat) : ∀ s, CalleeKernel.stmtWeight s = n →
    peak (exprPotential w) s ≤ exprPotentials w (s.flatMapDeep RawStmt.exprs) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rintro s rfl
    rw [RawStmt.flatMapDeep_eq]
    refine peak_le.mpr ⟨fun e he => argument_le w (List.mem_append_left _ he), fun b hb =>
      peaks_le.mpr fun t ht => Nat.le_trans
        (ih _ (Nat.lt_of_le_of_lt (mem_le ht).2.2 (block_le hb).2.2) t rfl) ?_⟩
    exact potentials_le w _ _ fun e he => argument_le w (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨b, hb, List.mem_flatMap.mpr ⟨t, ht, he⟩⟩))

/-- **The hoist of a slice copy**: no statement of its body, which holds up to two nested source
loops, is charged more than the call. The statements `pre` that open the slice are not covered. -/
theorem slice_copy_stays [FreshNames] {t : String} {view : RawExpr} {v : SliceView}
    {pre : List RawStmt} (opened : inlineSliceOpen t view = .ok (v, pre)) (T : RawTy)
    (L j r : String) (E : Ty) (ws : List (String × Nat)) {scope : ElabScope} {st st' : ECtx × Nat}
    {m m' : CallMemo} {copy : List RawStmt}
    (run : sliceElementCopy E ws (.index (.name v.base) (sliceAdd v.off (.name j)))
      (.index (.name r) (.name j)) scope st m = .ok ((copy, st'), m')) :
    ∀ s ∈ sliceCopyBody v T L j r copy,
      Stays payment (.stmt s) sc' (payment (.hoist (.call "#sliceCopy" [view])) sc) := fun s hs => by
  have low := sliceCopyBody_member_budget_lt hoistWeights rfl rfl rfl rfl rfl (by decide)
    t view v pre opened T L j r E ws scope st st' m m' copy run s hs
  have : peak hoistLoops s ≤ _ := peak_deep hoistWeights _ s rfl
  refine stays ?_
  show peak hoistLoops s + stmtCount s ≤ exprPotential hoistWeights _
  omega

/-- From a statement to what hoisting one of its prepared expressions requests, where the passes
that lead from `s` to `s'` do not raise the maximum. -/
theorem own_stays (keep : OutputsKeep R) {s s' : RawStmt}
    (passes : peak hoistLoops s' ≤ peak hoistLoops s)
    {e : RawExpr} (he : e ∈ s'.exprs) {i : Call} (h : Requests C R e i) :
    Stays payment i sc' (payment (.stmt s) sc) := stays <|
  Nat.le_trans (stays_nat_iff.mp (requests_stays (sc := sc) keep h)) <|
    Nat.le_trans ((peak_le.mp passes).1 e he) (Nat.le_add_right _ _)

/-! ## Loop lowering -/

variable [FreshNames]

/-- **The payment**: `payment` drops strictly from a source loop to every statement that its
prepared form is lowered to. Lowering leaves fewer source loops and does not raise the maximum. -/
theorem loop_drops {Γ : ECtx} {s s' : RawStmt} {ss : List RawStmt} (source : sourceLoop s = true)
    (keep : PassesKeep C hoistLoops sc Γ s) (prep : LoopPrepared C sc Γ s s') (low : Lowers sc s' ss) :
    ∀ t ∈ ss, WellFoundedRelation.rel (payment (.stmt t) sc) (payment (.stmt s) sc) := by
  intro t ht
  have high := Nat.le_trans (lowers_peak powers_terms low t ht) (keep s' prep)
  obtain ⟨_, _, h₁, h₂, h₃⟩ := prep
  obtain ⟨_, _, _, _, run⟩ := low
  have control : s'.control = s.control :=
    (bytes_control h₃).trans ((mapExprs_control h₂).trans (mapExprs_control h₁))
  have count : stmtCount s' = stmtCount s := by rw [← controlCount_eq, control, controlCount_eq]
  have root : rootCount s' = 1 := by
    cases s <;> cases s' <;> first | rfl | (cases control; done) | (cases source; done)
  have few := lowerLoops_single_count none s' sc _ _ _ _ ss run
  show stmtPayment t < stmtPayment s
  have : stmtCount t ≤ listCount ss := (mem_le ht).1
  unfold stmtPayment; omega

/-- A raw `for` initializer can retain a source loop. The strict count decrease in
`loop_drops` suffices even here, where the output count is positive. -/
theorem initializer_survives (sc : ElabScope) :
    let inner := RawStmt.whileLoop {} (.bool false) []
    let src := RawStmt.forLoop {} [inner] none [] []
    let out := RawStmt.block [inner, .loop {} (.bool true) []]
    Lowers sc src [out] ∧ stmtCount out = 1 ∧ stmtCount src = 2 := by
  dsimp only
  refine ⟨⟨([], 0), {}, ([], 0), {}, ?_⟩, rfl, rfl⟩
  simp [lowerLoops, LowerKernel.fixed.1, LowerKernel.fixed.2.1, LowerKernel.fixed.2.2,
    LowerKernel.listStep, LowerKernel.stmtStep, LowerKernel.loopStep, LowerKernel.loopFinish]
  rfl

/-! ## Between two other components -/

section Middle
variable {α : Type} [WellFoundedRelation α] {c : Call → ElabScope → α} {i : Call} {m : α} {n : Nat}

omit [FreshNames] in
/-- Behind a component `c` that does not rise, `payment` need not rise either. -/
theorem middle_stays (first : Stays c i sc m) (second : Stays payment i sc n) :
    Stays (pair c payment) i sc (m, n) := by
  rcases second with second | second
  · exact .inl (rel_iff.mpr (.of_stays first second))
  · exact first.imp (fun first => rel_iff.mpr (.first first))
      fun first => by simp only [pair, first, second]

omit [FreshNames] in
/-- Behind a component `c` that does not rise, a drop of `payment` is enough. -/
theorem middle_drops (first : Stays c i sc m) (second : payment i sc < n) :
    WellFoundedRelation.rel (pair c payment i sc) (m, n) := rel_iff.mpr (.of_stays first second)

/-- **The field `loop` of `StmtBounds`** with `payment` between a component `c` that does not rise
at the loop and any last part `q`, the landed potential included. -/
theorem loop_field (q : Call → ElabScope → Nat) (s s' : RawStmt) (Γ : ECtx) (sc : ElabScope)
    (ss : List RawStmt) (keep : PassesKeep C hoistLoops sc Γ s)
    (first : LoopPrepared C sc Γ s s' → Lowers sc s' ss →
      ∀ t ∈ ss, Stays c (.stmt t) sc (c (.stmt s) sc)) :
    sourceLoop s = true → LoopPrepared C sc Γ s s' → Lowers sc s' ss → ∀ t ∈ ss,
      WellFoundedRelation.rel (pair (pair c payment) q (.stmt t) sc)
        (pair (pair c payment) q (.stmt s) sc) :=
  StatementLexLift.Stmt.loop s s' Γ sc ss fun source prep low t ht =>
    .first (middle_drops (first prep low t ht) (loop_drops source keep prep low t ht))

end Middle

/-! ## A request that raises it -/

section Push
omit [FreshNames]

/-- What the raw `.pushOpAssign op b r` arm in `elabStmtPWith` elaborates inside `unchecked`, for an
operator other than `+`, `-` and `*`: `b.push(0 op r);`. -/
def pushed (op : BinOp) (b r : RawExpr) : RawStmt := .call (.field b "push") [.binop op (.num 0) r]

/-- **The raw unchecked `.pushOpAssign .pow b r` fallback raises the component**, unless `b` is charged more than `r`:
the rewrite of `unchecked` keeps the operator of this statement, and the power it stands for is
written only in the request. The request costs `max (hoistLoops b) (hoistLoops r + 1)`, so the weakest
correction is to charge the statement that much, that is, for `0 ** r` in place of `r`. That lowering
a loop keeps such a charge is not proved here. No loop follows in production, which does not
expand a power inside `unchecked`; `Requests` does not record that. -/
theorem push_power_raises (b r : RawExpr) :
    stmtPayment (pushed .pow b r) = max (hoistLoops b) (hoistLoops r + 1) ∧
    (hoistLoops b ≤ hoistLoops r →
      stmtPayment (.pushOpAssign .pow b r) < stmtPayment (pushed .pow b r)) := by
  unfold pushed
  constructor
  · charge
  · intro h; charge

/-- The synthetic expression in `pushed` does not raise the charge for other operators.
Production handles addition, subtraction and multiplication separately. -/
theorem push_other_stays (op : BinOp) (other : op ≠ .pow) (b r : RawExpr) :
    Stays payment (.stmt (pushed op b r)) sc' (payment (.stmt (.pushOpAssign op b r)) sc) := by
  have := free.2.2.2.2.2.2.2 op other
  refine stays ?_
  unfold pushed; charge

/-- **No other charge `g` of expressions in place of `hoistLoops` helps**: if it pays for the block of
every power and charges a comparison no less than its right operand, the request costs more than
the statement wherever `b` is charged no more than `r`. -/
theorem push_power_obstruction (g : RawExpr → Nat) (right : ∀ a b, g b ≤ g (.binop .lt a b))
    (paid : ∀ T r i a b, ∀ s ∈ powerBlock T r i a b, peak g s + stmtCount s ≤ g (.binop .pow a b))
    {b r : RawExpr} (h : g b ≤ g r) :
    peak g (.pushOpAssign .pow b r) + stmtCount (.pushOpAssign .pow b r) <
      peak g (pushed .pow b r) + stmtCount (pushed .pow b r) := by
  have block := paid (.named "uint") "r" "i" (.num 0) r _ (.tail _ (.head _))
  have one : 1 ≤ g (.binop .pow (.num 0) r) := Nat.le_trans (Nat.le_add_left 1 _) block
  have body := (peak_le.mp (Nat.le_sub_of_add_le (b := 1) block)).2 _ (.tail _ (.head _))
  have loop := (peak_le.mp (peaks_le.mp body _ (.tail _ (.tail _ (.head _))))).1
    (.binop .lt (.name "i") r) (by simp [RawStmt.exprs])
  have := right (.name "i") r
  simp only [pushed, peak, most, RawStmt.exprs, stmtCount]
  omega

end Push

-- A weight of statements alone rises: the block of `2 ** x` holds a source loop.
example : (powerBlock (.named "uint") "r" "i" (.num 2) (.name "x")).map stmtCount = [0, 1] ∧
    hoistLoops (.binop .pow (.num 2) (.name "x")) = 1 := ⟨rfl, rfl⟩
-- `while (x ** (y ** z) < 9) { do {} while (b); }` is charged two for its powers and two for its loops.
example : stmtPayment (.whileLoop {} (.binop .lt (.binop .pow (.name "x")
    (.binop .pow (.name "y") (.name "z"))) (.num 9)) [.doWhile {} [] (.name "b")]) = 4 := by decide

/-- info: 'Solidity.ElabKnotLaws.RankClosed.LoopPayment.loop_drops' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms loop_drops
/-- info: 'Solidity.ElabKnotLaws.RankClosed.LoopPayment.power_stays' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms power_stays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.LoopPayment.requests_stays' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms requests_stays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.LoopPayment.slice_copy_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms slice_copy_stays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.LoopPayment.unchecked_stays' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms unchecked_stays
/-- info: 'Solidity.ElabKnotLaws.RankClosed.LoopPayment.loop_field' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms loop_field
/-- info: 'Solidity.ElabKnotLaws.RankClosed.LoopPayment.push_power_obstruction' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms push_power_obstruction

end Solidity.ElabKnotLaws.RankClosed.LoopPayment
