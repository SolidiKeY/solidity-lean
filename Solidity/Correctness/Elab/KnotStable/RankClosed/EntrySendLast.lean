import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementCore
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementSend
import Solidity.Correctness.Elab.KnotStable.RankClosed.EntryStatementTry
import Solidity.Correctness.Elab.KnotStable.RankClosed.RaisedStatementCore
import Solidity.Correctness.Elab.KnotStable.RankClosed.ReasonTrailing

/-!
# A last component that drops at the all-gas send

`EntryStatementSend.final` needs `Fits` for its last component `refined C`, and `write_fails`,
`body_fails` and `operand_fails` there refute the descent without it. This file adds to a base `t` at
every statement: `sent C g t` is `t` and `extra C g`, which is one more than `g` at the largest `size` of a
send in the statement. `size` reads the operands as written, and no scope.

* `last`: `sent C g t` drops strictly at the four sites of `EntryStatementSend.Arm`, without `Fits`, for
  every contract, scope and `FreshNames`. Asked are `Capped C t g` and that hoisted values weigh no more
  than their sources (`Within`). `capped_landed` has three bases. The reason is `prepared_size`: `size`
  bounds each operand after the four passes. `write_drops` is for any prepared target.
* `descends`: the rank with `sent` last then descends there, under the hypotheses of
  `EntryStatementSend.descends` for the first two components. `HeadPaid` stays one of them. As there, the
  writes of a declaration are for a name as target; `sendWrite` and `sendNested` of `Own` have no such guard.
* The addition does not rise to a statement of a block (`nested_extra`), in the unchecked rewrite, for a
  monotone `g` (`unchecked_extra`), or in loop preparation (`prepared_extra`) and lowering (`lowered_extra`).
  Where the base drops, `sent` then drops, in any scope (`carries`, `loop_drops`), also to a call
  without a send (`carries_sendless`). Where the base does not drop, an earlier component has to.
* From a call to a send `sent` can rise (`entry_rises`), so at the entry to a body an earlier component has
  to drop. `ElabV3.weightedRank_body` gives that for any potential below the rank of the scope.

No final rank is defined, and `Solidity.Goals.elabKernelTotal` stays open.
-/
namespace Solidity.ElabKnotLaws.RankClosed.EntrySendLast
open Semantics ElabV2 ElabAgree ElabAgree.StmtDecreases LoopPreparationPeak
open ElabAgree.HoistCallTailDecreases (Requests)
open DispatchReserve (value)
open ElabCallHeight (height heights)
open EntryStatementSend (Arm Meets OutputsKeep HeadPaid priced rank)
open EntryStatementTry (arity arities)
open FreshCallValue (refined)
open LoopCodings (most most_le)
open RankPotential (Within weight weights potential weight_pos)

/-- Read private names of another file as `their.name`, instead of copying them. -/
local elab "from_file " file:ident space:ident ids:ident* : command =>
  Lean.Elab.Command.modifyScope fun s => { s with openDecls := ids.toList.map (fun id =>
    Lean.OpenDecl.explicit (`their ++ id.getId) (Lean.mkPrivateNameCore
      (`Solidity.Correctness.Elab.KnotStable.RankClosed ++ file.getId)
      (`Solidity.ElabKnotLaws.RankClosed ++ space.getId ++ id.getId))) ++ s.openDecls }
-- A pass that keeps a measure at each node keeps it at the whole; `arity` is such a measure.
from_file LoopPreparationPeak LoopPreparationPeak mapMFuel_keep
from_file EntryStatementTry EntryStatementTry constructors
from_file EntryStatementSend EntryStatementSend receive_declared

variable {C : Contract} {R : RawExpr → RawExpr → Prop} {T : Option RawTy} {x r a x' r' a' e : RawExpr}
  {sc sc' : ElabScope} {Γ : ECtx} {i j : Call} {s s' : RawStmt} {full : Bool}
  {g : Nat → Nat} {t : Call → ElabScope → Nat}

/-! ## The addition -/
/-- The operands of a send, its target included, as one tuple. -/
def operands : RawStmt → List RawExpr
  | .send _ x r a _ => [.tuple [x, r, a]]
  | _ => []
/-- A bound on the potential of what a send asks for, read off its operands `e` as written. -/
def size (C : Contract) (e : RawExpr) : Nat :=
  (EntryStatementTry.level C + arity e) * (2112 * height e + 110) + 1
/-- **The addition**: at a statement, one more than `g` at the largest `size` of a send in it. -/
def extra (C : Contract) (g : Nat → Nat) (s : RawStmt) : Nat :=
  most (fun e => g (size C e) + 1) (s.flatMapDeep operands)
/-- **The last component** on the base `t`. It adds nothing at a hoist or a `.callRet`. -/
def sent (C : Contract) (g : Nat → Nat) (t : Call → ElabScope → Nat) : Call → ElabScope → Nat
  | .stmt s, sc => t (.stmt s) sc + extra C g s
  | i, sc => t i sc
/-- Not a statement that holds a call statement, a `try` or a send, at any depth. -/
def Silent (i : Call) : Prop := ∀ s, i = .stmt s → ∀ (α : Type) (f : RawStmt → List α),
  (∀ s, ¬ RaisedStatementEffects.Calling s → f s = []) → s.flatMapDeep f = []
/-- **What is asked of the base**: at every silent call, so at each site, `g` of the potential bounds it. -/
def Capped (C : Contract) (t : Call → ElabScope → Nat) (g : Nat → Nat) : Prop :=
  ∀ i sc n, Silent i → potential C i sc ≤ n → t i sc ≤ g n

theorem sent_sendless (none : ∀ s, i = .stmt s → s.flatMapDeep operands = []) :
    sent C g t i sc = t i sc := by
  cases i <;> first | rfl | (rw [sent, extra, none _ rfl]; rfl)
theorem sent_silent (h : Silent i) : sent C g t i sc = t i sc :=
  sent_sendless fun s eq => h s eq _ operands fun s h => by
    cases s <;> first | rfl | exact absurd trivial h
theorem extra_send : extra C g (.send T x r a full) = g (size C (.tuple [x, r, a])) + 1 := by
  simp [extra, RawStmt.flatMapDeep_eq, RawStmt.blocks, operands, most]
/-- **A silent call drops from a send** if its potential is at most the `size` of the operands. -/
theorem below_send (cap : Capped C t g) (h : Silent i)
    (low : potential C i sc' ≤ size C (.tuple [x, r, a])) :
    sent C g t i sc' < sent C g t (.stmt (.send T x r a full)) sc := by
  have := cap i sc' _ h low
  rw [sent_silent h, sent, extra_send]; omega
/-- The bases at hand: `refined C`, `ReasonTrailing.trailing C` and `EntryStatementTry.tried C`. -/
theorem capped_landed (C : Contract) : Capped C (refined C) (4 * ·) ∧
    Capped C (ReasonTrailing.trailing C) (12 * · + 2) ∧ Capped C (EntryStatementTry.tried C) (4 * ·) := by
  have low (i sc n) (h : potential C i sc ≤ n) : refined C i sc ≤ 4 * n :=
    Nat.le_trans (FreshCallValue.refined_le i sc) (Nat.mul_le_mul_left 4 h)
  refine ⟨fun i sc n _ => low i sc n, fun i sc n _ h => ?_, fun i sc n silent h => ?_⟩
  · have := low i sc n h; have := ReasonTrailing.level_le i
    simp only [ReasonTrailing.trailing]; omega
  · cases i with
    | stmt s =>
      rw [EntryStatementTry.tried, EntryStatementTry.deep_quiet (silent s rfl _ _ fun s h => by
        cases s <;> first | rfl | exact absurd trivial h), Nat.add_zero]
      exact low _ sc n h
    | _ => exact low _ sc n h

/-! ## What the passes leave of the operands -/
/-- Putting named arguments in order raises no `arity`: it succeeds only on one name per parameter. -/
theorem order_arity {funs : List (Name × FunDecl)} : Keeps arity (RawExpr.orderNamed funs) := by
  refine fun e out run => their.mapMFuel_keep their.constructors ?_ _ e out run
  intro a b run
  cases a <;> simp only [] at run
  case named f ns as =>
    split at run <;> try (cases run; exact Nat.le_refl _)
    rename_i d _
    simp only [pure_bind] at run
    split at run <;> try cases run
    rename_i few
    split at run <;> cases run
    have pick : arities ((d.params.map (·.1)).map fun p => (lookupBy p (ns.zip as)).getD (.num 0)) ≤
        arities as := by
      have mem {b} : ∀ {bs}, b ∈ bs → arity b ≤ arities bs := by
        intro bs h; induction h <;> simp only [arities] <;> omega
      generalize d.params.map (·.1) = ps
      induction ps with
      | nil => exact Nat.zero_le _
      | cons p ps ih =>
        refine Nat.max_le.mpr ⟨?_, ih⟩
        dsimp only
        cases found : lookupBy p (ns.zip as) with
        | none => simp [arity]
        | some b => exact mem (List.of_mem_zip (lookupBy_eq_some_mem found)).2
    simp only [Bool.and_eq_true, beq_iff_eq] at few
    simp only [arity, List.length_map] at *; split <;> omega
  all_goals (repeat' first | simp only [pure_bind] at run | split at run) <;> cases run <;>
    first | exact Nat.le_refl _ | (simp only [arity, arities]; omega)
/-- The passes at a send are the passes at its assignment form, which counts the target. -/
theorem untyped [FreshNames] (prep : Prepared C sc Γ (.send T x r a full) (.send T x' r' a' full)) :
    Prepared C sc Γ (.send none x r a full) (.send none x' r' a' full) := by
  have step {F : RawExpr → Except String RawExpr} {x r a s}
      (run : (RawStmt.send T x r a full).mapExprsM F = .ok s) : ∃ x' r' a',
        s = .send T x' r' a' full ∧
          (RawStmt.send none x r a full).mapExprsM F = .ok (.send none x' r' a' full) := by
    obtain ⟨_, h₁, run⟩ := bind_ok run; obtain ⟨_, h₂, run⟩ := bind_ok run
    obtain ⟨_, h₃, ⟨⟩⟩ := bind_ok run
    exact ⟨_, _, _, rfl, by simp only [RawStmt.mapExprsM, h₁, h₂, h₃]; rfl⟩
  obtain ⟨_, _, _, order, fn, bytes, narrow⟩ := prep
  obtain ⟨_, _, _, rfl, h₁⟩ := step order; obtain ⟨_, _, _, rfl, h₂⟩ := step fn
  obtain ⟨_, mid, ⟨⟩⟩ := bind_ok bytes; obtain ⟨_, _, _, rfl, h₃⟩ := step mid
  obtain ⟨_, _, _, eq, h₄⟩ := step narrow
  cases eq
  exact ⟨_, _, _, h₁, h₂, by rw [bytesStmt, h₃]; rfl, h₄⟩
/-- **Every prepared operand weighs less than the `size` of the operands as written**, the target included,
at every contract, scope and typing context. -/
theorem prepared_size [FreshNames] (prep : Prepared C sc Γ (.send T x r a full) (.send T x' r' a' full)) :
    ∀ e ∈ [x', r', a'], weight C e < size C (.tuple [x, r, a]) := by
  intro e he
  obtain ⟨s₁, s₂, s₃, h₁, h₂, h₃, h₄⟩ := untyped prep
  have few := EntryStatementTry.arity_kept h₁ ⟨s₁, s₂, s₃, h₁, h₂, h₃, h₄⟩ he
  have heavy := (EntryStatementTry.weight_height (C := C)).1 e few
  have tall := ElabV3.fnStmt_bytes_narrow_weighted_height_fresh C _ _ _ _ _ _ _ _ h₂ h₃ h₄
  have := ElabCallHeight.mem_height_le he
  obtain ⟨_, k₁, h₁⟩ := bind_ok h₁; obtain ⟨_, k₂, h₁⟩ := bind_ok h₁; obtain ⟨_, k₃, ⟨⟩⟩ := bind_ok h₁
  have := order_arity _ _ k₁; have := order_arity _ _ k₂; have := order_arity _ _ k₃
  have := ElabV3.orderNamed_height _ _ _ k₁; have := ElabV3.orderNamed_height _ _ _ k₂
  have := ElabV3.orderNamed_height _ _ _ k₃
  refine Nat.lt_succ_of_le (Nat.le_trans heavy (Nat.mul_le_mul ?_ ?_)) <;>
    simp only [RawStmt.exprs, arity, arities, height, heights] at * <;> omega

/-! ## The four sites -/
/-- What hoisting an expression asks for is silent. -/
theorem request_silent (q : Requests C R e i) : Silent i := by
  induction q with
  | operand _ _ ih => exact ih
  | generated h => rintro _ ⟨⟩ _ _ none; exact RaisedStatementEffects.plain_none none (.generated h)
  | _ => exact nofun

section Sites
variable [FreshNames]
/-- **An outcome write drops**, for any prepared target, in the statement's scope and in a branch. -/
theorem write_drops (cap : Capped C t g)
    (prep : Prepared C sc Γ (.send T x r a full) (.send T x' r' a' full)) (b : Bool) (sc' : ElabScope) :
    sent C g t (.stmt (.assign x' (.bool b))) sc' < sent C g t (.stmt (.send T x r a full)) sc := by
  refine below_send cap ?_ ?_
  · rintro _ ⟨⟩ _ f none
    simp [RawStmt.flatMapDeep_eq, RawStmt.blocks, none _ (id : ¬ RaisedStatementEffects.Calling (.assign ..))]
  · have := prepared_size prep x' (.head _)
    have := RankPotential.charge_le (C := C) (sc := sc') (d := true) x'
    have := weight_pos (C := C) x'
    show 1 + max (max (RankPotential.charge C sc' true x') (max 1 0)) 0 ≤ _
    omega
/-- **The last component drops at every site of the arm**, for every contract, scope and `FreshNames`, if
the base is `Capped` and hoisted values weigh no more than their sources, whatever the operands are. -/
theorem last (cap : Capped C t g) (narrow : ∀ e v, R e v → Within C e v) :
    Arm C R T x r a sc fun i sc' => sent C g t i sc' < sent C g t (.stmt (.send T x r a true)) sc where
  operands Γ x' r' a' prep e he i q := by
    refine below_send cap (request_silent q) ?_
    have := prepared_size prep e (by rcases he with rfl | rfl <;> simp)
    exact Nat.le_trans (Try.request_le (TailLexLift.requests_mono narrow q))
      (Nat.le_trans (RankPotential.hoistCost_le e) (Nat.le_of_lt this))
  body Γ x' r' a' prep v out d found _ := by
    refine below_send cap nofun ?_
    have := prepared_size prep a' (by simp)
    have : weight C v ≤ weight C a' := narrow _ _ out
    simp only [potential, RankPotential.callCost, weights]
    rw [if_pos ⟨by decide, their.receive_declared found⟩]; omega
  write _ _ _ _ prep _ b := write_drops cap prep b _
  nested _ _ _ _ prep _ := write_drops cap prep false _
end Sites

/-! ## Where the addition does not rise -/
/-- **A drop of the base is kept** where the addition does not rise. -/
theorem carries (drop : t (.stmt s') sc' < t (.stmt s) sc) (low : extra C g s' ≤ extra C g s) :
    sent C g t (.stmt s') sc' < sent C g t (.stmt s) sc := Nat.add_lt_add_of_lt_of_le drop low
/-- **To a call without a send** every drop of the base is kept: a hoist, a `.callRet` or such a statement. -/
theorem carries_sendless (none : ∀ s, j = .stmt s → s.flatMapDeep operands = [])
    (drop : t j sc' < t i sc) : sent C g t j sc' < sent C g t i sc := by
  rw [sent_sendless none]
  cases i <;> first | exact drop | exact Nat.lt_of_lt_of_le drop (Nat.le_add_right _ _)
/-- **To a statement of a block** the addition does not rise. The scope is not read. -/
theorem nested_extra {b : List RawStmt} (hb : b ∈ s.blocks) (hs : s' ∈ b) : extra C g s' ≤ extra C g s :=
  RaisedStatementCore.nested_deep hb hs
/-- Wrapping arithmetic raises no `arity`. -/
theorem uncheck_arity : Keeps arity RawExpr.uncheck := by
  refine fun e out run => their.mapMFuel_keep their.constructors ?_ _ e out run
  intro a b run
  obtain ⟨mid, fold, run⟩ := bind_ok run
  have low : arity mid ≤ arity a := by
    rcases ElabHoist.foldConst_same_or_lit a mid fold with rfl | lit
    · exact Nat.le_refl _
    · unfold RawExpr.isLit at lit; split at lit <;> first | (cases lit; done) | simp [arity]
  refine Nat.le_trans ?_ low
  cases mid <;> cases run <;> exact Nat.le_refl _

/-- **Unchecked arithmetic does not raise the addition** at any statement of a rewritten list, for a
`g` that does not fall. -/
theorem unchecked_extra (mono : ∀ m n, m ≤ n → g m ≤ g n) {ss out : List RawStmt}
    (run : uncheckStmts ss = .ok out) : ∀ s' ∈ out, extra C g s' ≤ extra C g (.unchecked ss) := by
  refine RaisedStatementCore.uncheck_deep ?_ ss out run fun s hs =>
    nested_extra (s := .unchecked ss) List.mem_cons_self hs
  intro s s' run
  cases s
  case send T x r a full =>
    rw [uncheckStmts.eq_def] at run
    simp only [RawStmt.mapExprsM, bind_assoc, pure_bind] at run
    obtain ⟨_, hx, run⟩ := bind_ok run; obtain ⟨_, hr, run⟩ := bind_ok run
    obtain ⟨_, ha, run⟩ := bind_ok run; obtain ⟨_, _, ⟨⟩⟩ := bind_ok run
    refine Nat.max_le.mpr ⟨Nat.le_trans (Nat.succ_le_succ (mono _ _ (Nat.succ_le_succ (Nat.mul_le_mul ?_ ?_))))
      (Nat.le_max_left _ _), Nat.zero_le _⟩
    · have := uncheck_arity _ _ hx; have := uncheck_arity _ _ hr; have := uncheck_arity _ _ ha
      simp only [arity, arities]; omega
    · have := ElabV3.uncheck_height_le _ _ hx; have := ElabV3.uncheck_height_le _ _ hr
      have := ElabV3.uncheck_height_le _ _ ha
      simp only [height, heights]; omega
  all_goals
    try cases ‹OFMode›
    all_goals
      rw [uncheckStmts.eq_def] at run
      simp only [RawStmt.mapExprsM, bind_assoc, pure_bind] at run
      first
        | (cases run; done)
        | (repeat' (obtain ⟨_, _, next⟩ := bind_ok run; clear run; have run := next; clear next)
           cases run; exact Nat.zero_le _)

section Lowering
variable {f : RawStmt → List RawExpr} {xs : List RawExpr}
/-- Is it a call statement or a send? Lowering writes none, and takes none apart. -/
def isLeaf : RawStmt → Bool | .call .. | .send .. => true | _ => false
/-- A list that is empty at every other statement. -/
class Bare (f : RawStmt → List RawExpr) : Prop where
  none : ∀ s, isLeaf s = false → f s = []
instance : Bare operands := ⟨fun s h => by cases s <;> first | rfl | cases h⟩
/-- All that `f` lists in the statement is in `xs`. -/
private def Deep (f : RawStmt → List RawExpr) (xs : List RawExpr) (s : RawStmt) : Prop :=
  ∀ r ∈ s.flatMapDeep f, r ∈ xs
private def All (f : RawStmt → List RawExpr) (xs : List RawExpr) (ss : List RawStmt) : Prop :=
  ∀ s ∈ ss, Deep f xs s
private theorem deep_iff {s : RawStmt} :
    Deep f xs s ↔ (∀ r ∈ f s, r ∈ xs) ∧ ∀ b ∈ s.blocks, All f xs b := by
  rw [Deep, RawStmt.flatMapDeep_eq, List.forall_mem_append]
  simp only [All, Deep, List.mem_flatMap]
  grind
private theorem deep_bare [Bare f] {s : RawStmt} (h : isLeaf s = false) :
    Deep f xs s ↔ ∀ b ∈ s.blocks, All f xs b := by
  rw [deep_iff, Bare.none (f := f) s h]; exact and_iff_right nofun
private theorem keeps_nil : All f xs [] := nofun
private theorem keeps_cons {s : RawStmt} {ss : List RawStmt} :
    All f xs (s :: ss) ↔ Deep f xs s ∧ All f xs ss := List.forall_mem_cons
private theorem keeps_append {ss ts : List RawStmt} :
    All f xs (ss ++ ts) ↔ All f xs ss ∧ All f xs ts := List.forall_mem_append
from_file LoopCodings LoopCodings Obs obs_pure obs_bind obs_any obs_throw obs_outside
/-- Every statement, or list, that the lowering `x` returns has only `xs`. -/
private abbrev One (f : RawStmt → List RawExpr) (xs : List RawExpr) (x : LowerM (RawStmt × List Abrupt)) :=
  their.Obs x fun out => Deep f xs out.1
private abbrev Many (f : RawStmt → List RawExpr) (xs : List RawExpr)
    (x : LowerM (List RawStmt × List Abrupt)) := their.Obs x fun out => All f xs out.1
set_option hygiene false in
/-- A generated statement lists nothing new: it is made of flags and of parts of the loop. -/
local macro "fits" : tactic => `(tactic| (
  try unfold RawStmt.declBool
  try unfold RawStmt.setBool
  simp only [keeps_append, keeps_cons, keeps_nil, deep_bare, isLeaf, RawStmt.blocks, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, and_true, true_and, *]))
set_option hygiene false in
/-- Follow a continuation to calls of the one that `h` treats. -/
local macro "follow " h:ident : tactic => `(tactic| repeat' first
  | (with_reducible apply $h <;> fits)
  | (with_reducible apply their.obs_pure; fits)
  | (with_reducible apply their.obs_any; intro x)
  | split
  | extract_lets)
/-- `loopFinish` puts flags, the initialisation and the update around a lowered body, and an `if`
around the update where an exit may skip it. The flags and the `if` hold nothing of `f`. -/
private theorem finish_deep [FreshNames] [Bare f] {spec : RawLoopSpec} {c : RawExpr}
    {init upd : List RawStmt} (isDo : Bool) {bodyCall : LowerM (List RawStmt × List Abrupt)}
    (hi : All f xs init) (hu : All f xs upd) (hb : Many f xs bodyCall) :
    One f xs (LowerKernel.loopFinish spec c init upd isDo bodyCall) := by
  unfold LowerKernel.loopFinish
  with_reducible refine their.obs_any fun outer => their.obs_any fun unused => ?_
  with_reducible refine their.obs_bind hb fun out hbody => ?_
  split
  simp only at hbody
  extract_lets exits before iter cond heads returns ab' j2 j1 j0
  have h2 : ∀ before cond heads iter y, All f xs before → All f xs iter →
      One f xs (j2 before cond heads iter y) := by
    intro before cond heads iter y hb hi
    simp -zeta only [j2]
    extract_lets j3
    have h3 : ∀ before cond heads y, All f xs before → One f xs (j3 before cond heads y) := by
      intro before cond heads y hb
      simp -zeta only [j3]
      with_reducible refine their.obs_any fun fl => ?_
      extract_lets retX j5 j4
      have h5 : ∀ before heads y, All f xs before → One f xs (j5 before heads y) := by
        intro before heads y hb
        simp -zeta only [j5]
        extract_lets spec' w j7 j6
        have hw : Deep f xs w := (deep_bare rfl).mpr (List.forall_mem_singleton.mpr hi)
        clear_value w
        have h7 : ∀ before y, All f xs before → One f xs (j7 before y) := by
          intro before y hb
          simp -zeta only [j7]
          with_reducible refine their.obs_any fun unused => ?_
          extract_lets j9 j8
          have h9 : ∀ y, One f xs (j9 y) := fun y => their.obs_pure (by fits)
          clear_value j9; simp -zeta only [j8]; follow h9
        clear_value j7; simp -zeta only [j6]; follow h7
      clear_value j5; simp -zeta only [j4]; follow h5
    clear_value j3; follow h3
  clear_value j2
  have h1 : ∀ before cond heads iter y, All f xs before → All f xs iter →
      One f xs (j1 before cond heads iter y) := by intros; simp -zeta only [j1]; follow h2
  clear_value j1
  have h0 : ∀ before cond heads iter y, All f xs before → All f xs iter →
      One f xs (j0 before cond heads iter y) := by intros; simp -zeta only [j0]; follow h1
  clear_value j0
  simp only [before, iter]; follow h0
/-- A condition with an increment, moved into the body as `if (!c) break;`, adds nothing. -/
private theorem rewrite_deep [Bare f] {s : RawStmt} (h : LowerKernel.loopGuard s = true) (hs : Deep f xs s) :
    Deep f xs (LowerKernel.loopRewrite s) := by
  cases s <;> simp only [LowerKernel.loopGuard, LowerKernel.loopParts, Bool.false_and,
    Bool.false_eq_true] at h
  have body := (deep_iff.mp hs).2 _ List.mem_cons_self
  refine (deep_bare rfl).mpr fun b hb => List.mem_singleton.mp hb ▸ ?_
  fits
/-- The initialisation, the update and the body of a loop. -/
private theorem parts_deep [Bare f] {s : RawStmt} (hs : Deep f xs s) :
    All f xs (LowerKernel.loopParts s).2.2.1 ∧ All f xs (LowerKernel.loopParts s).2.2.2.1 ∧
      All f xs (LowerKernel.loopBody s) := by
  have blocks := (deep_iff.mp hs).2
  cases s <;> simp_all only [LowerKernel.loopParts, LowerKernel.loopBody, RawStmt.blocks, keeps_nil,
    List.forall_mem_cons, and_true]
/-- The induction over the lowering kernel: lists, statements, loops. -/
private theorem kernel_deep [FreshNames] [Bare f] (m : Nat) :
    (∀ ss, LowerKernel.listMeasure ss = m → All f xs ss → Many f xs (lowerList none ss)) ∧
    (∀ s, LowerKernel.stmtMeasure s = m → Deep f xs s → One f xs (lowerStmt none s)) ∧
    (∀ s, LowerKernel.loopMeasure s = m → Deep f xs s → One f xs (lowerLoop none s)) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    refine ⟨?_, ?_, ?_⟩
    · rintro ss rfl hn
      rw [LowerKernel.fixed.1]
      cases ss with
      | nil => exact their.obs_pure keeps_nil
      | cons s ss =>
        obtain ⟨h₁, h₂⟩ := keeps_cons.mp hn
        have ht := (ih _ (LowerKernel.list_tail_lt s ss)).1 ss rfl h₂
        simp only [LowerKernel.listStep]
        refine their.obs_bind ((ih _ (LowerKernel.list_head_lt s ss)).2.1 s rfl h₁) fun out h => ?_
        repeat' first
          | (with_reducible apply their.obs_pure; fits)
          | (with_reducible refine their.obs_bind ht fun out' h' => ?_)
          | (with_reducible apply their.obs_any; intro x)
          | split
    · rintro s rfl hn
      have hloop := (ih _ (LowerKernel.loop_phase_lt s)).2.2 s rfl hn
      have recL (b : List RawStmt) (h : LowerKernel.listMeasure b < LowerKernel.stmtMeasure s)
          (hb : All f xs b) : Many f xs (lowerList none b) := (ih _ h).1 b rfl hb
      rw [LowerKernel.fixed.2.1]
      cases s
      all_goals
        have whole := hn
        try simp only [deep_bare, isLeaf, RawStmt.blocks, List.forall_mem_cons, List.not_mem_nil,
          false_implies, implies_true, and_true] at hn
        simp only [LowerKernel.stmtStep, LowerKernel.stmtOutside, LowerKernel.stmtInside, bind_assoc,
          pure_bind, bind_pure]
      all_goals repeat' first
        | contradiction
        | with_reducible exact their.obs_pure whole
        | exact hloop
        | with_reducible exact their.obs_throw
        | with_reducible exact their.obs_any fun _ => their.obs_throw
        | (with_reducible apply their.obs_pure; fits; done)
        | (with_reducible refine their.obs_bind (recL _ (by
             simp only [LowerKernel.listMeasure, LowerKernel.stmtMeasure, LowerKernel.stmtWeight]
             omega) (by simp only [hn])) fun out h => ?_)
        | with_reducible apply their.obs_outside
        | (with_reducible apply their.obs_any; intro x)
        | split
    · rintro s rfl hn
      rw [LowerKernel.fixed.2.2, ← LowerKernel.factoredStep_eq]
      unfold LowerKernel.factoredStep
      by_cases hg : LowerKernel.loopGuard s = true
      · simp only [hg, if_true, bind_pure]
        exact (ih _ (LowerKernel.loop_rewrite_lt s hg)).2.2 _ rfl (rewrite_deep hg hn)
      · simp only [hg, Bool.false_eq_true, if_false, pure_bind]
        obtain ⟨hi, hu, hb⟩ := parts_deep hn
        exact finish_deep _ hi hu ((ih _ (LowerKernel.loop_body_lt s)).1 _ rfl hb)
/-- **Loop lowering lists nothing new**: all that a `Bare` list has in an emitted statement, at any
depth, it has in the statement that was lowered. -/
theorem lowers_deep [FreshNames] [Bare f] {ss : List RawStmt} (low : Lowers sc s ss) :
    ∀ t ∈ ss, ∀ r ∈ t.flatMapDeep f, r ∈ s.flatMapDeep f := by
  obtain ⟨st, m, st', m', h⟩ := low
  unfold lowerLoops at h
  obtain ⟨⟨⟨out', st₁⟩, m₁⟩, h, eq⟩ := bind_ok h
  obtain ⟨⟨⟨⟨r, fl⟩, st₂⟩, m₂⟩, run, eq'⟩ := bind_ok h
  cases eq'; cases eq
  exact (kernel_deep _).1 [s] rfl (keeps_cons.mpr ⟨fun _ h => h, keeps_nil⟩) _ _ _ _ _ run
end Lowering
/-- **Loop lowering does not raise the addition.** -/
theorem lowered_extra [FreshNames] {ss : List RawStmt} (low : Lowers sc s ss) :
    ∀ s' ∈ ss, extra C g s' ≤ extra C g s := fun s' hs =>
  most_le.mpr fun r hr =>
    most_le (g := fun e => g (size C e) + 1).mp (Nat.le_refl _) r (lowers_deep low s' hs r hr)
from_file StatementLoopPrepareReserve StatementLoopPrepareReserve blocks_prepared control_prepared
/-- **Loop preparation keeps the addition.** -/
theorem prepared_extra [FreshNames] (source : sourceLoop s = true)
    (prep : LoopPrepared C sc Γ s s') : extra C g s' = extra C g s := by
  have control := their.control_prepared prep
  have own : operands s' = operands s := by
    cases s <;> cases s' <;> first | rfl | (cases control; done) | (cases source; done)
  rw [extra, extra, RawStmt.flatMapDeep_eq, own, their.blocks_prepared prep, ← RawStmt.flatMapDeep_eq]

/-- **From a source loop to a statement it is lowered to** a drop of the base is kept. -/
theorem loop_drops [FreshNames] {ss : List RawStmt} (source : sourceLoop s = true)
    (prep : LoopPrepared C sc Γ s s') (low : Lowers sc s' ss) : ∀ b ∈ ss,
      t (.stmt b) sc < t (.stmt s) sc → sent C g t (.stmt b) sc < sent C g t (.stmt s) sc :=
  fun b hb drop => carries drop (prepared_extra source prep ▸ lowered_extra low b hb)

/-! ## The rank, and the step that is left -/
/-- **The rank with `sent` last descends at every site**, at any two amounts that `EntryStatementSend.noRise`
admits. `HeadPaid`, for a declared `receive`, stays a hypothesis. -/
theorem descends [FreshNames] {c₁ c₂ : ElabScope → String → Nat} {n₁ n₂ : Nat}
    (cap : Capped C t g) (narrow : ∀ e v, R e v → Within C e v) (h₁ : Meets c₁) (h₂ : Meets c₂)
    (keep₁ : OutputsKeep c₁ .leading R sc) (keep₂ : OutputsKeep c₂ .payment R sc)
    (whole₁ : value (priced c₁ .leading) (.stmt (.send T x r a true)) sc ≤ n₁)
    (whole₂ : value (priced c₂ .payment) (.stmt (.send T x r a true)) sc ≤ n₂)
    (head₁ : HeadPaid c₁ .leading sc a n₁) (head₂ : HeadPaid c₂ .payment sc a n₂) :
    Arm C R T x r a sc fun i sc' => WellFoundedRelation.rel (rank c₁ c₂ (sent C g t) i sc')
      ((n₁, n₂), sent C g t (.stmt (.send T x r a true)) sc) :=
  EntryStatementSend.descends h₁ h₂ keep₁ keep₂ whole₁ whole₂ head₁ head₂ (last cap narrow)

/-- **From a call to a send the last component can rise**, as at the entry to a body: it does where the
potential of the call is at most the `size` of the send. `ElabV3.weightedRank_body` drops there. -/
theorem entry_rises (cap : Capped C t g) {f : String} {as : List RawExpr} {res w k₁ k₂ k₃ k₄}
    (low : potential C (.callRet f as res w k₁ k₂ k₃ k₄) sc' ≤ size C (.tuple [x, r, a])) :
    ¬ sent C g t (.stmt (.send T x r a full)) sc ≤ sent C g t (.callRet f as res w k₁ k₂ k₃ k₄) sc' :=
  Nat.not_le.mpr (below_send cap nofun low)

/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySendLast.descends' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms descends
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySendLast.unchecked_extra' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms unchecked_extra
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySendLast.loop_drops' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms loop_drops
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySendLast.capped_landed' depends on
  axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms capped_landed
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySendLast.carries_sendless' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms carries_sendless
/-- info: 'Solidity.ElabKnotLaws.RankClosed.EntrySendLast.entry_rises' depends on
  axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_rises
end Solidity.ElabKnotLaws.RankClosed.EntrySendLast
